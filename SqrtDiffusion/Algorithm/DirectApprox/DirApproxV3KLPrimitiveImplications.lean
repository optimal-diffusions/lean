import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPrimitiveEvents

/-! # Necessary false decisions imply actual primitive randomization deviations

Only flags consumed by an actually reached `AsmBad` are transported. The old
larger flag union includes unused shared draws and is not asserted to be a
subset of the actual primitive union.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u
section Generic
variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- The weak-side second-moment false-decision implication also works at the
last Euler slot before its forward-KL population localization is derived. -/
theorem dirKLPrimitive_momFlag_subset (hGs : DirKLMomGuards P k k.cs k.Ks)
    (hGf : DirKLMomGuards P k k.cf k.Kf) (hh : 0 ≤ h) (h3 : 3*h ≤ Real.log 2)
    (σ : DirApproxV3KLSlot P) :
    dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) σ ⊆
      dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hGs.hJ σ := by
  intro q hq
  cases σ with
  | cache => exact (hq.2 hq.1.2).elim
  | startCov =>
    have hf := dirKL_start_flag_subset' hJ s h score Ec hGs q.2 q.1 (q.2 .startCov)
      (by simpa using hq)
    exact hf
  | eulerCov l =>
    have hf := dirKL_euler_flag_subset hJ s h score Ec hGf hh h3 l q.2 q.1 (q.2 (.eulerCov l))
      (by simpa using hq)
    exact hf
  | auxCov kk p =>
    have hf := dirKL_aux_flag_subset hJ s h score Ec hGf hh h3 kk p q.2 q.1 (q.2 (.auxCov kk p))
      (by simpa using hq)
    exact hf
  | node kk i j => exact (hq.2 trivial).elim
  | validation i j => exact (hq.2 trivial).elim

/-- Direct necessary-flag inclusion, with the actual shared-endpoint masks
inherited from `dirKLAsmBad`. The KL deviation is used only at the reached
last Euler slot. -/
theorem dirKLPrimitive_asmFlag_subset (hGs : DirKLMomGuards P k k.cs k.Ks)
    (hGf : DirKLMomGuards P k k.cf k.Kf) (hh : 0 ≤ h) (h3 : 3*h ≤ Real.log 2)
    (kl : DirKLKLParams) (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0)
    (h3κ : 3*h ≤ forwardMomentsTauStar kl.κ) (hJ1 : 1 ≤ P.J) (σ : DirApproxV3KLSlot P) :
    dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmFlag prior P hJ hNv s h score k kn kv Ec kl σ ⊆
      dirKLPrimitiveDrawsBad prior P hJ hNv s h score k kn kv hGs.hJ ∪
      (dirApproxV3KLReach P hJ s h score (.eulerCov (Fin.last P.J)) ∩
        dirKLPrimitiveMedianBad prior P s h score kl) := by
  rintro q ⟨hr, hs, hb⟩
  have draw (σ : DirApproxV3KLSlot P) (hr : q ∈ dirApproxV3KLReach P hJ s h score σ)
      (hg : q ∈ dirKLPrimitiveSlotBad prior P hJ hNv s h score k kn kv hGs.hJ σ) :
      q ∈ dirKLPrimitiveDrawsBad prior P hJ hNv s h score k kn kv hGs.hJ :=
    mem_iUnion.mpr ⟨σ,hr,hg⟩
  cases σ with
  | node kk i j =>
    obtain ⟨⟨hns, hl⟩, hn⟩ := hb
    have hflag : q ∈ dirKLNodeFlag prior P hJ s h score kn (.node kk i j) :=
      ⟨⟨hl,hs.1.2 hns,hs.2 hns⟩,hn⟩
    have hf := dirKL_node_flag_subset' prior P hJ s h score kn kk i j q.2 q.1 (q.2 (.node kk i j))
      (by simpa using hflag)
    exact Or.inl (draw _ hr ⟨hns,hf⟩)
  | validation i j =>
    obtain ⟨⟨hns, hl⟩, hn⟩ := hb
    have hflag : q ∈ dirKLValFlag prior P hJ hNv s h score kv (.validation i j) :=
      ⟨⟨hl,hs.1.2 hns,hs.2 hns⟩,hn⟩
    have hf := dirKL_val_flag_subset' prior P hJ hNv s h score kv i j q.2 q.1 (q.2 (.validation i j))
      (by simpa using hflag)
    exact Or.inl (draw _ hr ⟨hns,hf⟩)
  | eulerCov l =>
    obtain ⟨hdec,hn | ⟨hl,hn⟩⟩ := hb
    · have hflag : q ∈ dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.eulerCov l) :=
        ⟨⟨hdec,dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hs⟩,hn⟩
      exact Or.inl (draw _ hr (dirKLPrimitive_momFlag_subset prior P hJ hNv s h score k kn kv Ec hGs hGf hh h3 _ hflag))
    · subst hl
      have hflag : q ∈ dirKLKLFlag prior P s h score (kl.k0 P h)
          (dirKLKLSideFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 kl.η) := by
        refine ⟨⟨?_,dirKLAsmSide_last_klSide hs⟩,hn⟩
        have hd : dirApproxV3KLDecision P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) (.eulerCov (Fin.last P.J)) = true := hdec
        simp only [dirApproxV3KLDecision, Bool.and_eq_true] at hd
        simpa using hd.2
      exact Or.inr ⟨hr,dirKL_klFlag_subset_full s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.η kl.δ
        hκ hK0 hh h3κ hJ1 q hflag⟩
  | cache =>
    have hflag : q ∈ dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) .cache :=
      ⟨⟨hb.1,dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hs⟩,hb.2⟩
    exact Or.inl (draw _ hr (dirKLPrimitive_momFlag_subset prior P hJ hNv s h score k kn kv Ec hGs hGf hh h3 _ hflag))
  | startCov =>
    have hflag : q ∈ dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) .startCov :=
      ⟨⟨hb.1,dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hs⟩,hb.2⟩
    exact Or.inl (draw _ hr (dirKLPrimitive_momFlag_subset prior P hJ hNv s h score k kn kv Ec hGs hGf hh h3 _ hflag))
  | auxCov kk p =>
    have hflag : q ∈ dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.auxCov kk p) :=
      ⟨⟨hb.1,dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hs⟩,hb.2⟩
    exact Or.inl (draw _ hr (dirKLPrimitive_momFlag_subset prior P hJ hNv s h score k kn kv Ec hGs hGf hh h3 _ hflag))
end Generic
end SqrtDiffusion.Algorithm.DirectApprox
