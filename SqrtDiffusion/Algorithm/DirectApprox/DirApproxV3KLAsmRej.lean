import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmProgram
import SqrtDiffusion.Tests.ApproxMoment.KLSound

/-!
# End-to-end assembly (v3, forward KL), item (iii) and the false rejection mass (defect (a))

`docs/implementation/T5-v3-assembly.md`, Section 1 (iii), (0').  In the v2 assembly the mass of the false rejection events was a free field
`δrej` (`rej_le`).  Here:

* `dirKLMomDecisionSet σ`: the acceptance of the second moment test closing at `σ` (at the last Euler slot without the forward KL decision);
* `dirKLCompSet σ`: the comparison hypothesis at `σ` (`‖C_s(z)‖_F ≤ κL/4` at the start, `|A|_F ≤ κL/20` at the Euler and auxiliary points);
* `dirKLAsmRejFlag σ`: the **false rejection event** of the second moment test at `σ`: the side conditions hold, the comparison hypothesis holds,
  and the test rejects (`reach` is *not* part of the event: it only enlarges it; empty at the slots without a test);
* `dirKL_slice_rej`: at every history the fresh-draw probability of the false rejection at `σ` is at most `dirKLMomBudget`
  (completeness half of `approxMomA_gaussian_guarantee` / `approxMomV3AStart_gaussian_guarantee`);
* `dirKL_union_rej_le`: `(μ ⊗ ν)(⋃_σ reach σ ∩ RejFlag σ) ≤ μ(univ) ∑_σ dirKLStageBudget σ`;
* `dirKLKLRejFlag`: the false rejection of the forward KL test; it lies in the replica event `E` of `dirKL_klEvent_measure_le`
  (`approxKL_complete_of_close`), hence has mass at most `μ(univ) exp(−9J_cov/32)` (`dirKL_klRej_measure_le`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Defs

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- **The acceptance of the second moment test closing at `σ`** (at the last Euler slot without the forward KL decision). -/
def dirKLMomDecisionSet : DirApproxV3KLSlot P → Set Ω
  | .eulerCov l => {q | approxAccepts (dirApproxV3KLVEulerStat P s h score q.1 (dirApproxV3KLToSeeds q.2) l)
      P.κmom P.L = true}
  | σ => dirApproxV3KLDecisionSet P hJ s h score σ

/-- **The comparison hypothesis at `σ`**: `‖C_s(z)‖_F ≤ κL/4` at the starting point, `|A_{u,x}|_F ≤ κL/20` at the Euler and auxiliary points. -/
def dirKLCompSet : DirApproxV3KLSlot P → Set Ω
  | .startCov => {q | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ P.κmom * P.L / 4}
  | .eulerCov l => {q | Tests.approxMomTarget prior s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s q.1)
      (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤ P.κmom * P.L / 20}
  | .auxCov kk p => {q | Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s q.1)
      (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p) ≤ P.κmom * P.L / 20}
  | _ => univ

/-- **The false rejection event of the second moment test at `σ`**: the side conditions and the comparison hypothesis hold, the test
rejects. -/
def dirKLAsmRejFlag (σ : DirApproxV3KLSlot P) : Set Ω :=
  dirKLSide prior P hJ s h score k Ec σ ∩ (dirKLMomDecisionSet P hJ s h score σ)ᶜ ∩
    dirKLCompSet prior P hJ s h score σ

/-- **The false rejection event of the forward KL test**: the forward KL test rejects although the forward KL at the computed Euler point is at
most `c₀'`, with the corrected side condition. -/
def dirKLKLRejFlag (c0' : ℝ) : Set Ω :=
  {q | dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = false} ∩
    dirKLKLSideFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 kl.η ∩
    {q | Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0'}

variable {prior P hJ hNv s h score k kn kv Ec kl}

theorem dirKLMomDecision_of_decision {q : Ω} (σ : DirApproxV3KLSlot P)
    (hq : q ∈ dirApproxV3KLDecisionSet P hJ s h score σ) : q ∈ dirKLMomDecisionSet P hJ s h score σ := by
  cases σ with
  | eulerCov l =>
    have : dirApproxV3KLDecision P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) (.eulerCov l) = true := hq
    simp only [dirApproxV3KLDecision, Bool.and_eq_true] at this
    exact this.1
  | _ => exact hq

/-- The decision at `σ` follows from the second moment decision and, at the last Euler slot, the forward KL decision. -/
theorem dirKL_decision_of_mom {q : Ω} (σ : DirApproxV3KLSlot P) (hm : q ∈ dirKLMomDecisionSet P hJ s h score σ)
    (hkl : σ = .eulerCov (Fin.last P.J) →
      dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = true) :
    q ∈ dirApproxV3KLDecisionSet P hJ s h score σ := by
  cases σ with
  | eulerCov l =>
    have hm' : approxAccepts (dirApproxV3KLVEulerStat P s h score q.1 (dirApproxV3KLToSeeds q.2) l) P.κmom P.L =
        true := hm
    show dirApproxV3KLDecision P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) (.eulerCov l) = true
    simp only [dirApproxV3KLDecision, Bool.and_eq_true]
    refine ⟨hm', ?_⟩
    by_cases hl : l = Fin.last P.J
    · subst hl; simpa using hkl rfl
    · simp [hl]
  | _ => exact hm

/-! ### The fibre-level completeness (deterministic) -/

section Fibre

/-- **Completeness off the exceptional set** (Euler and auxiliary points): a draw with returned-error bounds, outside `dirKLMomBad`, at a
nominal point with comparison `|A|_F ≤ κL/20`, accepts. -/
theorem dirKL_mom_accept_of_notBad {c K : ℝ} (hG : DirKLMomGuards P k c K)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (s v u : ℝ) (hu : u = s + Real.log v) (hv1 : 1 ≤ v) (hv2 : v ≤ 2)
    (x anchor cache : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov)
    (hloc : PosteriorExpMoment prior u x c K) (hanc : ‖anchor - Channel.posteriorMean prior u x‖ ≤ k.R)
    (G : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hret : Tests.covarianceReturnedErrorBoundsA prior field u P.a k.cCov P.L x anchor P.Jcov G)
    (hcomp : Tests.approxMomTarget prior s v cache x ≤ P.κmom * P.L / 20)
    (hg : G ∉ dirKLMomBad prior P k c u x anchor i₀) :
    Tests.approxMomStatisticA field s v P.a x anchor cache P.Jcov i₀ G ≤ P.κmom * P.L := by
  subst hu
  have hanc' : ‖anchor - Channel.posteriorMean prior (s + Real.log v) x‖ ≤ Real.sqrt
      (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c k.C₀ k.rate) k.D k.p) :=
    hanc.trans hG.hRrad
  have hguar := (Tests.approxMomA_gaussian_guarantee prior field s v P.a k.p c K k.C₀ k.rate k.D k.B
    k.R k.κp k.cCov P.κmom P.L x anchor cache hv1 hv2 hG.ha hG.hp hG.hc hG.hrate hG.hD hG.hK1 hG.hKD
    hloc.1 hloc.2 hG.hprec hG.hB hG.hfloor hanc' hG.hR hG.hlikelihood hG.hcut hG.hκp hanc P.Jcov hG.hJ i₀
    hG.hL hG.hCov hG.hκ hG.hθ hG.hE hG.hρ).2 G hg hret
  exact hguar.2 hcomp

/-- **Completeness at the starting point.** -/
theorem dirKL_start_accept_of_notBad {c K : ℝ} (hG : DirKLMomGuards P k c K)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (s : ℝ) (z cache : EuclideanSpace ℝ ι)
    (hloc : PosteriorExpMoment prior s z c K) (hanc : ‖cache - Channel.posteriorMean prior s z‖ ≤ k.R)
    (G : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hret : Tests.covarianceReturnedErrorBoundsA prior field s P.a k.cCov P.L z cache P.Jcov G)
    (hcomp : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ P.κmom * P.L / 4)
    (hg : G ∉ Tests.covarianceGaussianBadA prior s P.a k.p c k.C₀ k.rate k.D k.B z cache P.Jcov) :
    Tests.covarianceEstimateStatisticA field s P.a z cache P.Jcov G ≤ P.κmom * P.L := by
  have hanc' : ‖cache - Channel.posteriorMean prior s z‖ ≤ Real.sqrt
      (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c k.C₀ k.rate) k.D k.p) :=
    hanc.trans hG.hRrad
  have hguar := Tests.approxMomV3AStart_gaussian_guarantee prior field s P.a k.p c K k.C₀ k.rate k.D k.B
    k.cCov P.κmom P.L k.R z cache hG.ha hG.hp hG.hc hG.hrate hG.hD hG.hK1 hG.hKD hloc.1 hloc.2 hG.hprec
    hG.hB hG.hfloor hanc hanc' P.Jcov hG.hJ hG.hL hG.hCov hG.hκ hG.hθ hG.hE
  exact (hguar.2 G hg hret).2 hcomp

end Fibre


/-! ### Measurability and dependence -/

section MeasDep

variable (hscore : Measurable (Function.uncurry score))

include hscore in
theorem dirKL_measurableSet_compSet (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLCompSet prior P hJ s h score σ) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  cases σ with
  | cache => exact MeasurableSet.univ
  | startCov =>
    exact measurableSet_le (RetainedComparison.approxAsm_measurable_covFrob prior s measurable_fst)
      measurable_const
  | eulerCov l =>
    exact measurableSet_le (dirCert_measurable_momTarget prior s _ hc
      (dirKL_measurable_eulerPoint P s h score hscore l.succ)) measurable_const
  | node k i j => exact MeasurableSet.univ
  | auxCov kk p =>
    exact measurableSet_le (dirCert_measurable_momTarget prior s _ hc
      (dirKL_measurable_auxPoint P hJ s h score hscore kk p)) measurable_const
  | validation i j => exact MeasurableSet.univ

theorem dirKL_dependsThrough_compSet (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirKLCompSet prior P hJ s h score σ) := by
  intro x f f' hff
  cases σ with
  | auxCov k p =>
    have hr : ∀ j, j ≤ k.val →
        (dirApproxV3KLToSeeds f).toV3.rounds j = (dirApproxV3KLToSeeds f').toV3.rounds j := by
      intro j hj
      have hjk : j < P.K := lt_of_le_of_lt hj k.2
      exact dirApproxV3KL_toSeeds_rounds_congr P f f' ⟨j, hjk⟩
        (fun i i' => hff _ (dirApproxV3KL_node_le_auxCov ⟨j, hjk⟩ k hj i i' p))
    have hpoint : dirApproxV3VAuxPoint P hJ s h score x (dirApproxV3KLToSeeds f).toV3 k p =
        dirApproxV3VAuxPoint P hJ s h score x (dirApproxV3KLToSeeds f').toV3 k p := by
      unfold dirApproxV3VAuxPoint
      rw [dirApproxV3VRoundData_congr P hJ s h score x _ _ k hr]
    simp only [dirKLCompSet, Set.mem_ofPred_eq, hpoint]
  | cache => simp [dirKLCompSet]
  | startCov => simp [dirKLCompSet]
  | eulerCov l => simp [dirKLCompSet]
  | node k i j => simp [dirKLCompSet]
  | validation i j => simp [dirKLCompSet]

include hscore in
theorem dirKL_measurableSet_momDecisionSet (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLMomDecisionSet P hJ s h score σ) := by
  cases σ with
  | eulerCov l =>
    have hc : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => dirApproxV3Cache score s q.1) :=
      dirApproxV3Measurable_cache score hscore s measurable_fst
    have hx : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) := by
      unfold dirApproxV3KLPoint Tests.approxKLPoint
      exact measurable_fst.add (hc.const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J l.succ - 1))
    have hcen : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) := by
      unfold dirApproxV3KLCenter dirApproxV3KLScale
      exact hc.const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J l.succ)
    have hmom := dirApproxV3KLMeasurable_momentStatistic score hscore (dirApproxV3KLTime P s h l.succ) P.a
      (dirApproxV3KLScale P h l.succ) P.Jcov hx hcen hc
      (dirApproxV3KL_measurable_dirs P (F := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => q.2)
        measurable_snd l.succ)
    have hstat : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
        approxAccepts (dirApproxV3KLVEulerStat P s h score q.1 (dirApproxV3KLToSeeds q.2) l) P.κmom P.L) :=
      approxMeasurable_accepts hmom _ _
    exact hstat (measurableSet_singleton true)
  | cache => exact dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h .cache
  | startCov => exact dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h .startCov
  | node k i j => exact dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h (.node k i j)
  | auxCov k p => exact dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h (.auxCov k p)
  | validation i j => exact dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h (.validation i j)

theorem dirKL_dependsThrough_momDecisionSet (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirKLMomDecisionSet P hJ s h score σ) := by
  cases σ with
  | eulerCov l =>
    intro x f f' hff
    have he : f (.eulerCov l) = f' (.eulerCov l) := hff _ le_rfl
    have hp := dirApproxV3KL_toSeeds_pair_succ P f f' l he
    have := dirApproxV3KLVEulerStat_congr P s h score x l (dirApproxV3KLToSeeds f) (dirApproxV3KLToSeeds f') hp
    simp only [dirKLMomDecisionSet, Set.mem_ofPred_eq, this]
  | cache => exact dirApproxV3KL_dependsThrough_decisionSet P hJ s h score .cache
  | startCov => exact dirApproxV3KL_dependsThrough_decisionSet P hJ s h score .startCov
  | node k i j => exact dirApproxV3KL_dependsThrough_decisionSet P hJ s h score (.node k i j)
  | auxCov k p => exact dirApproxV3KL_dependsThrough_decisionSet P hJ s h score (.auxCov k p)
  | validation i j => exact dirApproxV3KL_dependsThrough_decisionSet P hJ s h score (.validation i j)

include hscore in
theorem dirKL_measurableSet_rejFlag (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLAsmRejFlag prior P hJ s h score k Ec σ) :=
  ((measurableSet_dirKLSide hJ s h score Ec hscore σ).inter
    (dirKL_measurableSet_momDecisionSet hscore σ).compl).inter (dirKL_measurableSet_compSet hscore σ)

theorem dirKL_dependsThrough_rejFlag (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirKLAsmRejFlag prior P hJ s h score k Ec σ) := by
  have h1 := dirKLSide_dependsThrough (prior := prior) (k := k) hJ s h score Ec σ
  have h2 := dirKL_dependsThrough_momDecisionSet (P := P) (hJ := hJ) (s := s) (h := h) (score := score) σ
  have h3 := dirKL_dependsThrough_compSet (prior := prior) (P := P) (hJ := hJ) (s := s) (h := h) (score := score) σ
  intro x f f' hff
  have a1 := h1 x f f' hff
  have a2 := h2 x f f' hff
  have a3 := h3 x f f' hff
  simp only [dirKLAsmRejFlag, Set.mem_inter_iff, Set.mem_compl_iff]
  rw [a1, a2, a3]

end MeasDep


/-! ### Slot-level false rejection: the draw lies in the Gaussian exceptional set -/

section Slots

/-- A false rejection at the Euler slot `l`, with the draw of the slot replaced by `g`, lies in the exceptional set. -/
theorem dirKL_euler_rej_subset (hG : DirKLMomGuards P k k.cf k.Kf) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (l : Fin (P.J + 1)) (f : DirApproxV3KLFlat P ι) (z : EuclideanSpace ℝ ι) (g : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.eulerCov l : DirApproxV3KLSlot P) g) ∈
      dirKLAsmRejFlag prior P hJ s h score k Ec (.eulerCov l)) :
    g ∈ dirKLMomBadOrEmpty prior P k k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s z) l.succ) ⟨0, hG.hJ⟩ := by
  obtain ⟨⟨hside, hnotdec⟩, hcomp⟩ := hmem
  set f' := Function.update f (.eulerCov l : DirApproxV3KLSlot P) g with hf'
  have hdirs : dirApproxV3KLDirs (dirApproxV3KLToSeeds f') l.succ = g := by
    funext i
    exact dirKL_toSeeds_gauss_update_euler P f l g i
  have hside' : DirKLMomSide prior P k (Oracle.normalizedField score) k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s z) l.succ) g := by
    have h1 := hside
    change DirKLMomSide prior P k (Oracle.normalizedField score) k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s z) l.succ) (f' (.eulerCov l)) at h1
    simpa [hf'] using h1
  obtain ⟨hv1, hv2⟩ := dirKL_scale_bounds P hh h3 l.succ
  by_contra hgb
  have hgnot : g ∉ dirKLMomBad prior P k k.cf (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s z) l.succ) ⟨0, hG.hJ⟩ := by
    intro hb
    exact hgb (dirKLMomBadOrEmpty_of_mem hside'.1 hside'.2.1 hb)
  have hcomp' : Tests.approxMomTarget prior s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s z)
      (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ) ≤ P.κmom * P.L / 20 := hcomp
  have hacc := dirKL_mom_accept_of_notBad hG s (dirApproxV3KLScale P h l.succ) (dirApproxV3KLTime P s h l.succ) rfl
    hv1 hv2 _ _ _ ⟨0, hG.hJ⟩ hside'.1 hside'.2.1 g hside'.2.2 hcomp' hgnot
  apply hnotdec
  have hacc2 : approxAccepts (dirApproxV3KLVEulerStat P s h score z (dirApproxV3KLToSeeds f') l) P.κmom P.L = true := by
    rw [approxAccepts_iff, dirKL_eulerStat_eq P s h score z _ hG.ha hG.hJ l, hdirs]
    exact hacc
  exact hacc2

/-- A false rejection at the auxiliary slot `(kk, p)` lies in the exceptional set. -/
theorem dirKL_aux_rej_subset (hG : DirKLMomGuards P k k.cf k.Kf) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (kk : Fin P.K) (p : Posterior.HullIndex P.J) (f : DirApproxV3KLFlat P ι) (z : EuclideanSpace ℝ ι)
    (g : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.auxCov kk p : DirApproxV3KLSlot P) g) ∈
      dirKLAsmRejFlag prior P hJ s h score k Ec (.auxCov kk p)) :
    g ∈ dirKLMomBadOrEmpty prior P k k.cf k.Kf (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f).toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) ⟨0, hG.hJ⟩ := by
  obtain ⟨⟨hside, hnotdec⟩, hcomp⟩ := hmem
  set f' := Function.update f (.auxCov kk p : DirApproxV3KLSlot P) g with hf'
  have hbefore : ∀ u, u < (.auxCov kk p : DirApproxV3KLSlot P) → f u = f' u := fun u hu => by
    simp [hf', Function.update_of_ne hu.ne]
  have hxA := dirKL_auxPoint_congr_before P hJ s h score z kk p hbefore
  have hside' : DirKLMomSide prior P k (Oracle.normalizedField score) k.cf k.Kf (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f').toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) g := by
    have h1 := hside
    change DirKLMomSide prior P k (Oracle.normalizedField score) k.cf k.Kf (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f').toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) (f' (.auxCov kk p)) at h1
    simpa [hf'] using h1
  obtain ⟨hv1, hv2⟩ := dirCert_scale_bounds hh h3
  have hcomp' : Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s z)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f').toV3 kk p) ≤ P.κmom * P.L / 20 := by
    have : Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s z)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f).toV3 kk p) ≤ P.κmom * P.L / 20 := hcomp
    rw [← hxA]; exact this
  rw [← hxA] at hside'
  by_contra hgb
  have hgnot : g ∉ dirKLMomBad prior P k k.cf (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f).toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) ⟨0, hG.hJ⟩ := by
    intro hb
    exact hgb (dirKLMomBadOrEmpty_of_mem hside'.1 hside'.2.1 hb)
  rw [← hxA] at hcomp'
  have hacc := dirKL_mom_accept_of_notBad hG s (Real.exp (3 * h)) (s + 3 * h) (by rw [Real.log_exp]) hv1 hv2 _ _ _
    ⟨0, hG.hJ⟩ hside'.1 hside'.2.1 g hside'.2.2 hcomp' hgnot
  apply hnotdec
  have hacc2 : approxAccepts (dirApproxV3KLVAuxStat P s h score z (dirApproxV3KLToSeeds f') hJ kk p) P.κmom P.L =
      true := by
    rw [approxAccepts_iff, dirKL_auxStat_eq P s h score z _ hJ hG.ha hG.hJ kk p,
      dirKL_toSeeds_auxGauss_update P f kk p g, ← hxA]
    exact hacc
  exact hacc2

/-- A false rejection at the starting slot lies in the exceptional set. -/
theorem dirKL_start_rej_subset (hG : DirKLMomGuards P k k.cs k.Ks)
    (f : DirApproxV3KLFlat P ι) (z : EuclideanSpace ℝ ι) (g : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.startCov : DirApproxV3KLSlot P) g) ∈
      dirKLAsmRejFlag prior P hJ s h score k Ec .startCov) :
    g ∈ (if PosteriorExpMoment prior s z k.cs k.Ks ∧
        ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ k.R then
      Tests.covarianceGaussianBadA prior s P.a k.p k.cs k.C₀ k.rate k.D k.B z (dirApproxV3Cache score s z) P.Jcov
      else ∅) := by
  obtain ⟨⟨hside, hnotdec⟩, hcomp⟩ := hmem
  set f' := Function.update f (.startCov : DirApproxV3KLSlot P) g with hf'
  have hdirs : dirApproxV3KLDirs (dirApproxV3KLToSeeds f') 0 = g := by
    funext i
    exact dirKL_toSeeds_gauss_update_start P f g i
  have hside' : DirKLMomSide prior P k (Oracle.normalizedField score) k.cs k.Ks s z (dirApproxV3Cache score s z) g := by
    have h1 := hside
    change DirKLMomSide prior P k (Oracle.normalizedField score) k.cs k.Ks s z (dirApproxV3Cache score s z)
      (f' .startCov) at h1
    simpa [hf'] using h1
  have hcond : PosteriorExpMoment prior s z k.cs k.Ks ∧
      ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ k.R := ⟨hside'.1, hside'.2.1⟩
  simp only [hcond, and_self, ↓reduceIte]
  by_contra hgb
  have hcomp' : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ P.κmom * P.L / 4 := hcomp
  have hacc := dirKL_start_accept_of_notBad hG s z (dirApproxV3Cache score s z) hside'.1 hside'.2.1 g hside'.2.2
    hcomp' hgb
  apply hnotdec
  have hacc2 : approxAccepts (dirApproxV3KLVStart P s score z (dirApproxV3KLToSeeds f')).run.statistic P.κmom P.L =
      true := by
    rw [approxAccepts_iff, dirKL_startStat_eq P s score z _ hG.ha, hdirs]
    exact hacc
  exact hacc2

/-- At the slots without a test the false rejection event is empty. -/
theorem dirKL_rejFlag_eq_empty (σ : DirApproxV3KLSlot P)
    (hdec : ∀ q : Ω, q ∈ dirKLMomDecisionSet P hJ s h score σ) :
    dirKLAsmRejFlag prior P hJ s h score k Ec σ = ∅ := by
  ext q
  simp only [dirKLAsmRejFlag, mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hq => absurd (hdec q) hq.2

end Slots


/-! ### The budgets and the union bound -/

section Budget

theorem dirKL_decision_cache (q : Ω) : q ∈ dirKLMomDecisionSet P hJ s h score .cache := by
  show dirApproxV3KLDecision P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) .cache = true
  rfl

theorem dirKL_decision_node (q : Ω) (kk : Fin P.K) (i j : Fin P.J) :
    q ∈ dirKLMomDecisionSet P hJ s h score (.node kk i j) := by
  show dirApproxV3KLDecision P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) (.node kk i j) = true
  rfl

theorem dirKL_decision_validation (q : Ω) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    q ∈ dirKLMomDecisionSet P hJ s h score (.validation i j) := by
  show dirApproxV3KLDecision P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) (.validation i j) = true
  rfl

/-- **Slice bound of the false rejection event**: at every history the fresh-draw probability of the false rejection at `σ` is at most
`dirKLStageBudget P k σ`. -/
theorem dirKL_slice_rej (hGs : DirKLMomGuards P k k.cs k.Ks) (hGf : DirKLMomGuards P k k.cf k.Kf) (hh : 0 ≤ h)
    (h3 : 3 * h ≤ Real.log 2) (σ : DirApproxV3KLSlot P) (q : Ω) :
    approxAsmSlice (dirApproxV3KLLaw P ι) σ (dirKLAsmRejFlag prior P hJ s h score k Ec σ) q ≤
      dirKLStageBudget P k σ := by
  cases σ with
  | cache =>
    rw [dirKL_rejFlag_eq_empty (prior := prior) (k := k) (Ec := Ec) (.cache : DirApproxV3KLSlot P)
      (fun q => dirKL_decision_cache q)]
    simp [approxAsmSlice, dirKLStageBudget]
  | node kk i j =>
    rw [dirKL_rejFlag_eq_empty (prior := prior) (k := k) (Ec := Ec) (.node kk i j : DirApproxV3KLSlot P)
      (fun q => dirKL_decision_node q kk i j)]
    simp [approxAsmSlice, dirKLStageBudget]
  | validation i j =>
    rw [dirKL_rejFlag_eq_empty (prior := prior) (k := k) (Ec := Ec) (.validation i j : DirApproxV3KLSlot P)
      (fun q => dirKL_decision_validation q i j)]
    simp [approxAsmSlice, dirKLStageBudget]
  | startCov =>
    refine dirKL_slice_le_of_sound' P (.startCov : DirApproxV3KLSlot P) _ q
      (if PosteriorExpMoment prior s q.1 k.cs k.Ks ∧
          ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ k.R then
        Tests.covarianceGaussianBadA prior s P.a k.p k.cs k.C₀ k.rate k.D k.B q.1 (dirApproxV3Cache score s q.1)
          P.Jcov else ∅) (dirKLMomBudget P k) ?_
      (fun g hg => dirKL_start_rej_subset hGs q.2 q.1 g hg)
    show dirApproxV3KLGaussProbes ι P.Jcov _ ≤ _
    split_ifs with hloc
    · exact dirKLStartBad_measure_le hGs s q.1 _ hloc.1 hloc.2
    · simp
  | eulerCov l =>
    exact dirKL_slice_le_of_sound' P (.eulerCov l : DirApproxV3KLSlot P) _ q
      (dirKLMomBadOrEmpty prior P k k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
        (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
        (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) ⟨0, hGf.hJ⟩)
      (dirKLMomBudget P k) (dirKLMomBadOrEmpty_measure_le hGf _ _ _ _)
      (fun g hg => dirKL_euler_rej_subset hGf hh h3 l q.2 q.1 g hg)
  | auxCov kk p =>
    exact dirKL_slice_le_of_sound' P (.auxCov kk p : DirApproxV3KLSlot P) _ q
      (dirKLMomBadOrEmpty prior P k k.cf k.Kf (s + 3 * h)
        (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p)
        (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) ⟨0, hGf.hJ⟩)
      (dirKLMomBudget P k) (dirKLMomBadOrEmpty_measure_le hGf _ _ _ _)
      (fun g hg => dirKL_aux_rej_subset hGf hh h3 kk p q.2 q.1 g hg)

include hJ in
/-- **Union bound over the false rejection events of the second moment tests**: at most `μ(univ) ∑_σ dirKLStageBudget P k σ`. -/
theorem dirKL_union_rej_le (hGs : DirKLMomGuards P k k.cs k.Ks) (hGf : DirKLMomGuards P k k.cf k.Kf)
    (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmRejFlag prior P hJ s h score k Ec σ) ≤
      μ univ * ∑ σ, dirKLStageBudget P k σ := by
  refine (approxAsm_union_fail_le (G := DirApproxV3KLFiber P ι) (dirApproxV3KLLaw P ι) μ (dirKLZeroFlat P)
    (dirApproxV3KLReach P hJ s h score) (dirKLAsmRejFlag prior P hJ s h score k Ec)
    (fun σ => dirApproxV3KL_measurableSet_reach score hscore P hJ s h σ)
    (fun σ => dirKL_measurableSet_rejFlag hscore σ)
    (fun σ => dirApproxV3KL_dependsBefore_reach P hJ s h score σ)
    (fun σ => dirKL_dependsThrough_rejFlag σ) (dirKLStageBudget P k)
    (fun σ q _ => dirKL_slice_rej hGs hGf hh h3 σ q)).trans ?_
  have hmass : ∀ A : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι),
      (μ.prod (dirApproxV3KLSeedLaw P ι)) A ≤ μ univ := fun A => by
    refine (measure_mono (subset_univ A)).trans ?_
    have := Measure.prod_prod (μ := μ) (ν := dirApproxV3KLSeedLaw P ι) univ univ
    rw [Set.univ_prod_univ, measure_univ (μ := dirApproxV3KLSeedLaw P ι), mul_one] at this
    exact this.le
  calc _ ≤ ∑ σ, dirKLStageBudget P k σ * μ univ :=
        Finset.sum_le_sum fun σ _ => mul_le_mul' le_rfl (hmass _)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

end Budget

/-! ### The false rejection of the forward KL test -/

section KLRej

/-- A false rejection of the forward KL test forces the arrays into the replica event, given the completeness margin
`2 c₀' + e_up + (δ + η) ≤ κ_mix ℓ_mix` (`approxKL_complete_of_close`). -/
theorem dirKL_klRejFlag_subset {c0' : ℝ} (hκ : 0 < kl.κ) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ forwardMomentsTauStar kl.κ)
    (hJ1 : 1 ≤ P.J)
    (hmargin : 2 * c0' + Tests.klDyadicUpper kl.κ kl.K0 kl.d1 h P.J + (kl.δ + kl.η) ≤ P.κmix * P.ℓmix)
    (hK0 : 0 ≤ kl.K0) (q : Ω) (hq : q ∈ dirKLKLRejFlag prior P s h score kl c0') :
    dirKLKLLoc prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L q.1 ∧
      (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h kl.δ q.1 (dirApproxV3Cache score s q.1) := by
  obtain ⟨⟨hdecf, hside⟩, hKLc⟩ := hq
  refine ⟨hside.1.1, ?_⟩
  by_contra hnb
  simp only [dirKLKLBad, mem_ofPred_eq, not_lt] at hnb
  have hacc := Tests.approxKL_complete_of_close prior (Oracle.normalizedField score) (s := s) (h := h) (κ := kl.κ)
    (K0 := kl.K0) (d1 := kl.d1) (ah := P.a) (crit := P.κmix * P.ℓmix) (δ := kl.δ) (η := kl.η) (c0 := c0')
    (z := q.1) (cache := dirApproxV3Cache score s q.1) (J := P.J) (Jc := P.Jcov) hκ hK0 hside.1.2.1 hside.1.2.2 hh0 h3
    hJ1 (G := (dirApproxV3KLToSeeds q.2).gauss) hnb hside.2 hKLc hmargin
  have hdec : dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = true := by
    rw [dirApproxV3KLVKLDecision_eq_field score P, approxAccepts_iff]
    exact hacc
  rw [hdecf] at hdec
  exact Bool.false_ne_true hdec

/-- **The false rejection of the forward KL test has mass at most `μ(univ) exp(−9J_cov/32)`** (the same event `E` as the false acceptance). -/
theorem dirKL_klRej_measure_le {c0' : ℝ} (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h)
    (h3 : 3 * h ≤ Real.log 2) (hκ : 0 < kl.κ) (hK0 : 0 ≤ kl.K0) (h3κ : 3 * h ≤ forwardMomentsTauStar kl.κ)
    (hJ1 : 1 ≤ P.J) (hah : 0 < P.a) (hc0 : 0 < kl.c0) (hD : 1 ≤ kl.D) (hrate : 0 ≤ kl.rate)
    (hK0' : 1 ≤ kl.C0 * kl.D) (hL : 1 ≤ kl.L) (hLD : kl.L ≤ kl.D) (hδ : 0 < kl.δ)
    (hB : 8 * (Tests.approxKLReplicaBudget (Real.exp (3 * h)) P.a P.J kl.c0 kl.C0 kl.rate kl.D 2 kl.L) ^ 2 ≤ kl.δ ^ 2)
    (hmargin : 2 * c0' + Tests.klDyadicUpper kl.κ kl.K0 kl.d1 h P.J + (kl.δ + kl.η) ≤ P.κmix * P.ℓmix)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι)) (dirKLKLRejFlag prior P s h score kl c0') ≤
      μ univ * ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32))) :=
  (measure_mono (fun q hq => dirKL_klRejFlag_subset hκ hh h3κ hJ1 hmargin hK0 q hq)).trans
    (dirKL_klEvent_measure_le s h score hscore hh h3 kl.c0 kl.C0 kl.rate kl.D kl.L kl.δ hah hc0 hD hrate hK0' hL hLD
      hδ hB μ)

end KLRej

end Defs

end SqrtDiffusion.Algorithm.DirectApprox
