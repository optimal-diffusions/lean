import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodInc

/-!
# The good event of the v3 KL assembly: the decomposition of `Goodᶜ ∩ Acc`

`docs/implementation/T5-v3-good-event.md`.  `Acc = dirKLAcc` is the event that every decision of the program is `true` (the hypothesis `hall` of every
per-history statement of the assembly).

`dirKLGood_compl_subset`: given the deterministic inclusions (one hypothesis per slot class; proved by `dirKLGood_start_anc`, `dirKLGood_euler_inc`,
`dirKLGood_last_locFull`, `dirKLGood_aux_inc`, `dirKLGood_node_anc`, `dirKLGood_val_anc`), a history in `Goodᶜ ∩ Acc` lies in

* `StartFail`: the failure of the starting localization (probability `≤ e^{-p}`);
* `dirKLGoodDeliv`: the union of the delivered false acceptance events (second moment slots, nodes, validation nodes, forward KL test);
* `dirKLGoodScoreBucket`: a prescribed score failure at a retained slot (localization without the forward KL part and anchor accuracy holding).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Master

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- **`Acc`: every decision of the program is `true`** (the program accepts every slot; the hypothesis `hall` of the per-history statements). -/
def dirKLAcc : Set Ω := {q | ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ}

/-- **The retained event of the evaluation `e` with the localization without the forward KL part**. -/
def dirKLGoodRetE (RetAll : Set Ω) (e : DirApproxV3KLEval P) : Set Ω :=
  dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl e.1 ∩ dirKLGoodLoc prior P hJ s h score k kl e.1 ∩
    dirKLAsmAnc prior P hJ hNv s h score k kn kv e.1 ∩ RetAll

/-- **The score failures**: a retained slot with the localization (without the forward KL part) and the anchor accuracy, whose score condition fails. -/
def dirKLGoodScoreBucket : Set Ω :=
  ⋃ σ, dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl σ ∩ dirKLGoodLoc prior P hJ s h score k kl σ ∩
    dirKLAsmAnc prior P hJ hNv s h score k kn kv σ ∩
    (dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ)ᶜ

/-- **The delivered false acceptance events**: the second moment slots (with `dirKLSide`), the Picard nodes, the validation nodes and the forward KL test. -/
def dirKLGoodDeliv : Set Ω :=
  ((⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) σ) ∪
    (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLNodeFlag prior P hJ s h score kn σ) ∪
    (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLValFlag prior P hJ hNv s h score kv σ)) ∪
  dirKLKLFlag prior P s h score (kl.k0 P h)
    (dirKLKLSideFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 kl.η)

variable {P hJ hNv s h score k kn kv Ec kl}

/-- **The decomposition of `Goodᶜ ∩ Acc`** (see the module documentation). -/
theorem dirKLGood_compl_subset
    (hStartAnc : ∀ q : Ω, q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl .startCov →
      q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv .startCov)
    (hEuler : ∀ (l : Fin (P.J + 1)) (q : Ω),
      q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov l) →
      q ∈ dirKLGoodLoc prior P hJ s h score k kl (.eulerCov l) ∧
        q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.eulerCov l))
    (hLast : ∀ q : Ω,
      q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov (Fin.last P.J)) →
      q ∈ dirKLConclSet prior P hJ s h score Ec (.eulerCov (Fin.last P.J)) →
      dirKLKLLocFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 q.1)
    (hAux : ∀ (kk : Fin P.K) (pt : Posterior.HullIndex P.J) (q : Ω),
      q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.auxCov kk pt) →
      q ∈ dirKLGoodLoc prior P hJ s h score k kl (.auxCov kk pt) ∧
        q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.auxCov kk pt))
    (hNode : ∀ (kk : Fin P.K) (i j : Fin P.J) (q : Ω),
      q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.node kk i j) →
      q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.node kk i j))
    (hVal : ∀ (i : Fin P.J) (j : Fin (P.Nval + 1)) (q : Ω),
      q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.validation i j) →
      q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv (.validation i j)) :
    (dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)ᶜ ∩ dirKLAcc P hJ s h score ⊆
      (dirKLAsmLoc prior P hJ s h score k kl .startCov)ᶜ ∪ dirKLGoodDeliv prior P hJ hNv s h score k kn kv Ec kl ∪
        dirKLGoodScoreBucket prior P hJ hNv s h score k kn kv Ec kl := by
  rintro q ⟨hq, hacc⟩
  obtain ⟨σ, hret, hc⟩ := asm_not_good (fun u t hut => dirApproxV3KLReach_mono u t hut) hq
  by_cases hside : q ∈ dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl σ
  · -- a false acceptance with the side conditions
    have hbad : q ∈ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl σ := hc.resolve_left (fun h' => h' hside)
    have hflag := dirKLAsmFlag_subset σ ⟨hside, hbad⟩
    refine Or.inl (Or.inr ?_)
    rcases hflag with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨σ, hret.1, h1⟩)))
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨σ, hret.1, h2⟩)))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨σ, hret.1, h3⟩))
    · exact Or.inr h4
  · have hLA : q ∈ (dirKLAsmLoc prior P hJ s h score k kl .startCov)ᶜ ∨
        (q ∈ dirKLGoodLoc prior P hJ s h score k kl σ ∧
          q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv σ) := by
      cases σ with
      | cache => exact Or.inr ⟨mem_univ _, mem_univ _⟩
      | startCov =>
        by_cases hl : q ∈ dirKLAsmLoc prior P hJ s h score k kl .startCov
        · exact Or.inr ⟨hl, hStartAnc q hret⟩
        · exact Or.inl hl
      | eulerCov l => exact Or.inr (hEuler l q hret)
      | node kk i j => exact Or.inr ⟨mem_univ _, hNode kk i j q hret⟩
      | auxCov kk pt => exact Or.inr (hAux kk pt q hret)
      | validation i j => exact Or.inr ⟨mem_univ _, hVal i j q hret⟩
    rcases hLA with hstart | ⟨hl, ha⟩
    · exact Or.inl (Or.inl hstart)
    by_cases hs : q ∈ dirKLAsmScore prior P hJ hNv s h score k kn kv Ec kl σ
    · -- the score conditions hold: only the forward KL localization of the last Euler slot can fail
      refine Or.inl (Or.inr ?_)
      cases σ with
      | cache => exact absurd ⟨⟨hl, ha⟩, hs⟩ hside
      | startCov => exact absurd ⟨⟨hl, ha⟩, hs⟩ hside
      | node kk i j => exact absurd ⟨⟨hl, ha⟩, hs⟩ hside
      | auxCov kk pt => exact absurd ⟨⟨hl, ha⟩, hs⟩ hside
      | validation i j => exact absurd ⟨⟨hl, ha⟩, hs⟩ hside
      | eulerCov l =>
        by_cases hlast : l = Fin.last P.J
        · subst hlast
          by_cases hconc : q ∈ dirKLConclSet prior P hJ s h score Ec (.eulerCov (Fin.last P.J))
          · exact absurd ⟨⟨⟨hl, fun _ => hLast q hret hconc⟩, ha⟩, hs⟩ hside
          · have hsideKL : q ∈ dirKLSide prior P hJ s h score k Ec (.eulerCov (Fin.last P.J)) := ⟨hl, ha, hs.1⟩
            exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨.eulerCov (Fin.last P.J), hret.1,
              ⟨⟨hacc _, hsideKL⟩, hconc⟩⟩)))
        · exact absurd ⟨⟨⟨hl, fun h' => absurd h' hlast⟩, ha⟩, hs⟩ hside
    · exact Or.inr (mem_iUnion.mpr ⟨σ, ⟨⟨hret, hl⟩, ha⟩, hs⟩)

end Master

end SqrtDiffusion.Algorithm.DirectApprox
