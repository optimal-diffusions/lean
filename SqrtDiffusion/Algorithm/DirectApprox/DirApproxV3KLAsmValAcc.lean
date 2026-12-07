import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmOut

/-!
# End-to-end assembly (v3, forward KL): the accuracy of the validation estimates outside the validation flag

`docs/implementation/T5-v3-assembly.md`, field `valFlag` (replaces `val_acc`, `valExc`, `valExc_le` of the v2 assembly).

* `dirKL_valNode_owner`: the owner of a shared validation endpoint has the same validation node (time);
* `dirKL_val_accuracy`: on a history before the first exception with every decision `true`, and the localization at the validation
  points (derived from `T_K`, see `dirKL_val_loc`), the estimate values `dirApproxV3GridValues` of the residual draws are within
  `dirKLNodeBound` (constants `kv`) of the posterior mean at *every* validation node, shared endpoints included (through the owner slot);
* `dirKL_val_loc`: the localization at the validation points from `T_K` (`dirKL_panel_cert`; the validation nodes lie in the panels).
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

section Owner

variable {J Nv : ℕ} (hNv : 0 < Nv) (s h : ℝ)

/-- The owner slot of a validation node has the same time. -/
theorem dirKL_valNode_owner (i : Fin J) (j : Fin (Nv + 1)) :
    dirApproxValNode hNv s h (dirApproxOwner i j).1 (dirApproxOwner i j).2 = dirApproxValNode hNv s h i j := by
  by_cases hs : i.val ≠ 0 ∧ j.val = 0
  · rw [dirApproxOwner_of_shared i j hs]
    obtain ⟨hi, hj⟩ := hs
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
    unfold dirApproxValNode
    rw [hj0, lobattoNode_first, lobattoNode_last]
    exact directCoarsePanel_shared_endpoint J s h
      (i := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) (j := i) (by simp; omega)
  · rw [dirApproxOwner_of_unshared i j hs]

end Owner

section Acc

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams}

/-- **The validation estimates are accurate outside the validation flag**: with every decision `true`, on `Good`, and with the
localization at the validation points (derived from `T_K`), the estimate `dirApproxV3GridValues` of the residual draws at every validation
node is within `dirKLNodeBound` of the exact posterior mean at the validation point. -/
theorem dirKL_val_accuracy {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hg : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ)
    (hloc : ∀ i j, PosteriorExpMoment prior (dirApproxValNode hNv s h i j)
      (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j) kv.c kv.K) (i : Fin P.J)
    (j : Fin (P.Nval + 1)) :
    ‖dirApproxV3GridValues s (dirApproxV3Cache score s q.1) P.a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h q.1 (dirApproxV3Cache score s q.1)
          (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K)) score
        (dirApproxV3KLToSeeds q.2).residual i j -
      Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
        (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j)‖ ≤
      dirKLNodeBound prior P kv (dirApproxValNode hNv s h i j)
        (dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j) := by
  set o := dirApproxOwner i j with ho
  have hr' := dirKL_slot_reach_of_all hall (.validation o.1 o.2)
  have hgo := hg _ hr'
  have hl : q ∈ dirKLAsmValLoc prior P hJ hNv s h score kv o.1 o.2 := hloc o.1 o.2
  have hns : ¬ (o.1.val ≠ 0 ∧ o.2.val = 0) := dirApproxOwner_unshared (by omega : 2 ≤ P.Nval + 1) i j
  have hc : q ∈ dirKLValConclSet prior P hJ hNv s h score kv o.1 o.2 := by
    by_contra hc
    exact hgo.2 ⟨⟨hns, hl⟩, hc⟩
  have hnode := dirKL_valNode_owner hNv s h i j
  have hpt : dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) o.1 o.2 =
      dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j := by
    unfold dirKLValNominal dirApproxValPoint
    rw [hnode]
  have hval : dirApproxV3GridValues s (dirApproxV3Cache score s q.1) P.a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h q.1 (dirApproxV3Cache score s q.1)
          (dirApproxV3VStoredBefore P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 P.K)) score
        (dirApproxV3KLToSeeds q.2).residual i j =
      dirKLValEst P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) o.1 o.2 (q.2 (.validation o.1 o.2)) := rfl
  have hc' := hc
  simp only [dirKLValConclSet, Set.mem_ofPred_eq] at hc'
  rw [hval]
  rw [hnode, hpt] at hc'
  exact hc'

end Acc

end SqrtDiffusion.Algorithm.DirectApprox
