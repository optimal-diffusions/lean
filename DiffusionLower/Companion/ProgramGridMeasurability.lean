import DiffusionLower.Companion.ProgramLeafMeasurability
import DiffusionLower.Companion.ProgramSequenceMeasurability
import DiffusionLower.Companion.PredictorRecordMeasurability
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgStage
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgMeasurable

/-!
# Literal V3 grid, Picard-round, and residual raw-prefix families

The shared-node placeholders are overwritten by the original owner map, and
the actual nested Fin sequencing order is retained. The stored curve and its
one-sided derivative are measured by the existing pure arithmetic lemmas.
No score, execution law, or accuracy premise occurs. Exact statement review:
sec6_upper PASS; coordinator root released this package.
-/

noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution

namespace DiffusionLower.Companion.ProgramMeasurability
open DiffusionLower.Companion.PredictorRecords
universe u
variable {d J n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem gridSlot {s a : Ω → ℝ} {cache g : Ω → Euc d}
    {node : Ω → Fin J → Fin n → ℝ} {pt : Ω → Fin J → Fin n → Euc d}
    (hs : Measurable s) (ha : Measurable a) (hc : Measurable cache)
    (hn : Measurable node) (hp : Measurable pt) (hg : Measurable g)
    (i : Fin J) (j : Fin n) :
    FamilyMeasurable (fun w => dirApproxV3GridSlotProgram (s w) (cache w) (a w)
      (node w) (pt w) (g w) i j) 0 := by
  classical
  unfold dirApproxV3GridSlotProgram
  by_cases hij : i.val ≠ 0 ∧ j.val = 0
  · simp only [ite_eq_left hij]
    exact done 0 measurable_const
  · simp only [ite_eq_right hij]
    have htime := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hn)
    exact forward htime ha ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hp))
      ((htime.sub hs).exp.smul hc) hg

theorem gridFill {raw : Ω → Fin J → Fin n → Euc d} (hr : Measurable raw) :
    Measurable (fun w => dirApproxFill (raw w)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (dirApproxOwner i j).2).comp
      ((measurable_pi_apply (dirApproxOwner i j).1).comp hr)

theorem grid {s a : Ω → ℝ} {cache : Ω → Euc d}
    {node : Ω → Fin J → Fin n → ℝ} {pt g : Ω → Fin J → Fin n → Euc d}
    (hs : Measurable s) (ha : Measurable a) (hc : Measurable cache)
    (hn : Measurable node) (hp : Measurable pt) (hg : Measurable g) :
    FamilyMeasurable (fun w => dirApproxV3GridProgram (s w) (cache w) (a w)
      (node w) (pt w) (g w)) 0 := by
  have hseq := sequence J (fun i w => ScoreProgram.sequence n fun j =>
      dirApproxV3GridSlotProgram (s w) (cache w) (a w) (node w) (pt w) (g w i j) i j)
    (0 : Fin n → Euc d) (fun i => sequence n _ 0 fun j =>
      gridSlot hs ha hc hn hp
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg)) i j)
  exact map _ _ (0 : Fin J → Fin n → Euc d) 0 hseq (gridFill measurable_snd)

theorem nodePoint (hJ : 2 ≤ J) (s h : ℝ)
    {z cache : Ω → Euc d} {previous : Ω → CoarseStored J (Fin d)}
    (hz : Measurable z) (hc : Measurable cache) (hp : Measurable previous) :
    Measurable (fun w => dirApproxNodePoint hJ s h (z w) (cache w) (previous w)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    measurable_coarseStoredEval hJ s h (coarseNode hJ s h i j) hz hc hp

theorem roundData (hJ : 2 ≤ J) (s h a : ℝ)
    {z cache : Ω → Euc d} {previous : Ω → CoarseStored J (Fin d)}
    {g : Ω → Fin J → Fin J → Euc d}
    (hz : Measurable z) (hc : Measurable cache) (hp : Measurable previous) (hg : Measurable g) :
    FamilyMeasurable (fun w => dirApproxV3RoundDataProgram hJ s h (z w) (cache w) a
      (previous w) (g w)) 0 := by
  have hgrid := grid (s := fun _ : Ω => s) (a := fun _ => a)
    (node := fun _ => coarseNode hJ s h) measurable_const measurable_const hc measurable_const
    (nodePoint hJ s h hz hc hp) hg
  exact map _ _ (0 : CoarseArray J (Fin d)) 0 hgrid
    (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)).sub
        ((hc.comp measurable_fst).const_smul (Real.exp (coarseNode hJ s h i j - s))))

theorem valPoint (hJ : 2 ≤ J) {Nv : ℕ} (hNv : 0 < Nv) (s h : ℝ)
    {z cache : Ω → Euc d} {stored : Ω → CoarseStored J (Fin d)}
    (hz : Measurable z) (hc : Measurable cache) (hst : Measurable stored) :
    Measurable (fun w => dirApproxValPoint hJ hNv s h (z w) (cache w) (stored w)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    measurable_coarseStoredEval hJ s h (dirApproxValNode hNv s h i j) hz hc hst

theorem valDerivative (hJ : 2 ≤ J) {Nv : ℕ} (hNv : 0 < Nv) (s h : ℝ)
    {cache : Ω → Euc d} {stored : Ω → CoarseStored J (Fin d)}
    (hc : Measurable cache) (hst : Measurable stored) :
    Measurable (fun w => dirApproxValDerivative hJ hNv s h (cache w) (stored w)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    dirApproxMeasurable_candidateDerivative hJ s h hc hst i (dirApproxValNode hNv s h i j)

theorem residual (hJ : 2 ≤ J) {Nv : ℕ} (hNv : 0 < Nv) (s h a : ℝ)
    {z cache : Ω → Euc d} {stored : Ω → CoarseStored J (Fin d)}
    {g : Ω → Fin J → Fin (Nv + 1) → Euc d}
    (hz : Measurable z) (hc : Measurable cache) (hst : Measurable stored) (hg : Measurable g) :
    FamilyMeasurable (fun w => dirApproxV3ResidualProgram hJ hNv s h (z w) (cache w)
      (stored w) a (g w)) (zeroResidualRecord d J Nv) := by
  have hgrid := grid (s := fun _ : Ω => s) (a := fun _ => a)
    (node := fun _ => dirApproxValNode hNv s h) measurable_const measurable_const hc measurable_const
    (valPoint hJ hNv s h hz hc hst) hg
  let der : Ω × (Fin J → Fin (Nv + 1) → Euc d) → Fin J → Fin (Nv + 1) → Euc d :=
    fun w => dirApproxValDerivative hJ hNv s h (cache w.1) (stored w.1)
  have hd : Measurable der := (valDerivative hJ hNv s h hc hst).comp measurable_fst
  have hm : Measurable (Prod.snd : Ω × (Fin J → Fin (Nv + 1) → Euc d) →
      Fin J → Fin (Nv + 1) → Euc d) := measurable_snd
  have hstat : Measurable (fun w : Ω × (Fin J → Fin (Nv + 1) → Euc d) =>
      approxResidualStatistic (der w) w.2) :=
    approxMeasurable_residualStatistic
      (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hd))
      (fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm))
  have hassembly : Measurable (fun w : Ω × (Fin J → Fin (Nv + 1) → Euc d) =>
      (⟨w.2, der w, approxResidualStatistic (der w) w.2⟩ : ApproxResidualRecord J Nv (Fin d))) :=
    residual_mk hm hd hstat
  exact map _ _ (0 : Fin J → Fin (Nv + 1) → Euc d) (zeroResidualRecord d J Nv) hgrid hassembly

end DiffusionLower.Companion.ProgramMeasurability
