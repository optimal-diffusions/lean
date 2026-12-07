import SqrtDiffusion.Algorithm.Execution.CoarseFalseContainment

/-! # Original finite-history coarse pre-corrector false-decision bound -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
universe u v
variable {ι : Type u} [Fintype ι] {H : Type v} [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J)

/-- There are exactly J rounds times 2J² potential auxiliary tests. -/
theorem coarsePotential_card : Fintype.card (Fin J × Posterior.HullIndex J) = 2 * J ^ 3 := by
  simp only [Posterior.HullIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

variable (μ : Measure H) [IsFiniteMeasure μ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : MemLp id 2 prior) (hm : ∫ y, ‖y‖ ^ 2 ∂prior ≤ (Fintype.card ι : ℝ))
variable (s h Cstar δ L ell : ℝ) (z : H → EuclideanSpace ℝ ι) (hz : Measurable z)
variable (hh : 0 ≤ h) (hupper : 3 * h ≤ Real.log 2)
variable (hδ : 0 < δ) (hδone : δ ≤ 1) (hδL : δ ≤ L)

include hprior hm hz hh hupper hδ hδone hδL in
omit ell in
theorem coarsePotentialHistoryFalseEvent_probability_le (k : Fin J × Posterior.HullIndex J) :
    (μ.prod (coarseSeedLaw J)) (coarsePotentialHistoryFalseEvent hJ prior s h Cstar δ L z k) ≤
      μ univ * ENNReal.ofReal (4 * Real.exp (-(J : ℝ) / 16)) := by
  have hlo : 1 ≤ Real.exp (3 * h) := Real.one_le_exp_iff.mpr (by linarith)
  have hhi : Real.exp (3 * h) ≤ 2 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hupper
  have hp := coarseSeed_history_aux_projection (ι := ι) μ J k
  have hb := Tests.exactMomentHistoryFalseDecision_probability_le μ prior hprior hm
    (fun _ => s) (fun _ => Real.exp (3 * h)) z
    (fun a => coarsePotentialPoint hJ prior s h Cstar (z a) k) (fun _ => δ) (fun _ => L)
    J (by omega) measurable_const measurable_const hz
    (measurable_coarsePotentialPoint hJ prior s h Cstar hz k) measurable_const measurable_const
    (Eventually.of_forall fun _ => hlo) (Eventually.of_forall fun _ => hhi)
    (Eventually.of_forall fun _ => hδ) (Eventually.of_forall fun _ => hδone) (Eventually.of_forall fun _ => hδL)
  have hA := Tests.measurableSet_exactMomentHistoryFalseDecision prior (fun _ : H => s)
    (fun _ => Real.exp (3 * h)) z (fun a => coarsePotentialPoint hJ prior s h Cstar (z a) k)
    (fun _ => δ) (fun _ => L) J measurable_const measurable_const hz
    (measurable_coarsePotentialPoint hJ prior s h Cstar hz k) measurable_const measurable_const
  change (μ.prod (coarseGaussianBlock J)) _ ≤ _ at hb
  rw [← hp.map_eq, Measure.map_apply hp.measurable hA] at hb
  exact hb

include hprior hm hz hh hupper hδ hδone hδL in
/-- No conditioning on acceptance and exactly one history-mass factor. -/
theorem coarseHistoryFalseEvent_probability_le (hell : 0 < ell)
    (hmargin : 220 * h * L ≤ ell / 2) :
    (μ.prod (coarseSeedLaw J)) (coarseHistoryFalseEvent hJ prior s h Cstar δ L ell z) ≤
      μ univ * ENNReal.ofReal (8 * ((J : ℝ) ^ 3 + 1) * Real.exp (-(J : ℝ) / 16)) := by
  let P := Tests.exactMixedTimeHistoryOrderedFalseDecision prior (fun _ : H => s) z (fun _ => h)
    (fun _ => δ) (fun _ => L) (fun _ => ell) J
  have hP : MeasurableSet P :=
    Tests.measurableSet_exactMixedTimeHistoryOrderedFalseDecision prior (fun _ : H => s) z
      (fun _ => h) (fun _ => δ) (fun _ => L) (fun _ => ell) J measurable_const hz
      measurable_const measurable_const measurable_const measurable_const
  have hp := coarseSeed_history_prefix_projection (ι := ι) μ J
  have hb := Tests.exactMixedTimeHistoryOrderedFalseDecision_probability_le μ prior hprior hm
    (fun _ => s) z (fun _ => h) (fun _ => δ) (fun _ => L) (fun _ => ell) J (by omega)
    measurable_const hz measurable_const measurable_const measurable_const measurable_const
    (Eventually.of_forall fun _ => hh) (Eventually.of_forall fun _ => hupper)
    (Eventually.of_forall fun _ => hδ) (Eventually.of_forall fun _ => hδone)
    (Eventually.of_forall fun _ => hδL) (Eventually.of_forall fun _ => hell)
    (Eventually.of_forall fun _ => hmargin)
  change (μ.prod (prefixSeedLaw J)) P ≤ _ at hb
  rw [← hp.map_eq, Measure.map_apply hp.measurable hP] at hb
  have ha := fun k => coarsePotentialHistoryFalseEvent_probability_le hJ μ prior hprior hm
    s h Cstar δ L z hz hh hupper hδ hδone hδL k
  apply (measure_mono (coarseHistoryFalseEvent_subset hJ prior s h Cstar δ L ell z)).trans
  apply (measure_union_le _ _).trans
  apply (add_le_add hb ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => ha k))).trans
  have he : 0 ≤ Real.exp (-(J : ℝ) / 16) := (Real.exp_pos _).le
  have hcount : (2 * (J : ℝ≥0∞) ^ 3) = ENNReal.ofReal (2 * (J : ℝ) ^ 3) := by simp
  apply le_of_eq
  calc
    _ = μ univ * (ENNReal.ofReal (8 * Real.exp (-(J : ℝ) / 16)) +
        (2 * (J : ℝ≥0∞) ^ 3) * ENNReal.ofReal (4 * Real.exp (-(J : ℝ) / 16))) := by
      simp only [Finset.sum_const, Finset.card_univ, coarsePotential_card, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      ring
    _ = _ := by
      rw [hcount, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring

end SqrtDiffusion.Algorithm.Execution
