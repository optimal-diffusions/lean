import DiffusionLower.SquareRoot.Construction
import DiffusionLower.Cloud.Witness
import DiffusionLower.Dense.PrivateWitness

/-! # Actual terminal private events of a finite empirical cloud -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.SquareRoot
noncomputable section
set_option maxHeartbeats 1000000

def privateSet {m N : ℕ} (S : Cloud m N) (t0 : ℝ) : Set (Euc m) :=
  {x | ∃ j : Fin N, ‖x - (S j : Euc m)‖ ≤ Cloud.witnessRadius m t0}

theorem measurableSet_joint_privateSet (m N : ℕ) (t0 : ℝ) :
    MeasurableSet {p : Cloud m N × Euc m | p.2 ∈ privateSet p.1 t0} := by
  have he : {p : Cloud m N × Euc m | p.2 ∈ privateSet p.1 t0} =
      ⋃ j : Fin N, {p : Cloud m N × Euc m |
        ‖p.2 - (p.1 j : Euc m)‖ ≤ Cloud.witnessRadius m t0} := by
    ext p
    simp only [privateSet, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun _ => measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_privateSet {m N : ℕ} (S : Cloud m N) (t0 : ℝ) :
    MeasurableSet (privateSet S t0) := by
  have h := (measurableSet_joint_privateSet m N t0).preimage
    (show Measurable (fun x : Euc m => (S,x)) from by fun_prop)
  exact h

/-- Every cloud retains its full private mass at terminal variance, without a
separation or typical-book hypothesis. -/
theorem private_mass_ge {m N : ℕ} (hN : 0 < N) (S : Cloud m N)
    {t0 : ℝ} (ht0 : 0 < t0) :
    ENNReal.ofReal (1-(2/Real.exp 1)^((m : ℝ)/2)) ≤
      smoothed (empiricalPrior S) t0 (privateSet S t0) := by
  have := isProbabilityMeasure_empiricalPrior hN S
  have h := Cloud.witness_mass_ge ht0 (fun j => (S j : Euc m))
    (fun _ => (N : ℝ)⁻¹) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg N))
    (empiricalPrior S) (le_refl _)
  rw [sum_empiricalWeight hN, mul_one] at h
  have hset : (⋃ j : Fin N, Metric.closedBall (S j : Euc m)
      (Cloud.witnessRadius m t0)) = privateSet S t0 := by
    ext x
    simp only [privateSet, Set.mem_ofPred_eq, Set.mem_iUnion,
      Metric.mem_closedBall, dist_eq_norm]
  rw [hset] at h
  exact h

/-- A fixed point independent of the cloud has exponentially small hit
probability after inserting the source's at-most-exponential word count. -/
theorem cloudLaw_private_hit_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ)
    {t0 : ℝ} (ht0 : 0 < t0) (x : Euc m) :
    (cloudLaw m N).real {S | x ∈ privateSet S t0} ≤
      N * (2*(2*Real.exp 1*t0)^((m : ℝ)/2)) := by
  have := isProbabilityMeasure_cloudLaw hm N
  have hset : {S : Cloud m N | x ∈ privateSet S t0} =
      ⋃ j : Fin N, {S : Cloud m N | ‖(S j : Euc m)-x‖ ≤ Cloud.witnessRadius m t0} := by
    ext S
    simp only [privateSet, Set.mem_ofPred_eq, Set.mem_iUnion, norm_sub_rev]
  rw [hset]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    (∑ j : Fin N, (cloudLaw m N).real {S : Cloud m N |
      ‖(S j : Euc m)-x‖ ≤ Cloud.witnessRadius m t0}) =
        ∑ _j : Fin N, (Cloud.reference m).real
          {y : Euc m | ‖y-x‖ ≤ Cloud.witnessRadius m t0} := by
      apply Finset.sum_congr rfl
      intro j _
      have hmap := congrArg (fun μ : Measure (Euc m) => μ
        {y | ‖y-x‖ ≤ Cloud.witnessRadius m t0}) (cloudLaw_map_eval hm j)
      rw [Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)] at hmap
      exact congrArg ENNReal.toReal hmap
    _ ≤ ∑ _j : Fin N, 2*(2*Real.exp 1*t0)^((m : ℝ)/2) :=
      Finset.sum_le_sum fun _ _ => Cloud.reference_small_ball hm ht0 x
    _ = _ := by simp

/-- The same private-event bound for any independently chosen output law. -/
theorem independent_output_private_hit_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ)
    {t0 : ℝ} (ht0 : 0 < t0) (Q : Measure (Euc m)) [IsProbabilityMeasure Q] :
    ((cloudLaw m N).prod Q).real {p | p.2 ∈ privateSet p.1 t0} ≤
      N * (2*(2*Real.exp 1*t0)^((m : ℝ)/2)) := by
  have := isProbabilityMeasure_cloudLaw hm N
  let H : ℝ := N * (2*(2*Real.exp 1*t0)^((m : ℝ)/2))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hb (x : Euc m) : (cloudLaw m N) {S | x ∈ privateSet S t0} ≤ ENNReal.ofReal H := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (cloudLaw_private_hit_le hm N ht0 x)
  have h : ((cloudLaw m N).prod Q) {p | p.2 ∈ privateSet p.1 t0} ≤ ENNReal.ofReal H := by
    rw [Measure.prod_apply_symm (measurableSet_joint_privateSet m N t0)]
    exact (lintegral_mono fun x => hb x).trans_eq (by simp)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal hH, H, Measure.real] using hr

end
end DiffusionLower.SquareRoot
