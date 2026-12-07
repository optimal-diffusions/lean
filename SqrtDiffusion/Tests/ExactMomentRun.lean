import SqrtDiffusion.Tests.ExactFiniteDifference
import SqrtDiffusion.Oracle.Queries
import SqrtDiffusion.Tests.RootMeanSquareGeometry

/-! # Actual common-step exact moment probes with nominal-cache reuse

Generic field calls are in normalized coordinates. Physical score values
require the existing Tweedie bridge; they are not equated to arbitrary fields.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def exactProbeNormMax (N : ℕ) (gs : Fin N → E) : ℝ≥0 :=
  Finset.univ.sup (fun i => ‖gs i‖₊)

def exactProbeCommonStep (u : ℝ) (x : E) (δ : ℝ) (N : ℕ) (gs : Fin N → E) : ℝ :=
  (1 / 1000000 : ℝ) * δ /
    (finiteDifferenceRadius u x ^ 3 * (1 + (exactProbeNormMax N gs : ℝ)) ^ 3)

theorem norm_le_exactProbeNormMax (N : ℕ) (gs : Fin N → E) (i : Fin N) :
    ‖gs i‖ ≤ (exactProbeNormMax N gs : ℝ) := by
  exact_mod_cast (Finset.le_sup (f := fun i => ‖gs i‖₊) (Finset.mem_univ i))

theorem exactProbeCommonStep_pos (u : ℝ) (x : E) (δ : ℝ) (hδ : 0 < δ)
    (N : ℕ) (gs : Fin N → E) : 0 < exactProbeCommonStep u x δ N gs := by
  have hR := finiteDifferenceRadius_ge_one u x
  unfold exactProbeCommonStep
  positivity

theorem exactProbeCommonStep_le (u : ℝ) (x : E) (δ : ℝ) (hδ : 0 < δ)
    (N : ℕ) (gs : Fin N → E) (i : Fin N) :
    exactProbeCommonStep u x δ N gs ≤ δ * finiteDifferenceBaseStep u x (gs i) := by
  have hR : 0 < finiteDifferenceRadius u x := lt_of_lt_of_le (by norm_num) (finiteDifferenceRadius_ge_one u x)
  have hM : 0 ≤ (exactProbeNormMax N gs : ℝ) := (exactProbeNormMax N gs).coe_nonneg
  have hG := norm_nonneg (gs i)
  have hn := norm_le_exactProbeNormMax N gs i
  have hp := pow_le_pow_left₀ (show 0 ≤ 1 + ‖gs i‖ by positivity) (show 1 + ‖gs i‖ ≤ 1 + (exactProbeNormMax N gs : ℝ) by linarith) 3
  unfold exactProbeCommonStep finiteDifferenceBaseStep finiteDifferenceLambda
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ δ * finiteDifferenceRadius u x ^ 3 by positivity)
  nlinarith [mul_nonneg (mul_nonneg hδ.le (pow_nonneg hR.le 3)) (pow_nonneg (by positivity : 0 ≤ 1 + ‖gs i‖) 3)]

/-- The finite norm maximum is attained on every nonempty source array. -/
theorem exactProbeNormMax_attained (N : ℕ) (hN : 0 < N) (gs : Fin N → E) :
    ∃ i : Fin N, (exactProbeNormMax N gs : ℝ) = ‖gs i‖ := by
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hs (fun i => ‖gs i‖₊)
  exact ⟨i, congrArg (fun r : ℝ≥0 => (r : ℝ)) hi⟩

/-- The common-step denominator is exactly the source maximum of cubed shifted norms. -/
theorem exactProbeNormMax_shifted_cube (N : ℕ) (hN : 0 < N) (gs : Fin N → E) :
    (1 + (exactProbeNormMax N gs : ℝ)) ^ 3 =
      Finset.univ.sup' (show (Finset.univ : Finset (Fin N)).Nonempty from ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
        (fun i => (1 + ‖gs i‖) ^ 3) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exactProbeNormMax_attained N hN gs
    rw [hi]
    exact Finset.le_sup' (f := fun j : Fin N => (1 + ‖gs j‖) ^ 3) (Finset.mem_univ i)
  · apply Finset.sup'_le
    intro i _
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_le_exactProbeNormMax N gs i) 1) 3

theorem measurable_exactProbeNormMax (N : ℕ) : Measurable (exactProbeNormMax (ι := ι) N) := by
  have hh (t : Finset (Fin N)) : Measurable (fun gs : Fin N → E => t.sup (fun i => ‖gs i‖₊)) := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using (measurable_const : Measurable (fun _ : Fin N → E => (⊥ : ℝ≥0)))
    | @insert i t hi ih =>
      simpa only [Finset.sup_insert] using ((measurable_pi_apply i).nnnorm.max ih)
  exact hh Finset.univ

theorem measurable_exactProbeCommonStep (u : ℝ) (x : E) (δ : ℝ) (N : ℕ) :
    Measurable (exactProbeCommonStep u x δ N) := by
  have hm := (measurable_exactProbeNormMax (ι := ι) N).coe_nnreal_real
  unfold exactProbeCommonStep
  fun_prop

structure ExactMomentRun (N : ℕ) where
  step : ℝ
  nominalMean : E
  offset : E
  probes : Fin N → E
  momentStatistic : ℝ
  traceEstimate : ℝ
  evaluations : List (Oracle.ScoreEvaluation (ι := ι))

def runExactMomentCached (field : ℝ → E → E) (u v : ℝ) (x cache nominal : E)
    (δ : ℝ) (N : ℕ) (gs : Fin N → E) : ExactMomentRun (ι := ι) N :=
  let ε := exactProbeCommonStep u x δ N gs
  let ζ := v⁻¹ • nominal - cache
  let H : Fin N → E := fun i => (v⁻¹) ^ 2 • (ε⁻¹ • (field u (x + ε • gs i) - nominal)) +
    ⟪ζ, gs i⟫ • ζ
  ⟨ε, nominal, ζ, H, Real.sqrt ((N : ℝ)⁻¹ * ∑ i, ‖H i‖ ^ 2),
    (N : ℝ)⁻¹ * ∑ i, ⟪gs i, H i⟫,
    List.ofFn (fun i : Fin N => ⟨u, x + ε • gs i⟩)⟩

def runExactMoment (field : ℝ → E → E) (u v : ℝ) (x cache : E)
    (δ : ℝ) (N : ℕ) (gs : Fin N → E) : ExactMomentRun (ι := ι) N :=
  let r := runExactMomentCached field u v x cache (field u x) δ N gs
  { r with evaluations := ⟨u, x⟩ :: r.evaluations }

theorem runExactMomentCached_count (field : ℝ → E → E) (u v : ℝ) (x cache nominal : E)
    (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    (runExactMomentCached field u v x cache nominal δ N gs).evaluations.length = N := by
  simp [runExactMomentCached]

theorem runExactMoment_count (field : ℝ → E → E) (u v : ℝ) (x cache : E)
    (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    (runExactMoment field u v x cache δ N gs).evaluations.length = N + 1 := by
  simp [runExactMoment, runExactMomentCached_count]

theorem runExactMoment_cached_reuse (field : ℝ → E → E) (u v : ℝ) (x cache : E)
    (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    let full := runExactMoment field u v x cache δ N gs
    let cached := runExactMomentCached field u v x cache (field u x) δ N gs
    full.nominalMean = cached.nominalMean ∧ full.offset = cached.offset ∧
      full.probes = cached.probes ∧ full.momentStatistic = cached.momentStatistic ∧
      full.traceEstimate = cached.traceEstimate ∧ full.evaluations.tail = cached.evaluations := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runExactMomentCached_evaluations (field : ℝ → E → E) (u v : ℝ) (x cache nominal : E)
    (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    (runExactMomentCached field u v x cache nominal δ N gs).evaluations =
      List.ofFn (fun i : Fin N => (⟨u, x + exactProbeCommonStep u x δ N gs • gs i⟩ : Oracle.ScoreEvaluation)) := rfl

theorem runExactMoment_evaluations (field : ℝ → E → E) (u v : ℝ) (x cache : E)
    (δ : ℝ) (N : ℕ) (gs : Fin N → E) :
    (runExactMoment field u v x cache δ N gs).evaluations =
      ⟨u, x⟩ :: List.ofFn (fun i : Fin N => (⟨u, x + exactProbeCommonStep u x δ N gs • gs i⟩ : Oracle.ScoreEvaluation)) := rfl

/-- Physical exact score values match the recorded normalized values at the fixed evaluation time. -/
theorem exactMoment_physical_evaluation (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (q : Oracle.ScoreEvaluation (ι := ι)) (hq : q.time = u) :
    q.evaluate (fun _ => Oracle.physicalScore μ u) = Channel.posteriorMean μ u q.point := by
  unfold Oracle.ScoreEvaluation.evaluate Oracle.ScoreEvaluation.variance Oracle.ScoreEvaluation.physicalPoint
  rw [hq]
  exact (Oracle.physical_tweedie μ u q.point).symm

theorem measurable_runExactMomentCached_probe (field : ℝ → E → E)
    (u v : ℝ) (hfield : Measurable (field u)) (x cache nominal : E) (δ : ℝ) (N : ℕ) (i : Fin N) :
    Measurable (fun gs : Fin N → E => (runExactMomentCached field u v x cache nominal δ N gs).probes i) := by
  have hstep := measurable_exactProbeCommonStep u x δ N
  have hpoint : Measurable (fun gs : Fin N → E => x + exactProbeCommonStep u x δ N gs • gs i) := by fun_prop
  have hm := hfield.comp hpoint
  dsimp [runExactMomentCached]
  fun_prop

theorem measurable_runExactMomentCached_momentStatistic (field : ℝ → E → E)
    (u v : ℝ) (hfield : Measurable (field u)) (x cache nominal : E) (δ : ℝ) (N : ℕ) :
    Measurable (fun gs : Fin N → E => (runExactMomentCached field u v x cache nominal δ N gs).momentStatistic) := by
  have hm (i : Fin N) := measurable_runExactMomentCached_probe field u v hfield x cache nominal δ N i
  change Measurable (fun gs : Fin N → E => Real.sqrt ((N : ℝ)⁻¹ * ∑ i, ‖(runExactMomentCached field u v x cache nominal δ N gs).probes i‖ ^ 2))
  have hs := Finset.measurable_sum Finset.univ (fun i _ => (hm i).norm.pow_const 2)
  exact (hs.const_mul _).sqrt

theorem measurable_runExactMomentCached_traceEstimate (field : ℝ → E → E)
    (u v : ℝ) (hfield : Measurable (field u)) (x cache nominal : E) (δ : ℝ) (N : ℕ) :
    Measurable (fun gs : Fin N → E => (runExactMomentCached field u v x cache nominal δ N gs).traceEstimate) := by
  have hm (i : Fin N) := measurable_runExactMomentCached_probe field u v hfield x cache nominal δ N i
  change Measurable (fun gs : Fin N → E => (N : ℝ)⁻¹ * ∑ i, ⟪gs i, (runExactMomentCached field u v x cache nominal δ N gs).probes i⟫)
  exact (Finset.measurable_sum Finset.univ (fun i _ => (measurable_pi_apply i).inner (hm i))).const_mul _

end SqrtDiffusion.Tests
