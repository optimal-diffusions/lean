import SqrtDiffusion.Posterior.PositiveSecondMoment
import SqrtDiffusion.Posterior.GaussianWeightedVectorReplica
import SqrtDiffusion.Posterior.ExponentialMoments

/-! # Actual positive weighted covariance comparisons for Gaussian likelihoods -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Exact Euclidean coordinates for a real matrix, preserving its Frobenius norm. -/
def realMatrixEuclideanCoordinates (A : ι → ι → ℝ) : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

omit [MeasurableSpace Ω] in
theorem norm_realMatrixEuclideanCoordinates (A : ι → ι → ℝ) :
    ‖realMatrixEuclideanCoordinates A‖ = Real.sqrt (frobeniusSq A) := by
  rw [EuclideanSpace.norm_eq]
  simp only [realMatrixEuclideanCoordinates, WithLp.ofLp_toLp, Real.norm_eq_abs,
    sq_abs, Fintype.sum_prod_type, frobeniusSq]

omit [MeasurableSpace Ω] in
/-- The rank-one action has exactly norm `|r| ‖u‖²`. -/
theorem norm_realMatrixEuclideanCoordinates_rank_one (r : ℝ) (u : EuclideanSpace ℝ ι) :
    ‖realMatrixEuclideanCoordinates (fun i j => r * (u i * u j))‖ = |r| * ‖u‖ ^ 2 := by
  rw [norm_realMatrixEuclideanCoordinates, sqrt_frobeniusSq_const_mul, frobeniusSq_real_rank_one]
  have heq : ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
  rw [heq, Real.sqrt_sq (sq_nonneg _)]

/-- An actual weighted second moment is integrable entrywise from its
weighted radial second moment, with no dimension multiplier. -/
theorem integrable_coordinate_product_of_weighted_norm_sq (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hr : Measurable r) (hU : Measurable U)
    (hi : Integrable (fun ω => |r ω| * ‖U ω‖ ^ 2) μ) (i j : ι) :
    Integrable (fun ω => r ω * (U ω i * U ω j)) μ := by
  refine hi.mono' (by fun_prop) ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hi : |U ω i| ≤ ‖U ω‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (U ω) i
  have hj : |U ω j| ≤ ‖U ω‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (U ω) j
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [pow_two] using mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)

/-- Frobenius norm of an actual weighted second moment is bounded by its
weighted radial moment. This trace comparison is used only for the tail. -/
theorem sqrt_frobeniusSq_realWeightedSecondMoment_le_integral (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hr : Measurable r) (hU : Measurable U)
    (hi : Integrable (fun ω => |r ω| * ‖U ω‖ ^ 2) μ) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) ≤ ∫ ω, |r ω| * ‖U ω‖ ^ 2 ∂μ := by
  let F := fun ω => realMatrixEuclideanCoordinates (fun i j => r ω * (U ω i * U ω j))
  have hmF : Measurable F := by dsimp [F, realMatrixEuclideanCoordinates]; fun_prop
  have hiF : Integrable F μ := by
    refine hi.mono' hmF.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => (norm_realMatrixEuclideanCoordinates_rank_one _ _).le
  have heq : realMatrixEuclideanCoordinates (realWeightedSecondMoment μ r U) = ∫ ω, F ω ∂μ := by
    ext p
    have hp := (EuclideanSpace.proj p).integral_comp_comm hiF
    simpa only [EuclideanSpace.coe_proj, realMatrixEuclideanCoordinates,
      realWeightedSecondMoment, F] using hp
  rw [← norm_realMatrixEuclideanCoordinates, heq]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with ω
  exact norm_realMatrixEuclideanCoordinates_rank_one _ _

/-- Positive matrix truncation retains the actual unweighted Frobenius norm
on the bounded part, and uses a radial trace estimate only on the tail. -/
theorem sqrt_frobeniusSq_realWeightedSecondMoment_le_split (r : Ω → ℝ)
    (U : Ω → EuclideanSpace ℝ ι) (hr : Measurable r) (hU : Measurable U)
    (hrpos : ∀ ω, 0 ≤ r ω) (C R : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ ω, ‖U ω‖ ≤ R → r ω ≤ C)
    (hi0 : Integrable (fun ω => ‖U ω‖ ^ 2) μ)
    (hir : Integrable (fun ω => r ω * ‖U ω‖ ^ 2) μ) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) ≤
      C * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        ∫ ω, if R < ‖U ω‖ then r ω * ‖U ω‖ ^ 2 else 0 ∂μ := by
  classical
  let A : Set Ω := {ω | ‖U ω‖ ≤ R}
  let rb := A.indicator r
  let rt := Aᶜ.indicator r
  have hA : MeasurableSet A := hU.norm measurableSet_Iic
  have hmB : Measurable rb := hr.indicator hA
  have hmT : Measurable rt := hr.indicator hA.compl
  have hB : ∀ ω, 0 ≤ rb ω ∧ rb ω ≤ C := by
    intro ω
    by_cases hω : ω ∈ A
    · simpa only [rb, Set.indicator_of_mem hω] using ⟨hrpos ω, hcap ω hω⟩
    · simp only [rb, Set.indicator_of_notMem hω]
      exact ⟨le_rfl, hC⟩
  have hT : ∀ ω, 0 ≤ rt ω ∧ rt ω ≤ r ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [rt, Set.indicator_of_notMem (show ω ∉ Aᶜ by simpa using hω)]
      exact ⟨le_rfl, hrpos ω⟩
    · simp only [rt, Set.indicator_of_mem (show ω ∈ Aᶜ from hω)]
      exact ⟨hrpos ω, le_rfl⟩
  have hiAbs : Integrable (fun ω => |r ω| * ‖U ω‖ ^ 2) μ := by
    simpa only [abs_of_nonneg (hrpos _)] using hir
  have hiBase (i j : ι) : Integrable (fun ω => U ω i * U ω j) μ := by
    have h := integrable_coordinate_product_of_weighted_norm_sq (fun _ => 1) U measurable_const hU
      (by simpa using hi0) i j
    simpa using h
  have hiB := integrable_weighted_coordinate_product_of_le rb (fun _ => C) U hmB
    (fun _ => by fun_prop) (Filter.Eventually.of_forall hB)
    (fun i j => (hiBase i j).const_mul C)
  have hiW := integrable_coordinate_product_of_weighted_norm_sq r U hr hU hiAbs
  have hiT := integrable_weighted_coordinate_product_of_le rt r U hmT
    (fun _ => by fun_prop) (Filter.Eventually.of_forall hT) hiW
  have hsplit : realWeightedSecondMoment μ r U =
      fun i j => realWeightedSecondMoment μ rb U i j + realWeightedSecondMoment μ rt U i j := by
    funext i j
    have heq (ω : Ω) : r ω * (U ω i * U ω j) =
        rb ω * (U ω i * U ω j) + rt ω * (U ω i * U ω j) := by
      by_cases hω : ω ∈ A <;> simp [rb, rt, hω]
    simp only [realWeightedSecondMoment]
    simp_rw [heq]
    exact integral_add (hiB i j) (hiT i j)
  have hbound := sqrt_frobeniusSq_realWeightedSecondMoment_mono rb (fun _ => C) U hiB
    (fun i j => (hiBase i j).const_mul C) (Filter.Eventually.of_forall hB)
  have heqC : realWeightedSecondMoment μ (fun _ => C) U =
      fun i j => C * secondMomentMatrix (μ := μ) U i j := by
    funext i j
    exact integral_const_mul _ _
  rw [heqC, sqrt_frobeniusSq_const_mul, abs_of_nonneg hC] at hbound
  have hiTail : Integrable (fun ω => |rt ω| * ‖U ω‖ ^ 2) μ := by
    refine hir.mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), abs_of_nonneg (hT ω).1]
    exact mul_le_mul_of_nonneg_right (hT ω).2 (sq_nonneg _)
  calc
    _ ≤ Real.sqrt (frobeniusSq (realWeightedSecondMoment μ rb U)) +
        Real.sqrt (frobeniusSq (realWeightedSecondMoment μ rt U)) := by
      rw [hsplit]
      exact sqrt_frobeniusSq_add_le _ _
    _ ≤ C * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        ∫ ω, |rt ω| * ‖U ω‖ ^ 2 ∂μ := add_le_add hbound
      (sqrt_frobeniusSq_realWeightedSecondMoment_le_integral rt U hmT hU hiTail)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ω
      by_cases hω : ‖U ω‖ ≤ R
      · simp [rt, A, hω, not_lt.mpr hω]
      · simp [rt, A, hω, lt_of_not_ge hω, abs_of_nonneg (hrpos ω)]

/-- Actual exponential radial moment ensures integrability of the weighted
second moment used in the unbounded replica. -/
theorem integrable_gaussianWeighted_norm_sq (t c₁ : ℝ) (hc : 0 < c₁) (ht : t ^ 2 ≤ c₁ / 2)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c₁ * ‖U ω‖ ^ 2)) μ) :
    Integrable (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2) * ‖U ω‖ ^ 2) μ := by
  have ha : 0 < c₁ - t ^ 2 / 2 := by nlinarith [sq_nonneg t]
  have hi := integrable_rpow_mul_exp_of_exponential (μ := μ) (Θ := fun ω => ‖U ω‖ ^ 2)
    (by fun_prop) (fun _ => sq_nonneg _) (p := 1) (b := t ^ 2 / 2) (a := c₁ - t ^ 2 / 2)
    (by positivity) ha (by simpa only [add_sub_cancel] using hexp)
  simpa only [Real.rpow_one, mul_comm, div_mul_eq_mul_div] using hi

/-- Tail weighted second moments follow from the actual exponential moment. -/
theorem integral_gaussianWeighted_norm_sq_tail_le (t c₁ K R : ℝ) (hc : 0 < c₁)
    (ht : t ^ 2 ≤ c₁ / 2) (hR : 0 ≤ R)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c₁ * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c₁ * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K) :
    (∫ ω, if R < ‖U ω‖ then Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2) * ‖U ω‖ ^ 2 else 0 ∂μ) ≤
      (4 / c₁) * Real.exp (K - c₁ * R ^ 2 / 4) := by
  have ha : 0 < c₁ / 4 := by positivity
  have hcoef : t ^ 2 / 2 + 2 * (c₁ / 4) ≤ c₁ := by nlinarith
  have hm : Measurable (fun ω => ‖U ω‖ ^ 2) := by fun_prop
  have hsmall : Integrable (fun ω => Real.exp ((t ^ 2 / 2 + 2 * (c₁ / 4)) * ‖U ω‖ ^ 2)) μ := by
    refine hexp.mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  have hmoment : (∫ ω, Real.exp ((t ^ 2 / 2 + 2 * (c₁ / 4)) * ‖U ω‖ ^ 2) ∂μ) ≤ Real.exp K := by
    apply (integral_mono hsmall hexp (fun ω => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)))).trans hK
  have htail := integral_weightedExpTail_le_of_moment_bound hm (fun _ => sq_nonneg _)
    (p := 1) (a := c₁ / 4) (b := t ^ 2 / 2) (R := R ^ 2) (by positivity) ha hsmall hmoment
  have hir := integrable_gaussianWeighted_norm_sq t c₁ hc ht U hU hexp
  have hit : Integrable (fun ω => if R < ‖U ω‖ then Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2) * ‖U ω‖ ^ 2 else 0) μ := by
    exact hir.indicator (measurableSet_lt measurable_const hU.norm)
  have hiTail := integrable_weightedExpTail hm (fun _ => sq_nonneg _)
    (p := 1) (a := c₁ / 4) (b := t ^ 2 / 2) (R := R ^ 2) (by positivity) ha hsmall
  have hle : (∫ ω, if R < ‖U ω‖ then Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2) * ‖U ω‖ ^ 2 else 0 ∂μ) ≤
      ∫ ω, weightedExpTail (fun ω => ‖U ω‖ ^ 2) 1 (t ^ 2 / 2) (R ^ 2) ω ∂μ := by
    apply integral_mono hit hiTail
    intro ω
    unfold weightedExpTail
    dsimp only
    by_cases hω : R < ‖U ω‖
    · have hs : R ^ 2 ≤ ‖U ω‖ ^ 2 := by nlinarith [norm_nonneg (U ω)]
      simp only [ite_eq_left hω, ite_eq_left hs, Real.rpow_one]
      rw [div_mul_eq_mul_div, mul_comm]
    · rw [ite_eq_right hω]
      split_ifs <;> positivity
  have hf : momentFactor 1 (c₁ / 4) = 4 / c₁ := by
    unfold momentFactor
    rw [Real.rpow_one]
    field_simp
  calc
    _ ≤ momentFactor 1 (c₁ / 4) * Real.exp (K - c₁ / 4 * R ^ 2) := hle.trans htail
    _ = _ := by rw [hf]; congr 2; ring

/-- Covariance control for the actual positive Gaussian weight, retaining
Frobenius on the bounded part and using the exponential moment only in the tail. -/
theorem sqrt_frobeniusSq_gaussianWeightedSecondMoment_le (t c₁ K R : ℝ) (hc : 0 < c₁)
    (ht : t ^ 2 ≤ c₁ / 2) (hR : 0 ≤ R) (hsmall : t ^ 2 * R ^ 2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c₁ * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c₁ * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)) U)) ≤
      2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        (4 / c₁) * Real.exp (K - c₁ * R ^ 2 / 4) := by
  let r := fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)
  have hir := integrable_gaussianWeighted_norm_sq t c₁ hc ht U hU hexp
  have hi0 : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    refine hir.mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := Real.one_le_exp (show 0 ≤ t ^ 2 * ‖U ω‖ ^ 2 / 2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖U ω‖)]
  have hs := sqrt_frobeniusSq_realWeightedSecondMoment_le_split r U (by dsimp [r]; fun_prop)
    hU (fun _ => Real.exp_nonneg _) 2 R (by positivity) (fun ω hω => by
      apply exp_le_two_of_le_half
      have hn : ‖U ω‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
      nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg t)]) hi0 hir
  exact hs.trans (add_le_add le_rfl
    (integral_gaussianWeighted_norm_sq_tail_le t c₁ K R hc ht hR U hU hexp hK))

/-- Choosing the cutoff beyond the exponential-moment scale removes its
logarithmic offset from the tail bound, without weakening the covariance term. -/
theorem sqrt_frobeniusSq_gaussianWeightedSecondMoment_le_cutoff (t c₁ K R : ℝ) (hc : 0 < c₁)
    (ht : t ^ 2 ≤ c₁ / 2) (hR : 0 ≤ R) (hsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcut : 8 * K / c₁ ≤ R ^ 2)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c₁ * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c₁ * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      (fun ω => Real.exp (t ^ 2 * ‖U ω‖ ^ 2 / 2)) U)) ≤
      2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        (4 / c₁) * Real.exp (-c₁ * R ^ 2 / 8) := by
  have hs := (div_le_iff₀ hc).mp hcut
  apply (sqrt_frobeniusSq_gaussianWeightedSecondMoment_le t c₁ K R hc ht hR hsmall U hU hexp hK).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

end SqrtDiffusion.Posterior
