import SqrtDiffusion.Posterior.SmallTiltMoments
import SqrtDiffusion.Posterior.GaussianWeightedSecondMoment
import SqrtDiffusion.Posterior.ComplexSecondMoment

/-! Weighted Frobenius moments at the original covariance scale.
The source statement and explicit sector-independent constants were separately
reviewed by `upper_hygiene` and approved before proof implementation. -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- Exponential integrability derives genuine weighted coordinate products. -/
theorem integrable_exp_weighted_coordinate_products
    (Θ : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hΘm : Measurable Θ) (hUm : Measurable U) (hUΘ : ∀ x, ‖U x‖^2 ≤ Θ x)
    {κ a : ℝ} (hκ : 0 < κ) (ha : a ≤ κ/2)
    (hexp : Integrable (fun x => Real.exp (κ*Θ x)) μ) :
    ∀ i j, Integrable (fun x => Real.exp (a*Θ x)*(U x i*U x j)) μ := by
  have hΘ : ∀ x, 0 ≤ Θ x := fun x => (sq_nonneg _).trans (hUΘ x)
  have hi : Integrable (fun x => Θ x*Real.exp (a*Θ x)) μ := by
    have hh := integrable_rpow_mul_exp_of_exponential hΘm hΘ
      (p := 1) (a := κ-a) (b := a) (by norm_num) (by linarith)
      (by simpa only [add_sub_cancel] using hexp)
    simpa only [Real.rpow_one] using hh
  have hr : Integrable (fun x => |Real.exp (a*Θ x)| *‖U x‖^2) μ := by
    apply hi.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hUΘ x) (Real.exp_nonneg (a*Θ x))
  exact integrable_coordinate_product_of_weighted_norm_sq (fun x => Real.exp (a*Θ x))
    U (by fun_prop) hUm hr

/-- The real positive replica integrand is genuinely integrable on the product. -/
theorem integrable_prod_exp_weighted_inner_sq
    (Θ : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hΘm : Measurable Θ) (hUm : Measurable U) (hUΘ : ∀ x, ‖U x‖^2 ≤ Θ x)
    {κ a : ℝ} (hκ : 0 < κ) (ha : a ≤ κ/2)
    (hexp : Integrable (fun x => Real.exp (κ*Θ x)) μ) :
    Integrable (fun p : Ω × Ω => Real.exp (a*Θ p.1)*Real.exp (a*Θ p.2)*
      ⟪U p.1,U p.2⟫^2) (μ.prod μ) := by
  have h := integrable_exp_weighted_coordinate_products Θ U hΘm hUm hUΘ hκ ha hexp
  have hc (i j) : Integrable (fun x => (Real.exp (a*Θ x) : ℂ)*
      ((U x i*U x j : ℝ) : ℂ)) μ := by
    have hi := (h i j).ofReal (𝕜 := ℂ)
    change Integrable (fun x => ((Real.exp (a*Θ x)*(U x i*U x j) : ℝ) : ℂ)) μ at hi
    simpa only [Complex.ofReal_mul] using hi
  have hh := (integrable_prod_complex_weighted_inner_sq
    (fun x => (Real.exp (a*Θ x) : ℂ)) U hc).re
  simpa only [RCLike.re_eq_complex_re, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hh


/-- Exact Frobenius-square log-convex interpolation from the independent-copy
identity; all intermediate integrability is derived from one exponential moment. -/
theorem frobeniusSq_weighted_exp_interpolation
    (Θ : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hΘm : Measurable Θ) (hUm : Measurable U) (hUΘ : ∀ x, ‖U x‖^2 ≤ Θ x)
    {κ a : ℝ} (hκ : 0 < κ) (ha0 : 0 ≤ a) (ha : a ≤ κ/2)
    (hexp : Integrable (fun x => Real.exp (κ*Θ x)) μ) :
    frobeniusSq (realWeightedSecondMoment μ (fun x => Real.exp (a*Θ x)) U) ≤
      frobeniusSq (secondMomentMatrix (μ := μ) U)^(1-2*a/κ) *
      frobeniusSq (realWeightedSecondMoment μ (fun x => Real.exp ((κ/2)*Θ x)) U)^(2*a/κ) := by
  let g : Ω × Ω → ℝ := fun p => ⟪U p.1,U p.2⟫^2
  let ρ := positiveWeightMeasure (μ.prod μ) g
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hg0 : ∀ p, 0 ≤ g p := fun p => sq_nonneg _
  have hgi : Integrable g (μ.prod μ) := by
    have hh := integrable_prod_exp_weighted_inner_sq Θ U hΘm hUm hUΘ hκ
      (show (0 : ℝ) ≤ κ/2 by positivity) hexp
    simpa only [zero_mul, Real.exp_zero, one_mul] using hh
  let : IsFiniteMeasure ρ := by
    constructor
    change (μ.prod μ).withDensity (fun x => ENNReal.ofReal (g x)) univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)]
    exact ENNReal.ofReal_lt_top
  have hrep (t : ℝ) (ht : t ≤ κ/2) :
      (∫ p, Real.exp (t*(Θ p.1+Θ p.2)) ∂ρ) =
        frobeniusSq (realWeightedSecondMoment μ (fun x => Real.exp (t*Θ x)) U) := by
    rw [integral_positiveWeightMeasure_eq_weighted g _ hgm (Filter.Eventually.of_forall hg0)]
    have heq (p : Ω × Ω) : g p • Real.exp (t*(Θ p.1+Θ p.2)) =
        Real.exp (t*Θ p.1)*Real.exp (t*Θ p.2)*⟪U p.1,U p.2⟫^2 := by
      rw [smul_eq_mul, mul_add, Real.exp_add]
      dsimp [g]
      ring
    simp_rw [heq]
    exact integral_prod_real_weighted_inner_sq _ U
      (integrable_exp_weighted_coordinate_products Θ U hΘm hUm hUΘ hκ ht hexp)
  have hρexp : Integrable (fun p => Real.exp ((κ/2)*(Θ p.1+Θ p.2))) ρ := by
    apply integrable_positiveWeightMeasure_of_weighted g _ hgm (Filter.Eventually.of_forall hg0)
    have hh := integrable_prod_exp_weighted_inner_sq Θ U hΘm hUm hUΘ hκ (le_refl (κ/2)) hexp
    convert hh using 1
    ext p
    rw [smul_eq_mul, mul_add, Real.exp_add]
    dsimp [g]
    ring
  have hΘ : ∀ x, 0 ≤ Θ x := fun x => (sq_nonneg _).trans (hUΘ x)
  have hα : 2*a/κ ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hκ]
      linarith
  have hh := integral_exp_mul_le_mass_rpow
    (μ := ρ) (fun p : Ω × Ω => (κ/2)*(Θ p.1+Θ p.2))
    (by fun_prop) (fun p => mul_nonneg (by positivity) (add_nonneg (hΘ _) (hΘ _))) hρexp hα
  have heq (p : Ω × Ω) : 2*a/κ*((κ/2)*(Θ p.1+Θ p.2)) = a*(Θ p.1+Θ p.2) := by
    field_simp
  simp_rw [heq] at hh
  have hmass : ρ.real univ = frobeniusSq (secondMomentMatrix (μ := μ) U) := by
    have hzero := hrep 0 (by positivity)
    have hM : realWeightedSecondMoment μ (fun _ => 1) U = secondMomentMatrix (μ := μ) U := by
      ext i j
      simp [realWeightedSecondMoment, secondMomentMatrix]
    simpa only [zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one, hM] using hzero
  rw [hrep a ha, hrep (κ/2) le_rfl, hmass] at hh
  exact hh


omit [IsFiniteMeasure μ] in
/-- Endpoint envelope used only at the far end of the log-convex interpolation. -/
theorem weighted_secondMoment_half_exp_le
    (Θ : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hΘm : Measurable Θ) (hUm : Measurable U) (hUΘ : ∀ x, ‖U x‖^2 ≤ Θ x)
    {κ K : ℝ} (hκ : 0 < κ)
    (hexp : Integrable (fun x => Real.exp (κ*Θ x)) μ)
    (hbudget : (∫ x, Real.exp (κ*Θ x) ∂μ) ≤ Real.exp K) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => Real.exp (κ/2*Θ x)) U)) ≤
      max 1 (2/κ)*Real.exp K := by
  have hΘ : ∀ x, 0 ≤ Θ x := fun x => (sq_nonneg _).trans (hUΘ x)
  have hpoint (x) : |Real.exp (κ/2*Θ x)| * ‖U x‖^2 ≤ (2/κ)*Real.exp (κ*Θ x) := by
    have hp := rpow_le_momentFactor_exp (hΘ x) (p := 1) (a := κ/2) (by norm_num) (by positivity)
    simp only [Real.rpow_one, momentFactor] at hp
    have hm := mul_le_mul_of_nonneg_left ((hUΘ x).trans hp) (Real.exp_nonneg (κ/2*Θ x))
    rw [abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (κ*Θ x) = Real.exp (κ/2*Θ x)*Real.exp (κ/2*Θ x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    convert hm using 1
    ring
  have hi : Integrable (fun x => |Real.exp (κ/2*Θ x)| * ‖U x‖^2) μ := by
    apply (hexp.const_mul (2/κ)).mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpoint x
  calc
    _ ≤ ∫ x, |Real.exp (κ/2*Θ x)| * ‖U x‖^2 ∂μ :=
      sqrt_frobeniusSq_realWeightedSecondMoment_le_integral _ U (by fun_prop) hUm hi
    _ ≤ ∫ x, (2/κ)*Real.exp (κ*Θ x) ∂μ := integral_mono hi (hexp.const_mul _) hpoint
    _ = (2/κ)*(∫ x, Real.exp (κ*Θ x) ∂μ) := integral_const_mul _ _
    _ ≤ (2/κ)*Real.exp K := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- The fixed coefficient in the source weighted-moment exponential bound. -/
def weightedSecondMomentGrowthConstant (κ : ℝ) : ℝ :=
  (2/κ)*(1+Real.log (max 1 (2/κ)))

/-- Frozen `eq:weighted-second-moment`, retaining every positive initial scale L.
No probability normalization or lower bound L>=1 is imposed. -/
theorem weighted_second_moment_log_bound
    (Θ : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hΘm : Measurable Θ) (hUm : Measurable U) (hUΘ : ∀ x, ‖U x‖^2 ≤ Θ x)
    {κ K L a : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 0 < L)
    (ha0 : 0 ≤ a) (ha : a ≤ κ/2)
    (hexp : Integrable (fun x => Real.exp (κ*Θ x)) μ)
    (hbudget : (∫ x, Real.exp (κ*Θ x) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => Real.exp (a*Θ x)) U)) ≤
      L*Real.exp (weightedSecondMomentGrowthConstant κ*a*(K+1+max 0 (-Real.log L))) := by
  let B : ℝ := max 1 (2/κ)
  let α : ℝ := 2*a/κ
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hα : α ∈ Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [α]; positivity
    · dsimp [α]; rw [div_le_one hκ]; linarith
  have hnonneg (A : ι → ι → ℝ) : 0 ≤ frobeniusSq A := by unfold frobeniusSq; positivity
  have hsqrt (x r : ℝ) (hx : 0 ≤ x) : Real.sqrt (x^r) = (Real.sqrt x)^r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx,
      show r*(1/2 : ℝ) = r/2 by ring, Real.rpow_div_two_eq_sqrt r hx]
  have hlogconv := Real.sqrt_le_sqrt
    (frobeniusSq_weighted_exp_interpolation Θ U hΘm hUm hUΘ hκ ha0 ha hexp)
  rw [Real.sqrt_mul (Real.rpow_nonneg (hnonneg _) _), hsqrt _ _ (hnonneg _),
    hsqrt _ _ (hnonneg _)] at hlogconv
  have hend := weighted_secondMoment_half_exp_le Θ U hΘm hUm hUΘ hκ hexp hbudget
  have hprod : (Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)))^(1-α) *
      (Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => Real.exp (κ/2*Θ x)) U)))^α ≤
      L^(1-α)*(B*Real.exp K)^α :=
    mul_le_mul (Real.rpow_le_rpow (Real.sqrt_nonneg _) hinit (by linarith [hα.2]))
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) hend hα.1) (by positivity) (by positivity)
  have heq : L^(1-α)*(B*Real.exp K)^α =
      L*Real.exp (α*(K+Real.log B-Real.log L)) := by
    rw [Real.rpow_def_of_pos hL, Real.rpow_def_of_pos (mul_pos hB0 (Real.exp_pos K)),
      Real.log_mul hB0.ne' (Real.exp_ne_zero K), Real.log_exp, ← Real.exp_add]
    have he : Real.log L*(1-α)+(Real.log B+K)*α =
        Real.log L + α*(K+Real.log B-Real.log L) := by ring
    rw [he, Real.exp_add, Real.exp_log hL]
  have hscalar : K+Real.log B-Real.log L ≤
      (1+Real.log B)*(K+1+max 0 (-Real.log L)) := by
    have hd := le_max_right 0 (-Real.log L)
    have hd0 := le_max_left 0 (-Real.log L)
    have hm := mul_nonneg hlogB (show 0 ≤ K+max 0 (-Real.log L) by linarith)
    nlinarith
  have hexponent : α*(K+Real.log B-Real.log L) ≤
      weightedSecondMomentGrowthConstant κ*a*(K+1+max 0 (-Real.log L)) := by
    have hh := mul_le_mul_of_nonneg_left hscalar hα.1
    convert hh using 1
    dsimp [weightedSecondMomentGrowthConstant, α, B]
    ring
  exact hlogconv.trans (hprod.trans (heq.le.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hL.le)))


/-- The complex weighted second-moment consequence of frozen
`lem:weighted-second-moment`, using bilinear coordinate products. -/
theorem complex_weighted_second_moment_log_bound
    (Θ : Ω → ℝ) (U : Ω → EuclideanSpace ℝ ι)
    (hΘm : Measurable Θ) (hUm : Measurable U) (hUΘ : ∀ x, ‖U x‖^2 ≤ Θ x)
    {κ K L a c : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 0 < L)
    (ha0 : 0 ≤ a) (ha : a ≤ κ/2)
    (hexp : Integrable (fun x => Real.exp (κ*Θ x)) μ)
    (hbudget : (∫ x, Real.exp (κ*Θ x) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (w : Ω → ℂ) (hwm : Measurable w) (hw : ∀ x, ‖w x‖ ≤ Real.exp (c+a*Θ x)) :
    complexFrobeniusNorm (complexSecondMoment μ w U) ≤
      Real.exp c * (L*Real.exp (weightedSecondMomentGrowthConstant κ*a*(K+1+max 0 (-Real.log L)))) := by
  let r : Ω → ℝ := fun x => Real.exp c * Real.exp (a*Θ x)
  have hrm : Measurable r := by dsimp [r]; fun_prop
  have hUc (i : ι) : Measurable (fun x => U x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUm
  have hs := integrable_exp_weighted_coordinate_products Θ U hΘm hUm hUΘ hκ ha hexp
  have hrsec (i j : ι) : Integrable (fun x => r x*(U x i*U x j)) μ := by
    have hh := (hs i j).const_mul (Real.exp c)
    convert hh using 1
    ext x
    dsimp [r]
    ring
  have hle : ∀ᵐ x ∂μ, 0 ≤ ‖w x‖ ∧ ‖w x‖ ≤ r x :=
    Filter.Eventually.of_forall fun x => ⟨norm_nonneg _, by simpa only [Real.exp_add] using hw x⟩
  have habs := integrable_weighted_coordinate_product_of_le (fun x => ‖w x‖) r U
    hwm.norm hUc hle hrsec
  have hc := complexFrobeniusNorm_le_absolute_weighted w U hwm hUc habs
  have hm := sqrt_frobeniusSq_realWeightedSecondMoment_mono_of_le
    (fun x => ‖w x‖) r U hwm.norm hUc hrsec hle
  have heq : realWeightedSecondMoment μ r U = fun i j => Real.exp c *
      realWeightedSecondMoment μ (fun x => Real.exp (a*Θ x)) U i j :=
    realWeightedSecondMoment_const_mul (Real.exp c) (fun x => Real.exp (a*Θ x)) U
  rw [heq, sqrt_frobeniusSq_const_mul, abs_of_pos (Real.exp_pos c)] at hm
  exact hc.trans (hm.trans (mul_le_mul_of_nonneg_left
    (weighted_second_moment_log_bound Θ U hΘm hUm hUΘ hκ hK hL ha0 ha hexp hbudget hinit)
    (Real.exp_nonneg c)))

end SqrtDiffusion.Posterior
