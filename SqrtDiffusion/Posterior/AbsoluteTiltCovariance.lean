import SqrtDiffusion.Posterior.AbsoluteTiltControl

/-! # The genuine absolute-domination covariance split
Adapted from TiltedHullControl.Core's existing tail/covariance proofs with the
unused square-density hypotheses removed. There is no conversion to the stronger
HullDomination certificate. All moment comparisons retain genuine integrability. -/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} {t : Finset κ} {ψ : κ → Ω → ℝ} {α : κ → ℝ}
  {C₁ : ℝ} {H₀ : Ω → ℂ} {Θ : Ω → ℝ} {g : Ω → ℂ} {b θ D : ℝ}
  (hdom : AbsoluteHullDomination μ t ψ α C₁ H₀)
  (hmom : TiltedMoments μ t ψ Θ g b θ D)
include hdom hmom

omit hmom in
theorem absolute_norm_mass_le : Integrable (fun x => ‖H₀ x‖) μ ∧ (∫ x, ‖H₀ x‖ ∂μ) ≤ C₁ := by
  have h := hdom.integral_mul_norm_le (F := fun _ => (1 : ℝ)) measurable_const
    (fun _ => zero_le_one) (B := 1) zero_le_one
    (fun k hk => by have := hdom.isProbabilityMeasure_testedLaw hk; exact integrable_const _)
    (fun k hk => by have := hdom.isProbabilityMeasure_testedLaw hk; simp)
  simpa using h



theorem absolute_tail_weighted_moment_le (R : ℝ) (hbθ : b ≤ θ / 2) :
    Integrable (fun x => weightedExpTail Θ 1 b R x * ‖H₀ x‖) μ ∧
      (∫ x, weightedExpTail Θ 1 b R x * ‖H₀ x‖ ∂μ) ≤
        C₁ * (4 / θ * Real.exp (D - θ / 4 * R)) := by
  have hθ := hmom.θ_pos
  refine hdom.integral_mul_norm_le (F := weightedExpTail Θ 1 b R)
    (measurable_weightedExpTail hmom.Θ_measurable 1 b R)
    (weightedExpTail_nonneg hmom.Θ_nonneg 1 b R) (by positivity) (fun k hk => ?_) (fun k hk => ?_)
  · have := hdom.isProbabilityMeasure_testedLaw hk
    exact (integral_weightedExpTail_le_of_exponential_moment hmom.Θ_measurable hmom.Θ_nonneg R
      hθ hbθ (hmom.exp_integrable k hk) (hmom.exp_moment k hk)).1
  · have := hdom.isProbabilityMeasure_testedLaw hk
    exact (integral_weightedExpTail_le_of_exponential_moment hmom.Θ_measurable hmom.Θ_nonneg R
      hθ hbθ (hmom.exp_integrable k hk) (hmom.exp_moment k hk)).2


theorem absolute_norm_tilted_normalizedDensity_le_two (hb : 8 * b * D ≤ θ)
    (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2) (h1 : ∫ x, H₀ x ∂μ = 1) (x : Ω) :
    ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ≤
      2 * (‖H₀ x‖ + ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖) := by
  obtain ⟨-, -, hZ⟩ := absolute_tilted_partition_control hdom hmom hb hsmall h1
  unfold normalizedDensity
  rw [norm_div, norm_mul]
  have hZpos : 0 < ‖partition μ (fun x => H₀ x * Complex.exp (g x))‖ := by linarith
  rw [div_le_iff₀ hZpos]
  have hexp : ‖Complex.exp (g x)‖ ≤ 1 + ‖Complex.exp (g x) - 1‖ := by
    have := norm_add_le (Complex.exp (g x) - 1) 1
    simpa [add_comm] using this
  have := mul_le_mul_of_nonneg_left hexp (norm_nonneg (H₀ x))
  nlinarith [norm_nonneg (H₀ x), norm_nonneg (Complex.exp (g x) - 1),
    mul_nonneg (norm_nonneg (H₀ x)) (norm_nonneg (Complex.exp (g x) - 1))]


theorem absolute_tilted_covariance (hb : 8 * b * D ≤ θ) (hsmall : 16 * C₁ * (b * D / θ) ≤ 1 / 2)
    (h1 : ∫ x, H₀ x ∂μ = 1) (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U)
    (hUΘ : ∀ x, ‖U x‖ ^ 2 ≤ Θ x) {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hsec : ∀ k ∈ t, ∀ i j, Integrable (fun x => U x i * U x j) (positiveWeightMeasure μ (ψ k)))
    (hmoment : ∀ k ∈ t, Real.sqrt (frobeniusSq
      (secondMomentMatrix (μ := positiveWeightMeasure μ (ψ k)) U)) ≤ L₂) (Θ₀ : ℝ) :
    Integrable (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) μ ∧
    (∫ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ∂μ) ≤ 2 * C₁ + 1 ∧
    (∀ i j, Integrable (fun x =>
      ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ * (U x i * U x j)) μ) ∧
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) U)) ≤
      2 * C₁ * Real.exp (b * Θ₀) * L₂ + 2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀)) ∧
    complexFrobeniusNorm (complexCenteredSecondMoment μ
      (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U) ≤
      (2 * C₁ + 2) * (2 * C₁ * Real.exp (b * Θ₀) * L₂ +
        2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀))) := by
  have hC₁ : 1 ≤ C₁ := hdom.one_le_C₁
  have hθ := hmom.θ_pos
  have hbθ : b ≤ θ / 2 := by nlinarith [hmom.one_le_D, hmom.b_nonneg]
  obtain ⟨hZint, hZsub, hZ⟩ := absolute_tilted_partition_control hdom hmom hb hsmall h1
  have hZ0 : partition μ (fun y => H₀ y * Complex.exp (g y)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hZ; norm_num at hZ
  have hHm := absolute_measurable_tilted_normalizedDensity hdom hmom
  have hUcoord : ∀ i, Measurable (fun x => U x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUm
  -- second moments in the `ψ`-weighted form of T3's domination control
  have hψsec : ∀ k ∈ t, ∀ i j, Integrable (fun x => ψ k x * (U x i * U x j)) μ := fun k hk i j => by
    have := (integrable_positiveWeightMeasure_iff (μ := μ) (ψ k) _ (hdom.psi_measurable k hk)
      (hdom.psi_nonneg k hk)).mp (hsec k hk i j)
    simpa only [smul_eq_mul] using this
  have hψmom : ∀ k ∈ t, Real.sqrt (frobeniusSq (realWeightedSecondMoment μ (ψ k) U)) ≤ L₂ :=
    fun k hk => by
      rw [realWeightedSecondMoment_eq_secondMomentMatrix (ψ k) U (hdom.psi_measurable k hk)
        (Filter.Eventually.of_forall (hdom.psi_nonneg k hk))]
      exact hmoment k hk
  obtain ⟨hH0abs, hH0sec, -, hH0mom⟩ := absoluteWeight_domination_control t α ψ H₀ U
    hdom.measurable hUcoord hdom.alpha_nonneg hdom.psi_integral hψsec (C := C₁) (A := 1) (L := L₂)
    (by linarith) zero_le_one hL₂ hdom.alpha_sum hψmom hdom.dom_abs
  -- the two weights of the split
  let w₁ : Ω → ℝ := fun x => (2 * Real.exp (b * Θ₀)) * ‖H₀ x‖
  let T : Ω → ℝ := fun x => if Θ₀ ≤ Θ x then Real.exp (b * Θ x) else 0
  let w₂ : Ω → ℝ := fun x => 2 * ‖H₀ x‖ * T x
  have hTm : Measurable T :=
    Measurable.ite (measurableSet_le measurable_const hmom.Θ_measurable)
      (measurable_const.mul hmom.Θ_measurable).exp measurable_const
  have hT0 : ∀ x, 0 ≤ T x := fun x => by
    by_cases h : Θ₀ ≤ Θ x
    · simp only [T, h, ↓reduceIte]; exact Real.exp_nonneg _
    · simp only [T, h, ↓reduceIte]; exact le_rfl
  have hw₂m : Measurable w₂ := (measurable_const.mul hdom.measurable.norm).mul hTm
  have hw₂0 : ∀ x, 0 ≤ w₂ x := fun x => mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (hT0 x)
  have hTU : ∀ x, T x * ‖U x‖ ^ 2 ≤ weightedExpTail Θ 1 b Θ₀ x := fun x => by
    by_cases h : Θ₀ ≤ Θ x
    · simp only [T, weightedExpTail, h, ↓reduceIte, Real.rpow_one]
      calc Real.exp (b * Θ x) * ‖U x‖ ^ 2 ≤ Real.exp (b * Θ x) * Θ x :=
            mul_le_mul_of_nonneg_left (hUΘ x) (Real.exp_nonneg _)
        _ = Θ x * Real.exp (b * Θ x) := mul_comm _ _
    · simp only [T, weightedExpTail, h, ↓reduceIte, zero_mul]; exact le_rfl
  have hw₂U : ∀ x, |w₂ x| * ‖U x‖ ^ 2 ≤ 2 * (weightedExpTail Θ 1 b Θ₀ x * ‖H₀ x‖) := fun x => by
    rw [abs_of_nonneg (hw₂0 x)]
    have := mul_le_mul_of_nonneg_left (hTU x) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (H₀ x)))
    nlinarith [this]
  obtain ⟨hTint, hTI⟩ := absolute_tail_weighted_moment_le hdom hmom Θ₀ hbθ
  have hw₂i : Integrable (fun x => |w₂ x| * ‖U x‖ ^ 2) μ := by
    refine (hTint.const_mul 2).mono' ((continuous_abs.measurable.comp hw₂m).mul (hUm.norm.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact hw₂U x
  have hw₂sec : ∀ i j, Integrable (fun x => w₂ x * (U x i * U x j)) μ := fun i j =>
    integrable_coordinate_product_of_weighted_norm_sq w₂ U hw₂m hUm hw₂i i j
  have hw₁sec : ∀ i j, Integrable (fun x => w₁ x * (U x i * U x j)) μ := fun i j => by
    have := (hH0sec i j).const_mul (2 * Real.exp (b * Θ₀))
    simpa only [w₁, mul_assoc] using this
  have hsum : ∀ i j, Integrable (fun x => (w₁ x + w₂ x) * (U x i * U x j)) μ := fun i j => by
    simp_rw [add_mul]
    exact (hw₁sec i j).add (hw₂sec i j)
  have hle : ∀ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ≤ w₁ x + w₂ x := by
    intro x
    have h := absolute_norm_tilted_normalizedDensity_le hdom hmom hb hsmall h1 x
    by_cases hx : Θ₀ ≤ Θ x
    · have : w₂ x = 2 * (‖H₀ x‖ * Real.exp (b * Θ x)) := by
        simp only [w₂, T, hx, ↓reduceIte]; ring
      have hw₁0 : 0 ≤ w₁ x := mul_nonneg (by positivity) (norm_nonneg _)
      linarith
    · have hx' : Θ x ≤ Θ₀ := (not_le.mp hx).le
      have : w₂ x = 0 := by simp only [w₂, T, hx, ↓reduceIte, mul_zero]
      have hexp : Real.exp (b * Θ x) ≤ Real.exp (b * Θ₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx' hmom.b_nonneg)
      have := mul_le_mul_of_nonneg_left hexp (norm_nonneg (H₀ x))
      simp only [w₁]
      nlinarith [this]
  have habs : ∀ i j, Integrable (fun x =>
      ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ * (U x i * U x j)) μ :=
    fun i j => integrable_weighted_coordinate_product_of_le
      (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖)
      (fun x => w₁ x + w₂ x) U hHm.norm hUcoord
      (Filter.Eventually.of_forall fun x => ⟨norm_nonneg _, hle x⟩) hsum i j
  -- the Frobenius norm of the weighted second moment
  have hmono := sqrt_frobeniusSq_realWeightedSecondMoment_mono_of_le
    (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖)
    (fun x => w₁ x + w₂ x) U hHm.norm hUcoord hsum
    (Filter.Eventually.of_forall fun x => ⟨norm_nonneg _, hle x⟩)
  have hadd : realWeightedSecondMoment μ (fun x => w₁ x + w₂ x) U =
      fun i j => realWeightedSecondMoment μ w₁ U i j + realWeightedSecondMoment μ w₂ U i j := by
    ext i j
    simp only [realWeightedSecondMoment, add_mul]
    exact integral_add (hw₁sec i j) (hw₂sec i j)
  have hP1 : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ w₁ U)) ≤
      2 * C₁ * Real.exp (b * Θ₀) * L₂ := by
    have e : realWeightedSecondMoment μ w₁ U =
        fun i j => (2 * Real.exp (b * Θ₀)) * realWeightedSecondMoment μ (fun x => ‖H₀ x‖) U i j :=
      realWeightedSecondMoment_const_mul (2 * Real.exp (b * Θ₀)) (fun x => ‖H₀ x‖) U
    rw [e, sqrt_frobeniusSq_const_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hH0mom (by positivity : 0 ≤ 2 * Real.exp (b * Θ₀))
    nlinarith [this]
  have hP2 : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ w₂ U)) ≤
      2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀)) := by
    refine (sqrt_frobeniusSq_realWeightedSecondMoment_le_integral w₂ U hw₂m hUm hw₂i).trans ?_
    calc
      (∫ x, |w₂ x| * ‖U x‖ ^ 2 ∂μ) ≤ ∫ x, 2 * (weightedExpTail Θ 1 b Θ₀ x * ‖H₀ x‖) ∂μ :=
        integral_mono hw₂i (hTint.const_mul 2) hw₂U
      _ = 2 * ∫ x, weightedExpTail Θ 1 b Θ₀ x * ‖H₀ x‖ ∂μ := integral_const_mul _ _
      _ ≤ 2 * (C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀))) :=
        mul_le_mul_of_nonneg_left hTI (by norm_num)
      _ = _ := by ring
  have hPtot : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) U)) ≤
      2 * C₁ * Real.exp (b * Θ₀) * L₂ + 2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀)) := by
    refine hmono.trans ?_
    rw [hadd]
    exact (sqrt_frobeniusSq_add_le _ _).trans (add_le_add hP1 hP2)
  -- mass of `|H_u|`
  obtain ⟨hFint, hFI⟩ := absolute_tilt_first_moment_le hdom hmom hb
  have hmajint : Integrable (fun x => 2 * (‖H₀ x‖ + ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖)) μ :=
    (hH0abs.add hFint).const_mul 2
  have hHabs : Integrable (fun x =>
      ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) μ := by
    refine hmajint.mono' hHm.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact absolute_norm_tilted_normalizedDensity_le_two hdom hmom hb hsmall h1 x
  have hmass : (∫ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ∂μ) ≤
      2 * C₁ + 1 := by
    have h0 := (absolute_norm_mass_le hdom).2
    calc
      _ ≤ ∫ x, 2 * (‖H₀ x‖ + ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖) ∂μ :=
        integral_mono hHabs hmajint (absolute_norm_tilted_normalizedDensity_le_two hdom hmom hb hsmall h1)
      _ = 2 * ((∫ x, ‖H₀ x‖ ∂μ) + ∫ x, ‖Complex.exp (g x) - 1‖ * ‖H₀ x‖ ∂μ) := by
        rw [integral_const_mul, integral_add hH0abs hFint]
      _ ≤ 2 * (C₁ + 1 / 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add h0 (hFI.trans ?_)) (by norm_num)
        nlinarith
      _ = 2 * C₁ + 1 := by ring
  refine ⟨hHabs, hmass, habs, hPtot, ?_⟩
  -- complex covariance
  have hHint : Integrable (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) μ :=
    integrable_normalizedDensity hZint
  have hnorm1 := integral_normalizedDensity hZ0
  have hfirst := integrable_complex_weighted_first_of_second
    (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U hHm hUcoord hHabs habs
  have hcov := complexFrobeniusNorm_centered_le
    (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U hHm hUcoord habs hHint hfirst hnorm1
  have hmean := complexWeightedMean_sq_le_mass_mul_frobenius
    (normalizedDensity μ (fun y => H₀ y * Complex.exp (g y))) U hHm hUcoord hHabs habs
  set Pn := Real.sqrt (frobeniusSq (realWeightedSecondMoment μ
      (fun x => ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖) U)) with hPn
  set m := ∫ x, ‖normalizedDensity μ (fun y => H₀ y * Complex.exp (g y)) x‖ ∂μ with hm
  have hPn0 : 0 ≤ Pn := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hP0 : 0 ≤ 2 * C₁ * Real.exp (b * Θ₀) * L₂ + 2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀)) := by
    have : 0 ≤ C₁ := by linarith
    positivity
  calc
    _ ≤ Pn + m * Pn := hcov.trans (add_le_add le_rfl hmean)
    _ = (1 + m) * Pn := by ring
    _ ≤ (2 * C₁ + 2) * (2 * C₁ * Real.exp (b * Θ₀) * L₂ +
        2 * C₁ * (4 / θ * Real.exp (D - θ / 4 * Θ₀))) :=
      mul_le_mul (by linarith) hPtot hPn0 (by linarith)

end SqrtDiffusion.Posterior
