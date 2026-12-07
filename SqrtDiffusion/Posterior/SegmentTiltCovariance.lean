import SqrtDiffusion.Posterior.SegmentTilt

/-! # Frobenius covariance control for actual real segment tilts -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Centering subtracts a positive rank-one matrix, and cannot increase the
actual covariance Frobenius norm. The proof uses a nonnegative quadratic form. -/
theorem sqrt_realCenteredSecondMoment_le_secondMoment
    (U : Ω → EuclideanSpace ℝ ι)
    (hfirst : ∀ i, Integrable (fun ω => U ω i) μ)
    (hsecond : ∀ i j, Integrable (fun ω => U ω i * U ω j) μ) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment μ U)) ≤
      Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) := by
  let m := realCoordinateMean μ U
  let V := fun ω => U ω - m
  let A := realCenteredSecondMoment μ U
  let B := fun i j => m i * m j
  have hiV (i j : ι) : Integrable (fun ω => (1 : ℝ) * (V ω i * V ω j)) μ := by
    have heq (ω : Ω) : (1 : ℝ) * (V ω i * V ω j) =
        (U ω i * U ω j - m i * U ω j) - m j * U ω i + m i * m j := by
      dsimp [V]; ring
    simp_rw [heq]
    exact ((hsecond i j).sub ((hfirst j).const_mul _) |>.sub
      ((hfirst i).const_mul _)).add (integrable_const _)
  have hquad : 0 ≤ ∑ i, ∑ j, (m i * m j) * A i j := by
    have heq := integral_weighted_projection_sq (μ := μ) (fun _ => 1) V m hiV
    have heqM : realWeightedSecondMoment μ (fun _ => 1) V = A := by
      ext i j
      simp only [realWeightedSecondMoment, one_mul, A, realCenteredSecondMoment, V, m, secondMomentMatrix]
    rw [heqM] at heq
    rw [← heq]
    exact integral_nonneg fun ω => by positivity
  have hinner : 0 ≤ ⟪realMatrixEuclideanCoordinates A, realMatrixEuclideanCoordinates B⟫ := by
    have heq : ⟪realMatrixEuclideanCoordinates A, realMatrixEuclideanCoordinates B⟫ =
        ∑ i, ∑ j, (m i * m j) * A i j := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        realMatrixEuclideanCoordinates, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [B]
    rwa [heq]
  have heq : realMatrixEuclideanCoordinates (secondMomentMatrix (μ := μ) U) =
      realMatrixEuclideanCoordinates A + realMatrixEuclideanCoordinates B := by
    have hc := realCenteredSecondMoment_eq_sub_rank_one U hfirst hsecond
    ext p
    change secondMomentMatrix U p.1 p.2 = A p.1 p.2 + B p.1 p.2
    dsimp [A, B, m]
    rw [hc]
    ring
  rw [← norm_realMatrixEuclideanCoordinates, ← norm_realMatrixEuclideanCoordinates, heq]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real]
  nlinarith [sq_nonneg ‖realMatrixEuclideanCoordinates B‖]

theorem sqrt_realCenteredSecondMoment_le_secondMoment_of_integrable_norm_sq
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment μ U)) ≤
      Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) := by
  have hs (i j : ι) : Integrable (fun ω => U ω i * U ω j) μ := by
    have hw := integrable_coordinate_product_of_weighted_norm_sq (μ := μ) (fun _ => 1) U
      measurable_const hU (by simpa using hi2) i j
    simpa using hw
  have hf (i : ι) : Integrable (fun ω => U ω i) μ :=
    integrable_coordinate_of_second U (fun i => by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using (EuclideanSpace.proj i).measurable.comp hU) hs i
  exact sqrt_realCenteredSecondMoment_le_secondMoment U hf hs

omit [IsProbabilityMeasure μ] in
/-- The actual linear-tilt tail retains half the available radial exponential coefficient. -/
theorem integral_segmentTilt_norm_sq_tail_le (θ c K R : ℝ) (hc : 0 < c)
    (hθ : |θ| ≤ 1) (hR : 0 ≤ R) (Δ : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K) :
    (∫ ω, if R < ‖U ω‖ then segmentTiltWeight θ Δ U ω * ‖U ω‖ ^ 2 else 0 ∂μ) ≤
      (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) := by
  have hθsq : θ ^ 2 ≤ 1 := by nlinarith [sq_abs θ, mul_self_le_mul_self (abs_nonneg θ) hθ]
  have hi := integrable_segmentTilt_norm_sq θ c hc Δ U hU hexp
  have hit : Integrable (fun ω => if R < ‖U ω‖ then segmentTiltWeight θ Δ U ω * ‖U ω‖ ^ 2 else 0) μ :=
    hi.indicator (measurableSet_lt measurable_const hU.norm)
  let C := (4 / c) * Real.exp (‖Δ‖ ^ 2 / c - c * R ^ 2 / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (ω : Ω) : (if R < ‖U ω‖ then segmentTiltWeight θ Δ U ω * ‖U ω‖ ^ 2 else 0) ≤
      C * Real.exp (c * ‖U ω‖ ^ 2) := by
    by_cases hω : R < ‖U ω‖
    · rw [ite_eq_left hω]
      have hs : R ^ 2 ≤ ‖U ω‖ ^ 2 := by nlinarith [norm_nonneg (U ω)]
      have hp := pow_le_momentFactor_exp (sq_nonneg ‖U ω‖) (show 0 < c / 4 by positivity) 1
      have hf : momentFactor 1 (c / 4) = 4 / c := by unfold momentFactor; rw [Real.rpow_one]; field_simp
      rw [pow_one, Nat.cast_one, hf] at hp
      have he : θ * ⟪Δ, U ω⟫ + c / 4 * ‖U ω‖ ^ 2 ≤
          ‖Δ‖ ^ 2 / c - c * R ^ 2 / 2 + c * ‖U ω‖ ^ 2 := by
        have hy := segmentTilt_exponent_le θ c hc Δ (U ω)
        have hd : θ ^ 2 * ‖Δ‖ ^ 2 / c ≤ ‖Δ‖ ^ 2 / c :=
          (by simpa only [one_mul] using div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθsq (sq_nonneg ‖Δ‖)) hc.le)
        nlinarith [mul_le_mul_of_nonneg_left hs hc.le]
      calc
        _ ≤ segmentTiltWeight θ Δ U ω * ((4 / c) * Real.exp (c / 4 * ‖U ω‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)
        _ = (4 / c) * Real.exp (θ * ⟪Δ, U ω⟫ + c / 4 * ‖U ω‖ ^ 2) := by
          unfold segmentTiltWeight; rw [Real.exp_add]; ring
        _ ≤ (4 / c) * Real.exp (‖Δ‖ ^ 2 / c - c * R ^ 2 / 2 + c * ‖U ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
        _ = _ := by dsimp [C]; rw [Real.exp_add]; ring
    · rw [ite_eq_right hω]; positivity
  calc
    _ ≤ ∫ ω, C * Real.exp (c * ‖U ω‖ ^ 2) ∂μ := integral_mono hit (hexp.const_mul C) hb
    _ = C * ∫ ω, Real.exp (c * ‖U ω‖ ^ 2) ∂μ := integral_const_mul _ _
    _ ≤ C * Real.exp K := mul_le_mul_of_nonneg_left hK hC
    _ = _ := by dsimp [C]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The positive matrix split retains Frobenius scale on the bounded part. -/
theorem sqrt_secondMoment_segmentTiltMeasure_le (θ c K R : ℝ) (hc : 0 < c)
    (hθ : |θ| ≤ 1) (hR : 0 ≤ R) (Δ : EuclideanSpace ℝ ι)
    (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    Real.sqrt (frobeniusSq (secondMomentMatrix (μ := segmentTiltMeasure μ θ Δ U) U)) ≤
      2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) := by
  let d := segmentTiltDensity μ θ Δ U
  have hm : Measurable d := by dsimp [d]; unfold segmentTiltDensity segmentTiltWeight; fun_prop
  have hd := segmentTiltDensity_nonneg_le θ c hc Δ U hU hexp hcenter
  have hi0 : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    simpa only [segmentTiltWeight, zero_mul, Real.exp_zero, one_mul] using
      integrable_segmentTilt_norm_sq 0 c hc Δ U hU hexp
  have hid : Integrable (fun ω => d ω * ‖U ω‖ ^ 2) μ := by
    simpa only [d, segmentTiltDensity, mul_assoc] using
      (integrable_segmentTilt_norm_sq θ c hc Δ U hU hexp).const_mul ((segmentTiltPartition μ θ Δ U)⁻¹)
  have hcap (ω : Ω) (hω : ‖U ω‖ ≤ R) : d ω ≤ 2 := by
    apply (hd ω).2.trans
    unfold segmentTiltWeight
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |θ| * |⟪Δ, U ω⟫| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 1 * (‖Δ‖ * R) := mul_le_mul hθ
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _)))
        (abs_nonneg _) (by positivity)
      _ ≤ _ := by simpa using hΔ
  have hs := sqrt_frobeniusSq_realWeightedSecondMoment_le_split d U hm hU
    (fun ω => (hd ω).1) 2 R (by norm_num) hcap hi0 hid
  have hiw := integrable_segmentTilt_norm_sq θ c hc Δ U hU hexp
  have hitd : Integrable (fun ω => if R < ‖U ω‖ then d ω * ‖U ω‖ ^ 2 else 0) μ :=
    hid.indicator (measurableSet_lt measurable_const hU.norm)
  have hitw : Integrable (fun ω => if R < ‖U ω‖ then segmentTiltWeight θ Δ U ω * ‖U ω‖ ^ 2 else 0) μ :=
    hiw.indicator (measurableSet_lt measurable_const hU.norm)
  have ht : (∫ ω, if R < ‖U ω‖ then d ω * ‖U ω‖ ^ 2 else 0 ∂μ) ≤
      (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) := by
    apply (integral_mono hitd hitw _).trans
      (integral_segmentTilt_norm_sq_tail_le θ c K R hc hθ hR Δ U hU hexp hK)
    intro ω
    dsimp only
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hd ω).2 (sq_nonneg _)
    · rfl
  rw [realWeightedSecondMoment_eq_secondMomentMatrix d U hm
    (Filter.Eventually.of_forall fun ω => (hd ω).1)] at hs
  exact hs.trans (add_le_add le_rfl ht)

/-- The covariance of the actual tilted law is controlled without a trace replacement. -/
theorem sqrt_covariance_segmentTiltMeasure_le (θ c K R : ℝ) (hc : 0 < c)
    (hθ : |θ| ≤ 1) (hR : 0 ≤ R) (Δ : EuclideanSpace ℝ ι)
    (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment (segmentTiltMeasure μ θ Δ U) U)) ≤
      2 * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) := by
  have : IsProbabilityMeasure (segmentTiltMeasure μ θ Δ U) :=
    isProbabilityMeasure_segmentTiltMeasure θ c hc Δ U hU hexp hcenter
  have hi2 := integrable_segmentTiltMeasure_norm_sq θ c hc Δ U hU hexp hcenter
  have h := sqrt_realCenteredSecondMoment_le_secondMoment_of_integrable_norm_sq
    (μ := segmentTiltMeasure μ θ Δ U) U hU hi2
  exact h.trans (sqrt_secondMoment_segmentTiltMeasure_le θ c K R hc hθ hR Δ hΔ U hU hexp hK hcenter)

/-- The explicit tail ledger gives uniform covariance bound `3L` along the segment. -/
theorem sqrt_covariance_segmentTiltMeasure_le_three (θ c K R L : ℝ) (hc : 0 < c)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hR : 0 ≤ R) (hL : 1 ≤ L)
    (Δ : EuclideanSpace ℝ ι) (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment (segmentTiltMeasure μ θ Δ U) U)) ≤ 3 * L := by
  have hθabs : |θ| ≤ 1 := by rw [abs_of_nonneg hθ.1]; exact hθ.2
  have h := sqrt_covariance_segmentTiltMeasure_le θ c K R hc hθabs hR Δ hΔ U hU hexp hK hcenter
  linarith

end SqrtDiffusion.Posterior
