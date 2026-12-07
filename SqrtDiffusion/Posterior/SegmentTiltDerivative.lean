import SqrtDiffusion.Posterior.SegmentTiltCovariance
import SqrtDiffusion.Posterior.EulerTiltWeightedDifferentiability
import SqrtDiffusion.Posterior.GaussianAnchoredLinearization

/-! # Genuine differentiation of real segment means -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] in
/-- Polynomial growth against a spatial exponential is genuinely Bochner integrable. -/
theorem integrable_segmentTilt_weighted (θ c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (V : Ω → E) (hV : Measurable V) (hgrowth : ∀ ω, ‖V ω‖ ≤ C * (1 + ‖U ω‖))
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ) :
    Integrable (fun ω => segmentTiltWeight θ Δ U ω • V ω) μ := by
  have hi := ((integrable_segmentTiltWeight θ c hc Δ U hU hexp).add
    (integrable_segmentTilt_norm_sq θ c hc Δ U hU hexp)).const_mul (2 * C)
  refine hi.mono' (by apply Measurable.aestronglyMeasurable; unfold segmentTiltWeight; fun_prop) ?_
  filter_upwards [] with ω
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ segmentTiltWeight θ Δ U ω from Real.exp_nonneg _)]
  have hn : 1 + ‖U ω‖ ≤ 2 * (1 + ‖U ω‖ ^ 2) := by nlinarith [sq_nonneg (‖U ω‖ - 1 / 4)]
  calc
    _ ≤ segmentTiltWeight θ Δ U ω * (C * (1 + ‖U ω‖)) :=
      mul_le_mul_of_nonneg_left (hgrowth ω) (Real.exp_nonneg _)
    _ ≤ segmentTiltWeight θ Δ U ω * (C * (2 * (1 + ‖U ω‖ ^ 2))) := by gcongr; exact Real.exp_nonneg _
    _ = _ := by dsimp only [Pi.add_apply]; ring

omit [CompleteSpace E] in
/-- Dominated differentiation follows from the actual exponential moment,
with no local bounded-support or differentiability assumption. -/
theorem hasDerivAt_segmentTilt_weighted_integral (θ c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (V : Ω → E) (hV : Measurable V) (hgrowth : ∀ ω, ‖V ω‖ ≤ C * (1 + ‖U ω‖))
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ) :
    Integrable (fun ω => (⟪Δ, U ω⟫ * segmentTiltWeight θ Δ U ω) • V ω) μ ∧
    HasDerivAt (fun x => ∫ ω, segmentTiltWeight x Δ U ω • V ω ∂μ)
      (∫ ω, (⟪Δ, U ω⟫ * segmentTiltWeight θ Δ U ω) • V ω ∂μ) θ := by
  let ell := |θ| + 1
  let H := fun ω => segmentTiltWeight ell Δ U ω + segmentTiltWeight (-ell) Δ U ω
  let B := fun ω => (2 * C * ‖Δ‖) * (H ω + H ω * ‖U ω‖ ^ 2)
  have hiH : Integrable H μ := (integrable_segmentTiltWeight ell c hc Δ U hU hexp).add
    (integrable_segmentTiltWeight (-ell) c hc Δ U hU hexp)
  have hiH2 : Integrable (fun ω => H ω * ‖U ω‖ ^ 2) μ := by
    dsimp [H]
    simp_rw [add_mul]
    exact (integrable_segmentTilt_norm_sq ell c hc Δ U hU hexp).add
      (integrable_segmentTilt_norm_sq (-ell) c hc Δ U hU hexp)
  have hiB : Integrable B μ := (hiH.add hiH2).const_mul _
  have hweight (ω : Ω) (x : ℝ) (hx : x ∈ Metric.ball θ 1) : segmentTiltWeight x Δ U ω ≤ H ω := by
    have hx1 : |x - θ| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
    have hxell : |x| ≤ ell := by
      calc
        _ = |(x - θ) + θ| := by congr 1; ring
        _ ≤ |x - θ| + |θ| := abs_add_le _ _
        _ ≤ _ := by dsimp [ell]; linarith
    have hxup : x ≤ ell := (le_abs_self x).trans hxell
    have hxlow : -ell ≤ x := by linarith [neg_le_abs x]
    dsimp [H]
    unfold segmentTiltWeight
    by_cases hinner : 0 ≤ ⟪Δ, U ω⟫
    · have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxup hinner)
      exact he.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hxlow (le_of_not_ge hinner))
      exact he.trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds θ (by norm_num : (0 : ℝ) < 1))
  · exact Filter.Eventually.of_forall fun x => by apply Measurable.aestronglyMeasurable; unfold segmentTiltWeight; fun_prop
  · exact integrable_segmentTilt_weighted θ c C hc hC Δ U hU V hV hgrowth hexp
  · apply Measurable.aestronglyMeasurable; unfold segmentTiltWeight; fun_prop
  · filter_upwards [] with ω
    intro x hx
    have hw := hweight ω x hx
    have hH : 0 ≤ H ω := by dsimp [H, segmentTiltWeight]; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ segmentTiltWeight x Δ U ω from Real.exp_nonneg _)]
    calc
      _ ≤ (‖Δ‖ * ‖U ω‖) * H ω * (C * (1 + ‖U ω‖)) := by
        gcongr
        · exact Real.exp_nonneg _
        · exact abs_real_inner_le_norm _ _
        · exact hgrowth ω
      _ = (C * ‖Δ‖ * H ω) * (‖U ω‖ * (1 + ‖U ω‖)) := by ring
      _ ≤ (C * ‖Δ‖ * H ω) * (2 * (1 + ‖U ω‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (‖U ω‖ - 1 / 2)]
      _ = B ω := by dsimp [B]; ring
  · exact hiB
  · filter_upwards [] with ω
    intro x _
    have hd := (((hasDerivAt_id x).mul_const ⟪Δ, U ω⟫).exp).smul_const (V ω)
    simpa only [id_eq, one_mul, segmentTiltWeight, mul_comm] using hd

/-- Actual unbounded second moments reconstruct their Bochner rank-one action. -/
theorem gaussianMatrixSecondMoment_apply_eq_integral_of_integrable_norm_sq
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) (g : EuclideanSpace ℝ ι) :
    gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g =
      ∫ ω, ⟪U ω, g⟫ • U ω ∂μ := by
  have hi : Integrable (fun ω => ⟪U ω, g⟫ • U ω) μ := by
    refine (hi2.const_mul ‖g‖).mono' (by fun_prop) ?_
    filter_upwards [] with ω
    rw [norm_smul, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (U ω) g) (norm_nonneg (U ω))
    nlinarith
  have hs (i j : ι) : Integrable (fun ω => U ω i * U ω j) μ := by
    have hw := integrable_coordinate_product_of_weighted_norm_sq (μ := μ) (fun _ => 1) U
      measurable_const hU (by simpa using hi2) i j
    simpa using hw
  ext i
  have hproj := (EuclideanSpace.proj i).integral_comp_comm hi
  simp only [EuclideanSpace.coe_proj, map_smul, smul_eq_mul] at hproj
  rw [gaussianMatrixLinearMap_apply, ← hproj]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    have heq (ω : Ω) : (g j * U ω j) * U ω i = g j * (U ω i * U ω j) := by ring
    simp_rw [heq]
    rw [integral_const_mul]
    rfl
  · intro j _
    have heq (ω : Ω) : (g j * U ω j) * U ω i = g j * (U ω i * U ω j) := by ring
    simp_rw [heq]
    exact (hs i j).const_mul _

variable [IsProbabilityMeasure μ]

/-- Exact covariance action subtracts the rank-one action of the actual Bochner mean. -/
theorem gaussianMatrixCovariance_apply_eq_sub_mean
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hi2 : Integrable (fun ω => ‖U ω‖ ^ 2) μ) (g : EuclideanSpace ℝ ι) :
    gaussianMatrixLinearMap (realCenteredSecondMoment μ U) g =
      gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g -
        ⟪g, ∫ ω, U ω ∂μ⟫ • ∫ ω, U ω ∂μ := by
  have hiU := ((memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).2 hi2).integrable (by norm_num)
  have hs (i j : ι) : Integrable (fun ω => U ω i * U ω j) μ := by
    have hw := integrable_coordinate_product_of_weighted_norm_sq (μ := μ) (fun _ => 1) U
      measurable_const hU (by simpa using hi2) i j
    simpa using hw
  have hf (i : ι) : Integrable (fun ω => U ω i) μ := by
    simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hiU
  have hm : realCoordinateMean μ U = ∫ ω, U ω ∂μ := by
    ext i
    simpa only [realCoordinateMean, EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hiU)
  rw [realCenteredSecondMoment_eq_sub_rank_one U hf hs, hm]
  ext i
  simp only [gaussianMatrixLinearMap_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual spatial mean is differentiable at every real parameter,
with derivative equal to the actual tilted covariance applied to the displacement. -/
theorem hasDerivAt_segmentTiltMean (θ c : ℝ) (hc : 0 < c)
    (Δ : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    HasDerivAt (fun x => segmentTiltMean μ x Δ U)
      (gaussianMatrixLinearMap (realCenteredSecondMoment (segmentTiltMeasure μ θ Δ U) U) Δ) θ := by
  let Z := fun x => segmentTiltPartition μ x Δ U
  let N := fun x => ∫ ω, segmentTiltWeight x Δ U ω • U ω ∂μ
  let Z' := ∫ ω, ⟪Δ, U ω⟫ * segmentTiltWeight θ Δ U ω ∂μ
  let N' := ∫ ω, (⟪Δ, U ω⟫ * segmentTiltWeight θ Δ U ω) • U ω ∂μ
  have hN : HasDerivAt N N' θ := (hasDerivAt_segmentTilt_weighted_integral θ c 1 hc (by norm_num) Δ U hU U hU
    (fun ω => by simp only [one_mul]; linarith [norm_nonneg (U ω)]) hexp).2
  have hZ : HasDerivAt Z Z' θ := by
    simpa only [Z, Z', segmentTiltPartition, smul_eq_mul, mul_one] using
      (hasDerivAt_segmentTilt_weighted_integral θ c 1 hc (by norm_num) Δ U hU
    (fun _ => (1 : ℝ)) measurable_const (fun ω => by simp) hexp).2
  have hZpos : 0 < Z θ := by
    have h := segmentTiltPartition_ge_one θ c hc Δ U hU hexp hcenter
    dsimp [Z]; linarith
  have hder : HasDerivAt (fun x => (Z x)⁻¹ • N x)
      ((Z θ)⁻¹ • N' + (-Z' / (Z θ) ^ 2) • N θ) θ := by
    have h := (hZ.inv hZpos.ne').smul hN
    convert h using 1
  have heq : (fun x => (Z x)⁻¹ • N x) = fun x => segmentTiltMean μ x Δ U := by
    funext x
    exact (segmentTiltMean_eq_quotient x c hc Δ U hU hexp hcenter).symm
  rw [heq] at hder
  have : IsProbabilityMeasure (segmentTiltMeasure μ θ Δ U) :=
    isProbabilityMeasure_segmentTiltMeasure θ c hc Δ U hU hexp hcenter
  have hi2 := integrable_segmentTiltMeasure_norm_sq θ c hc Δ U hU hexp hcenter
  have hiU := integrable_segmentTiltMeasure_signal θ c hc Δ U hU hexp hcenter
  have hdmeas : Measurable (segmentTiltDensity μ θ Δ U) := by unfold segmentTiltDensity segmentTiltWeight; fun_prop
  have hdnon : ∀ᵐ ω ∂μ, 0 ≤ segmentTiltDensity μ θ Δ U ω := Filter.Eventually.of_forall fun ω => (segmentTiltDensity_nonneg_le θ c hc Δ U hU hexp hcenter ω).1
  have hraw : gaussianMatrixLinearMap (secondMomentMatrix (μ := segmentTiltMeasure μ θ Δ U) U) Δ = (Z θ)⁻¹ • N' := by
    rw [gaussianMatrixSecondMoment_apply_eq_integral_of_integrable_norm_sq U hU hi2]
    rw [segmentTiltMeasure, integral_positiveWeightMeasure_eq_weighted _ _ hdmeas hdnon]
    simp only [segmentTiltDensity, mul_smul]
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with ω
    dsimp [Z, N']
    rw [real_inner_comm (U ω) Δ]
    module
  have hmean : ∫ ω, U ω ∂segmentTiltMeasure μ θ Δ U = (Z θ)⁻¹ • N θ :=
    segmentTiltMean_eq_quotient θ c hc Δ U hU hexp hcenter
  have hinner : ⟪Δ, ∫ ω, U ω ∂segmentTiltMeasure μ θ Δ U⟫ = (Z θ)⁻¹ * Z' := by
    rw [← integral_inner hiU Δ, segmentTiltMeasure,
      integral_positiveWeightMeasure_eq_weighted _ _ hdmeas hdnon]
    simp only [segmentTiltDensity, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with ω
    dsimp [Z, Z']
    ring
  rw [gaussianMatrixCovariance_apply_eq_sub_mean U hU hi2 Δ, hraw, hinner, hmean]
  convert hder using 1
  rw [div_eq_mul_inv, ← inv_pow]
  module

/-- The actual segment mean is uniformly Lipschitz between every pair of
segment parameters, including a zero displacement. -/
theorem norm_segmentTiltMean_sub_le (θ₁ θ₂ c K R L : ℝ) (hc : 0 < c)
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hR : 0 ≤ R) (hL : 1 ≤ L) (Δ : EuclideanSpace ℝ ι)
    (hΔ : ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * ‖U ω‖ ^ 2)) μ)
    (hK : ∫ ω, Real.exp (c * ‖U ω‖ ^ 2) ∂μ ≤ Real.exp K)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L) :
    ‖segmentTiltMean μ θ₂ Δ U - segmentTiltMean μ θ₁ Δ U‖ ≤
      3 * L * |θ₂ - θ₁| * ‖Δ‖ := by
  let f' := fun θ => gaussianMatrixLinearMap
    (realCenteredSecondMoment (segmentTiltMeasure μ θ Δ U) U) Δ
  have hf (θ : ℝ) (_ : θ ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun x => segmentTiltMean μ x Δ U) (f' θ) (Set.Icc (0 : ℝ) 1) θ :=
    (hasDerivAt_segmentTiltMean θ c hc Δ U hU hexp hcenter).hasDerivWithinAt
  have hb (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ‖f' θ‖ ≤ 3 * L * ‖Δ‖ := by
    exact (norm_gaussianMatrixLinearMap_le_frobenius _ Δ).trans
      (mul_le_mul_of_nonneg_right
        (sqrt_covariance_segmentTiltMeasure_le_three θ c K R L hc hθ hR hL Δ hΔ htail U hU hexp hK hcenter hcov)
        (norm_nonneg _))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (convex_Icc (0 : ℝ) 1) hθ₁ hθ₂
  simpa only [Real.norm_eq_abs, mul_assoc, mul_comm ‖Δ‖ |θ₂ - θ₁|] using h

end SqrtDiffusion.Posterior
