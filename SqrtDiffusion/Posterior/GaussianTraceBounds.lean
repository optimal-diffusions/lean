import SqrtDiffusion.Posterior.GaussianTiltMean
import SqrtDiffusion.Posterior.GaussianTiltBounds
import SqrtDiffusion.Posterior.GaussianBochnerReplica

/-! # Direct dimension-free Gaussian trace bounds

The exact polynomial replica kernel replaces a general divergence inequality.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

theorem exp_le_three_of_le_one (θ : ℝ) (hθ : θ ≤ 1) : Real.exp θ ≤ 3 := by
  have h := Real.exp_le_two_add_div_two_sub (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 2)
  norm_num at h
  exact (Real.exp_monotone hθ).trans h

/-- The trace replica kernel after extracting its first-chaos term. -/
theorem abs_gaussianTraceKernel_sub_linear_le (t c : ℝ) (ht : t ≠ 0)
    (hsmall : |t ^ 2 * c| ≤ 1) :
    |Real.exp (t ^ 2 * c) * (c / t ^ 2 + c ^ 2) - c / t ^ 2| ≤ 5 * c ^ 2 := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hfirst : |c / t ^ 2 * (Real.exp (t ^ 2 * c) - 1)| ≤ 2 * c ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos ht2]
    calc
      _ ≤ (|c| / t ^ 2) * (2 * |t ^ 2 * c|) :=
        mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le hsmall) (by positivity)
      _ = 2 * c ^ 2 := by
        rw [abs_mul, abs_of_pos ht2]
        field_simp
        nlinarith [sq_abs c]
  have hsecond : |c ^ 2 * Real.exp (t ^ 2 * c)| ≤ 3 * c ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), Real.abs_exp]
    have h := mul_le_mul_of_nonneg_left
      (exp_le_three_of_le_one _ ((le_abs_self _).trans hsmall)) (sq_nonneg c)
    nlinarith
  have heq : Real.exp (t ^ 2 * c) * (c / t ^ 2 + c ^ 2) - c / t ^ 2 =
      c / t ^ 2 * (Real.exp (t ^ 2 * c) - 1) + c ^ 2 * Real.exp (t ^ 2 * c) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem norm_integral_centered_anchor_signal_le (a : ℝ) (ha : 0 ≤ a)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hUmeas : Measurable U)
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hsmall : a * R ^ 2 ≤ 1 / 2)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    ‖∫ ω, Real.exp (a * ⟪β, U ω⟫) • U ω ∂μ‖ ≤ 2 * a * R * L := by
  let w := fun ω => Real.exp (a * ⟪β, U ω⟫)
  have hβR : ‖β‖ ≤ R := by nlinarith [norm_nonneg β]
  have hiU := integrable_bounded_signal U hUmeas R hUbound
  have hw := ae_anchorWeight_le_two a ha β U R L hR hLR hβ hUbound hsmall
  have hiwU : Integrable (fun ω => w ω • U ω) μ := by
    refine (integrable_const (μ := μ) (2 * R)).mono' (by dsimp [w]; fun_prop) ?_
    filter_upwards [hw, hUbound] with ω hw hu
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hw hu (norm_nonneg _) (by norm_num)
  have hb : ∀ᵐ ω ∂μ, |⟪β, U ω⟫| ≤ R ^ 2 := by
    filter_upwards [hUbound] with ω hu
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [mul_le_mul hβR hu (norm_nonneg _) hR])
  have hθ : ∀ᵐ ω ∂μ, |a * ⟪β, U ω⟫| ≤ 1 := by
    filter_upwards [hb] with ω hω
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left hω ha).trans (by linarith)
  have hip : Integrable (fun ω => ⟪β, U ω⟫) μ := (innerSL ℝ β).integrable_comp hiU
  have hipsq : Integrable (fun ω => ⟪β, U ω⟫ ^ 2) μ := by
    refine integrable_of_ae_abs_bound _ (by fun_prop) (R ^ 4) ?_
    filter_upwards [hb] with ω hω
    rw [abs_of_nonneg (sq_nonneg _)]
    have hs := mul_self_le_mul_self (abs_nonneg ⟪β, U ω⟫) hω
    nlinarith [sq_abs ⟪β, U ω⟫]
  have hpbound := integral_abs_le_of_sq_integral_le _ hip hipsq L hL
    (integral_projection_sq_le_of_frobeniusSq U β
      (integrable_coord_mul_of_bounded U hUmeas R hR hUbound) L hL hβ hcov)
  have hirem : Integrable (fun ω => (w ω - 1) • U ω) μ := by
    simp_rw [sub_smul, one_smul]
    exact hiwU.sub hiU
  have heq : ∫ ω, (w ω - 1) • U ω ∂μ = ∫ ω, w ω • U ω ∂μ := by
    simp_rw [sub_smul, one_smul]
    rw [integral_sub hiwU hiU, hcenter, sub_zero]
  rw [← heq]
  calc
    _ ≤ ∫ ω, ‖(w ω - 1) • U ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (2 * a * R) * |⟪β, U ω⟫| ∂μ := by
      apply integral_mono_ae hirem.norm (hip.abs.const_mul _)
      filter_upwards [hθ, hUbound] with ω hθ hu
      rw [norm_smul, Real.norm_eq_abs]
      have hexp := Real.abs_exp_sub_one_le hθ
      rw [abs_mul, abs_of_nonneg ha] at hexp
      calc
        _ ≤ (2 * (a * |⟪β, U ω⟫|)) * R :=
          mul_le_mul hexp hu (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = (2 * a * R) * ∫ ω, |⟪β, U ω⟫| ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpbound (by positivity)

theorem integral_prod_weighted_inner_eq_norm_sq (U : Ω → EuclideanSpace ℝ ι) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (_hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    ∫ ω, w ω.1 * w ω.2 * ⟪U ω.1, U ω.2⟫ ∂μ.prod μ = ‖∫ ω, w ω • U ω ∂μ‖ ^ 2 := by
  have hi : Integrable (fun ω => w ω • U ω) μ := by
    refine (integrable_const (μ := μ) (W * R)).mono' (by fun_prop) ?_
    filter_upwards [hUbound, hwbound] with ω hu hw
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hw hu (norm_nonneg _) hW
  have h := norm_integral_sq_eq_integral_prod_inner (fun ω => w ω • U ω) (by fun_prop) hi
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  ring

theorem integral_sq_traceNumerator_le_mean_replica (t : ℝ) (ht : t ≠ 0)
    (U : Ω → EuclideanSpace ℝ ι) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W)
    (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    ∫ g, gaussianWeightedTraceNumerator μ t w U g ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ‖∫ ω, w ω • U ω ∂μ‖ ^ 2 / t ^ 2 +
        5 * W ^ 2 * ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ := by
  let C := fun ω : Ω × Ω => ⟪U ω.1, U ω.2⟫
  let Q := fun ω : Ω × Ω => w ω.1 * w ω.2
  let B := fun ω : Ω × Ω =>
    Q ω * (Real.exp (t ^ 2 * C ω) * (C ω / t ^ 2 + C ω ^ 2) - C ω / t ^ 2)
  have hCmeas : Measurable C := by dsimp [C]; fun_prop
  have hQmeas : Measurable Q := by dsimp [Q]; fun_prop
  have hC := ae_abs_replica_inner_le U R hR hUbound
  have hw1 := (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
  have hw2 := (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
  have hQbound : ∀ᵐ ω ∂μ.prod μ, |Q ω| ≤ W ^ 2 := by
    filter_upwards [hw1, hw2] with ω h1 h2
    dsimp [Q]
    rw [abs_mul]
    nlinarith [mul_le_mul h1 h2 (abs_nonneg _) hW]
  have hCsq : ∀ᵐ ω ∂μ.prod μ, |C ω ^ 2| ≤ R ^ 4 := by
    filter_upwards [hC] with ω hω
    rw [abs_of_nonneg (sq_nonneg _)]
    have hs := mul_self_le_mul_self (abs_nonneg (C ω)) hω
    nlinarith [sq_abs (C ω)]
  have hiCsq := integrable_of_ae_abs_bound (fun ω => C ω ^ 2) (hCmeas.pow_const 2) (R ^ 4) hCsq
  have hibound : Integrable (fun ω => 5 * W ^ 2 * C ω ^ 2) (μ.prod μ) := hiCsq.const_mul _
  have hB : ∀ᵐ ω ∂μ.prod μ, |B ω| ≤ 5 * W ^ 2 * C ω ^ 2 := by
    filter_upwards [hC, hQbound] with ω hc hq
    have hθ : |t ^ 2 * C ω| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hc (sq_nonneg t)).trans hsmall
    dsimp [B]
    rw [abs_mul]
    have h := mul_le_mul hq (abs_gaussianTraceKernel_sub_linear_le t (C ω) ht hθ)
      (abs_nonneg _) (sq_nonneg W)
    nlinarith
  have hiB : Integrable B (μ.prod μ) :=
    hibound.mono' (by dsimp [B]; fun_prop) (by simpa only [Real.norm_eq_abs] using hB)
  have hiLin : Integrable (fun ω => Q ω * C ω) (μ.prod μ) := by
    refine integrable_of_ae_abs_bound _ (by fun_prop) (W ^ 2 * R ^ 2) ?_
    filter_upwards [hC, hQbound] with ω hc hq
    rw [abs_mul]
    exact mul_le_mul hq hc (abs_nonneg _) (sq_nonneg W)
  rw [integral_sq_bounded_gaussianWeightedTraceNumerator t ht U w hUmeas hwmeas R W hR hW
    hUbound hwbound]
  have heq (ω : Ω × Ω) : Q ω * Real.exp (t ^ 2 * C ω) * (C ω / t ^ 2 + C ω ^ 2) =
      Q ω * C ω / t ^ 2 + B ω := by dsimp [B]; ring
  change (∫ ω, Q ω * Real.exp (t ^ 2 * C ω) * (C ω / t ^ 2 + C ω ^ 2) ∂μ.prod μ) ≤ _
  simp_rw [heq]
  rw [integral_add (f := fun ω => Q ω * C ω / t ^ 2) (g := B) (hiLin.div_const _) hiB, integral_div]
  have hmean : ∫ ω, Q ω * C ω ∂μ.prod μ = ‖∫ ω, w ω • U ω ∂μ‖ ^ 2 :=
    integral_prod_weighted_inner_eq_norm_sq U w hUmeas hwmeas R W hR hW hUbound hwbound
  rw [hmean]
  apply add_le_add le_rfl
  calc
    _ ≤ ∫ ω, 5 * W ^ 2 * C ω ^ 2 ∂μ.prod μ :=
      integral_mono_ae hiB hibound (hB.mono fun ω h => (le_abs_self _).trans h)
    _ = _ := integral_const_mul _ _

theorem integral_sq_anchorTraceNumerator_le (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t ^ 2)
    (ht : t ≠ 0) (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι)
    (hUmeas : Measurable U) (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hasmall : a * R ^ 2 ≤ 1 / 2)
    (htsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    ∫ g, gaussianWeightedTraceNumerator μ t (fun ω => Real.exp (a * ⟪β, U ω⟫)) U g ^ 2
      ∂stdGaussian (EuclideanSpace ℝ ι) ≤ 22 * L ^ 2 := by
  let w := fun ω => Real.exp (a * ⟪β, U ω⟫)
  have hw := ae_anchorWeight_le_two a ha β U R L hR hLR hβ hUbound hasmall
  have hmean := norm_integral_centered_anchor_signal_le a ha β U hUmeas R L hR hL hLR hβ
    hUbound hcenter hasmall hcov
  have hmeansq : ‖∫ ω, w ω • U ω ∂μ‖ ^ 2 ≤ (2 * a * R * L) ^ 2 := by
    have hs := mul_self_le_mul_self (norm_nonneg _) hmean
    nlinarith
  have hscale : a ^ 2 * R ^ 2 ≤ t ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left hasmall ha
    nlinarith
  have hlinear : ‖∫ ω, w ω • U ω ∂μ‖ ^ 2 / t ^ 2 ≤ 2 * L ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_ne_zero ht)).2
    nlinarith [mul_le_mul_of_nonneg_right hscale (sq_nonneg L)]
  have hrep : ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ ≤ L ^ 2 := by
    rw [integral_prod_inner_sq_eq_frobeniusSq_of_bounded U hUmeas R hR hUbound]
    exact hcov
  calc
    _ ≤ ‖∫ ω, w ω • U ω ∂μ‖ ^ 2 / t ^ 2 +
        5 * 2 ^ 2 * ∫ ω, ⟪U ω.1, U ω.2⟫ ^ 2 ∂μ.prod μ :=
      integral_sq_traceNumerator_le_mean_replica t ht U w hUmeas (by dsimp [w]; fun_prop)
        R 2 hR (by norm_num) hUbound hw htsmall
    _ ≤ 2 * L ^ 2 + 5 * 2 ^ 2 * L ^ 2 :=
      add_le_add hlinear (mul_le_mul_of_nonneg_left hrep (by norm_num))
    _ = _ := by ring

theorem eLpNorm_two_anchorTraceNumerator_le (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t ^ 2)
    (ht : t ≠ 0) (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι)
    (hUmeas : Measurable U) (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hcenter : ∫ ω, U ω ∂μ = 0) (hasmall : a * R ^ 2 ≤ 1 / 2)
    (htsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    eLpNorm (gaussianWeightedTraceNumerator μ t (fun ω => Real.exp (a * ⟪β, U ω⟫)) U) 2
      (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal (5 * L) := by
  have hw := ae_anchorWeight_le_two a ha β U R L hR hLR hβ hUbound hasmall
  have hi := memLp_two_bounded_gaussianWeightedTraceNumerator t ht U _ hUmeas (by fun_prop)
    R 2 hR (by norm_num) hUbound hw
  apply eLpNorm_two_le_of_integral_sq_le_real _ hi _ (by positivity)
  have h := integral_sq_anchorTraceNumerator_le a t ha hat ht β U hUmeas R L hR hL hLR hβ
    hUbound hcenter hasmall htsmall hcov
  nlinarith [sq_nonneg L]

end SqrtDiffusion.Posterior
