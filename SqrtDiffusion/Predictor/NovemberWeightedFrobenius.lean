import SqrtDiffusion.Predictor.NovemberCenteredMoment

/-! Dimension-free absolute weighted Frobenius bound for the retained posterior. -/

open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {Ω : Type*} {ι : Type} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

private theorem coord_abs_le (u : EuclideanSpace ℝ ι) (i : ι) :
    |u i| ≤ ‖u‖ := by
  simpa only [EuclideanSpace.basisFun_inner] using
    (abs_real_inner_le_norm (EuclideanSpace.basisFun ι ℝ i) u).trans_eq (by simp)

private theorem integrable_weighted_coords (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    {r : Ω → ℝ} (hr : Measurable r) (hr₀ : ∀ x, 0 ≤ r x)
    (hi : Integrable (fun x => r x * ‖U x‖ ^ 2) μ) (i j : ι) :
    Integrable (fun x => r x * (U x i * U x j)) μ := by
  have hcoord (k : ι) : Measurable (fun x => U x k) := by
    have h : Measurable (fun x => ⟪EuclideanSpace.basisFun ι ℝ k, U x⟫) := by fun_prop
    simpa only [EuclideanSpace.basisFun_inner] using h
  refine hi.mono' (hr.mul ((hcoord i).mul (hcoord j))).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hr₀ x), pow_two]
  gcongr
  · exact hr₀ x
  · exact coord_abs_le (U x) i
  · exact coord_abs_le (U x) j

/-- The norm of a positive weighted moment matrix is at most its radial
second moment. The replica proof does not count coordinates. -/
theorem weighted_frobenius_le_radial (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    {r : Ω → ℝ} (hr : Measurable r) (hr₀ : ∀ x, 0 ≤ r x)
    (hi : Integrable (fun x => r x * ‖U x‖ ^ 2) μ) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) ≤
      ∫ x, r x * ‖U x‖ ^ 2 ∂μ := by
  have hj := integrable_weighted_coords U hU hr hr₀ hi
  let g := fun x => r x * ‖U x‖ ^ 2
  have hg (x) : 0 ≤ g x := mul_nonneg (hr₀ x) (sq_nonneg _)
  have hgi : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg
  apply (Real.sqrt_le_left hgi).2
  rw [← integral_real_weighted_inner_sq r U hj, pow_two, ← integral_mul_const]
  apply integral_mono (integrable_integral_real_weighted_inner_sq r U hj) (hi.mul_const _)
  intro x
  change (∫ y, r x * r y * ⟪U x, U y⟫ ^ 2 ∂μ) ≤ g x * (∫ y, g y ∂μ)
  rw [← integral_const_mul]
  apply integral_mono (integrable_real_weighted_inner_sq_right r U hj x) (hi.const_mul _)
  intro y
  have he : ⟪U x, U y⟫ ^ 2 ≤ (‖U x‖ * ‖U y‖) ^ 2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (U x) (U y)) 2
  calc
    _ ≤ r x * r y * (‖U x‖ * ‖U y‖) ^ 2 :=
      mul_le_mul_of_nonneg_left he (mul_nonneg (hr₀ x) (hr₀ y))
    _ = _ := by unfold g; ring

omit [Fintype ι] in
private theorem weighted_frobenius_add (U : Ω → EuclideanSpace ℝ ι)
    (r q : Ω → ℝ) (hr : ∀ i j, Integrable (fun x => r x * (U x i * U x j)) μ)
    (hq : ∀ i j, Integrable (fun x => q x * (U x i * U x j)) μ) :
    realWeightedSecondMoment μ (fun x => r x + q x) U =
      fun i j => realWeightedSecondMoment μ r U i j + realWeightedSecondMoment μ q U i j := by
  funext i j
  simp only [realWeightedSecondMoment, add_mul, integral_add (hr i j) (hq i j)]

/-- With `r` nonnegative, the low-weight part costs at most `b` times the
ordinary Frobenius norm. Only the radial tail is paid in the ambient norm. -/
theorem weighted_frobenius_split (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (r q : Ω → ℝ) (hr : Measurable r) (hq : Measurable q)
    (hr₀ : ∀ x, 0 ≤ r x) (hq₀ : ∀ x, 0 ≤ q x)
    {b : ℝ} (hb : 0 ≤ b) (hle : ∀ x, r x ≤ b + q x)
    (hU2 : Integrable (fun x => ‖U x‖ ^ 2) μ)
    (hqi : Integrable (fun x => q x * ‖U x‖ ^ 2) μ) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ r U)) ≤
      b * Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) +
        ∫ x, q x * ‖U x‖ ^ 2 ∂μ := by
  have hconst : Integrable (fun x => b * ‖U x‖ ^ 2) μ := hU2.const_mul b
  have hbq : Integrable (fun x => (b + q x) * ‖U x‖^2) μ := by
    simp only [add_mul]; exact hconst.add hqi
  have hcoord (k : ι) : Measurable (fun x => U x k) := by
    have h : Measurable (fun x => ⟪EuclideanSpace.basisFun ι ℝ k, U x⟫) := by fun_prop
    simpa only [EuclideanSpace.basisFun_inner] using h
  have hbound := sqrt_frobeniusSq_realWeightedSecondMoment_mono_of_le
    r (fun x => b + q x) U hr hcoord
    (integrable_weighted_coords U hU (measurable_const.add hq)
      (fun x => add_nonneg hb (hq₀ x)) hbq)
    (ae_of_all _ fun x => ⟨hr₀ x, hle x⟩)
  have hadd := weighted_frobenius_add U (fun _ => b) q
    (integrable_weighted_coords U hU measurable_const (fun _ => hb) hconst)
    (integrable_weighted_coords U hU hq hq₀ hqi)
  rw [hadd] at hbound
  refine hbound.trans ((sqrt_frobeniusSq_add_le _ _).trans ?_)
  have hbmat : realWeightedSecondMoment μ (fun _ => b) U =
      (fun i j => b * secondMomentMatrix (μ := μ) U i j) := by
    funext i j
    simp only [realWeightedSecondMoment, secondMomentMatrix, integral_const_mul]
  rw [hbmat, sqrt_frobeniusSq_const_mul, abs_of_nonneg hb]
  exact add_le_add_right (weighted_frobenius_le_radial U hU hq hq₀ hqi) _


variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The exact absolute second moment bound used by the source complex-posterior
lemma. The leading covariance term uses Frobenius, not trace. -/
theorem centeredLikelihood_absolute_frobenius (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p ℓ : ℝ} (hp : 4 ≤ p)
    (hE : Integrable (fun x => Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|))) (Channel.posterior prior s z))
    (hBd : (∫ x, Real.exp (p*((centeredLikelihood prior s z v x).re +
        |(centeredLikelihood prior s z v x).im|)) ∂Channel.posterior prior s z) ≤ Real.exp ℓ)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment (Channel.posterior prior s z)
      (fun x => ‖channelComplexTiltDensity prior s z v x‖) (Channel.posteriorFluctuation prior s z))) ≤
    Real.exp 1 * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
      Real.sqrt (∫ x, ‖Channel.posteriorFluctuation prior s z x‖ ^ 4
        ∂Channel.posterior prior s z) *
        Real.sqrt (Real.exp (2-p) * ((4/3:ℝ)^p * Real.exp ℓ)) := by
  let μ := Channel.posterior prior s z
  let U := Channel.posteriorFluctuation prior s z
  let ρ := channelComplexTiltDensity prior s z v
  let q := expCutoffTail ρ
  have hU : Measurable U := measurable_channelComplexTilt_signal prior s z
  have hULp := Channel.memLp_posteriorFluctuation prior s z
  have hρ := centeredLikelihood_density_memLp_two prior s z v hp hE hBd hSmall
  have hρm : Measurable ρ := by
    have hB := centeredLikelihood_measurable prior s z v
    have hm : Measurable (fun x => Complex.exp (centeredLikelihood prior s z v x) /
      (∫ y, Complex.exp (centeredLikelihood prior s z v y) ∂μ)) := by fun_prop
    rw [show ρ = _ from (funext (centeredLikelihood_normalized prior s z v)).symm]
    exact hm
  have hq : Measurable q :=
    hρm.norm.piecewise (measurableSet_lt measurable_const hρm.norm) measurable_const
  have hq₀ (x : EuclideanSpace ℝ ι) : 0 ≤ q x := by unfold q expCutoffTail; split <;> positivity
  have hqLp : MemLp q 2 μ := hρ.norm.mono hq.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hq₀ x), Real.norm_of_nonneg (norm_nonneg (ρ x))]
    unfold q expCutoffTail
    split <;> simp)
  have hU2Lp : MemLp (fun x => ‖U x‖ ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hU.norm.pow_const 2).aestronglyMeasurable).2
      (by simpa only [← pow_mul] using (hULp 4).integrable_norm_pow')
  have hqi : Integrable (fun x => q x * ‖U x‖ ^ 2) μ := hqLp.integrable_mul hU2Lp
  have hle (x : EuclideanSpace ℝ ι) : ‖ρ x‖ ≤ Real.exp 1 + q x := by
    unfold q expCutoffTail
    split
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
    · simpa using le_of_not_gt ‹¬Real.exp 1 < ‖ρ x‖›
  have hsplit := weighted_frobenius_split U hU (fun x => ‖ρ x‖) q hρm.norm hq
    (fun x => norm_nonneg _) hq₀ (Real.exp_pos 1).le hle (hULp 2).integrable_norm_pow' hqi
  rw [← channelCovarianceMatrix_eq_secondMomentMatrix prior s z] at hsplit
  refine hsplit.trans (add_le_add_right ?_ _)
  simpa only [mul_comm] using centeredLikelihood_rare_second_moment prior s z v hp hE hBd hSmall

end SqrtDiffusion.Predictor.NovemberCausal
