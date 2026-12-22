import SqrtDiffusion.Posterior.GaussianUnboundedNormalizedZero

/-! Actual arbitrary-anchor likelihood linearization without a cutoff tail.
The final source-facing result derives the temporary covariance-radius bound. -/
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Translation of the actual zero-anchor likelihood gives the arbitrary
anchor estimate, with every random product already in its genuine Lp space. -/
theorem gaussianTiltMean_unbounded_linear_precision_no_tail (a p : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K L R : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hLR : L ≤ R^2) (hR : 1 ≤ R)
    (hKR : K+1 ≤ R^2) (hκR : 4*K/κ ≤ R^2) (hap : a*p*R^2 ≤ 1/64)
    (hβ : ‖β‖ ≤ R)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    MemLp (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g-
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g-
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (33*Real.exp (weightedSecondMomentGrowthConstant κ)*a*p*R*L) := by
  let A := gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U)
  let F := fun g => gaussianVectorLikelihoodMean μ (Real.sqrt a) U g-Real.sqrt a • A g
  let D := a • A β
  let E := Real.exp (weightedSecondMomentGrowthConstant κ)
  have hbase := gaussianVectorLikelihoodMean_unbounded_linear_precision a (2*p) ha (by linarith)
    U hU hκ hK hL hLR hR hKR hκR (by nlinarith) hexp hbudget hinit hcenter
  have hshift := gaussianTranslation_memLp_bound (Real.sqrt a • β) p (by linarith) hbase.1
  have heq : (fun g => gaussianTiltMean μ a (Real.sqrt a) β U g-Real.sqrt a • A g) =
      (fun g => F (Real.sqrt a • β+g))+(fun _ => D) := by
    funext g
    simpa only [A, F, D, Pi.add_apply, Real.sq_sqrt ha.le] using gaussianTiltMean_sub_linear_eq_translated (Real.sqrt a) β U g
  have hmem := hshift.1.add (memLp_const D)
  have hnorm : ‖Real.sqrt a • β‖^2 ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt ha.le]
    have hb := pow_le_pow_left₀ (norm_nonneg _) hβ 2
    have hh := mul_le_mul_of_nonneg_left hb ha.le
    nlinarith [mul_nonneg ha.le (sq_nonneg R)]
  have he : Real.exp (‖Real.sqrt a • β‖^2/(2*p)) ≤ 2 := by
    apply exp_le_two_of_le_half
    rw [div_le_iff₀ (by linarith : 0 < 2*p)]
    nlinarith
  have hD : ‖D‖ ≤ a*R*L := by
    dsimp [D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hh := (norm_gaussianMatrixLinearMap_le_frobenius
      (secondMomentMatrix (μ := μ) U) β).trans
      (mul_le_mul hinit hβ (norm_nonneg _) (by linarith : 0 ≤ L))
    have hm := mul_le_mul_of_nonneg_left hh ha.le
    convert hm using 1
    ring
  have hE : 1 ≤ E := by
    apply Real.one_le_exp
    unfold weightedSecondMomentGrowthConstant
    have hh := Real.log_nonneg (le_max_left (1 : ℝ) (2/κ))
    positivity
  rw [heq]
  refine ⟨hmem, ?_⟩
  calc
    _ ≤ eLpNorm (fun g => F (Real.sqrt a • β+g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι))+
        eLpNorm (fun _ : EuclideanSpace ℝ ι => D) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
      eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith))
    _ ≤ ENNReal.ofReal 2*ENNReal.ofReal (8*E*a*(2*p)*R*L)+ENNReal.ofReal (a*R*L) := by
      apply add_le_add
      · exact hshift.2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal he) hbase.2)
      · rw [eLpNorm_const _ (by simp [show 0 < p by linarith]) (NeZero.ne _)]
        simp only [measure_univ, ENNReal.one_rpow, mul_one]
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hD
    _ = ENNReal.ofReal (32*E*a*p*R*L+a*R*L) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hm : a*R*L ≤ E*a*p*R*L := by
        have hh : 1 ≤ E*p := by nlinarith
        have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ a*R*L by positivity)
        nlinarith
      dsimp only [E]
      dsimp only [E] at hm
      nlinarith

end SqrtDiffusion.Posterior
