import SqrtDiffusion.Posterior.GaussianUnboundedNormalizationData

/-! Actual normalized zero-anchor Gaussian likelihood errors without cutoff tails. -/
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Normalization preserves the raw covariance scale. The upper-radius
condition on the temporary supplied scale will be derived internally by the
source-facing consumer from the exponential moment. -/
theorem gaussianVectorLikelihoodMean_unbounded_linear_error_hypercontractive
    (t ρ p : ℝ) (hp : 2 ≤ p) (hρ : |ρ| ≤ 1) (hρp : (2*p-1)*ρ^2 ≤ 1)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K L R : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hLR : L ≤ R^2) (hR : 1 ≤ R)
    (hKR : K+1 ≤ R^2) (hκR : 4*K/κ ≤ R^2) (htR : t^2*R^2 ≤ 1)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    MemLp (fun g => gaussianVectorLikelihoodMean μ (t*ρ) U g-
      (t*ρ) • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => gaussianVectorLikelihoodMean μ (t*ρ) U g-
      (t*ρ) • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (4*Real.exp (weightedSecondMomentGrowthConstant κ)*t^2*R*L) := by
  let A := gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U)
  let s := t*ρ
  let B := gaussianVectorLinearRemainder μ s U
  let Z := gaussianPartitionPerturbation μ s U
  let F := fun g => gaussianVectorLikelihoodMean μ s U g-s • A g
  let H := B-Z • (s • (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
  let E := Real.exp (weightedSecondMomentGrowthConstant κ)
  have hi2 : Integrable (fun ω => ‖U ω‖^2) μ := by
    simpa only [Real.rpow_two, zero_mul, Real.exp_zero, mul_one] using
      integrable_norm_rpow_mul_exp_norm_sq U hU (p := 2) (a := 0) (by norm_num) hκ hexp
  have hU2 := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mpr hi2
  have hκR0 : 4/κ ≤ R^2 := by
    have hm : (4 : ℝ)/κ ≤ 4*K/κ := div_le_div_of_nonneg_right (by linarith) hκ.le
    exact hm.trans hκR
  have hρp' : (p-1)*ρ^2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hB := gaussianVectorLinearRemainder_unbounded_hypercontractive_scale t ρ p hp hρ hρp'
    U hU hκ hK hL hR hKR hκR0 htR hexp hbudget hinit
  have hZ := gaussianPartitionPerturbation_unbounded_hypercontractive_scale t ρ (2*p)
    (by linarith) hρ hρp U hU hκ hK hL hR hKR hκR0 htR hexp hbudget hinit hcenter
  have hA := gaussianMatrixLinearMap_memLp_bound (2*p) (by linarith)
    (secondMomentMatrix (μ := μ) U)
  have hAL : MemLp (s • (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
      (ENNReal.ofReal (2*p)) (stdGaussian (EuclideanSpace ℝ ι)) := hA.1.const_smul s
  have : (ENNReal.ofReal (2*p)).HolderTriple (ENNReal.ofReal (2*p)) (ENNReal.ofReal p) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < 2*p),
      ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < p),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hH : MemLp H (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := hB.1.sub (hZ.1.smul hAL)
  have hρsq : ρ^2 ≤ 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hs : s^2*R^2 ≤ 1 := by
    dsimp [s]
    have hm := mul_le_mul_of_nonneg_left hρsq (show 0 ≤ t^2*R^2 by positivity)
    nlinarith
  have htrace := (frobenius_secondMoment_unbounded_le_exponential_budget U hU hκ hexp hbudget).2
  have htraceR : (∫ ω, ‖U ω‖^2 ∂μ) ≤ R^2 := by
    have hupper : K/κ ≤ R^2 := by
      rw [div_le_iff₀ hκ]
      have hh := (div_le_iff₀ hκ).mp hκR
      nlinarith
    exact htrace.trans hupper
  have hsTrace : s^2*(∫ ω, ‖U ω‖^2 ∂μ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left htraceR (sq_nonneg s)).trans hs
  have hmF : Measurable F := by
    dsimp [F]
    exact (measurable_gaussianVectorLikelihoodMean s U hU).sub (A.continuous.measurable.const_smul s)
  have hpoint : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖F g‖ ≤ 2*‖H g‖ := by
    filter_upwards [] with g
    have hinv := gaussianTiltPartition_unbounded_inv_le_two s U hU hU2 hcenter hsTrace g
    change ‖gaussianVectorLikelihoodMean μ s U g-s • A g‖ ≤ _
    rw [gaussianVectorLikelihoodMean_unbounded_sub_linear_eq s U hU hU2 hcenter g,
      norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have hm := (hH.const_smul (2 : ℝ)).mono hmF.aestronglyMeasurable
    (by simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hpoint)
  have hfactor : |s| * Real.sqrt (2*p-1)*L ≤ R := by
    have hn : 0 ≤ 2*p-1 := by linarith
    have hsq : (|s| * Real.sqrt (2*p-1)*R)^2 ≤ 1 := by
      have hbase := mul_le_mul_of_nonneg_left hρp (show 0 ≤ t^2*R^2 by positivity)
      have he : (|s| * Real.sqrt (2*p-1)*R)^2 =
          (t^2*R^2)*((2*p-1)*ρ^2) := by
        rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hn]
        dsimp [s]
        ring
      rw [he]
      exact hbase.trans (by simpa using htR)
    have hunit : |s| * Real.sqrt (2*p-1)*R ≤ 1 := by
      nlinarith [show 0 ≤ |s| * Real.sqrt (2*p-1)*R by positivity]
    calc _ ≤ |s| * Real.sqrt (2*p-1)*R^2 :=
        mul_le_mul_of_nonneg_left hLR (by positivity)
      _ = (|s| * Real.sqrt (2*p-1)*R)*R := by ring
      _ ≤ 1*R := mul_le_mul_of_nonneg_right hunit (by linarith : 0 ≤ R)
      _ = R := one_mul _
  have hALbound : eLpNorm (s • (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
      (ENNReal.ofReal (2*p)) (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal R := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    calc
      _ ≤ ENNReal.ofReal |s| * ENNReal.ofReal (Real.sqrt (2*p-1)*L) := by
        gcongr
        exact hA.2.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hinit (Real.sqrt_nonneg _)))
      _ = ENNReal.ofReal (|s| * Real.sqrt (2*p-1)*L) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg s)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hfactor
  refine ⟨hm, ?_⟩
  change eLpNorm F (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤ _
  calc
    _ ≤ 2*eLpNorm H (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
      simpa only [ENNReal.ofReal_ofNat] using
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmF.aestronglyMeasurable hpoint (ENNReal.ofReal p)
    _ ≤ 2*(eLpNorm B (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι))+
        eLpNorm (Z • (s • (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)))
          (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι))) := by
      gcongr
      exact eLpNorm_sub_le (by simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith))
    _ ≤ 2*(ENNReal.ofReal (E*t^2*R*L)+ENNReal.ofReal (E*t^2*L)*ENNReal.ofReal R) := by
      gcongr
      · exact hB.2
      · exact (eLpNorm_smul_le_mul_eLpNorm hZ.1.aestronglyMeasurable hAL.aestronglyMeasurable).trans
          (mul_le_mul' hZ.2 hALbound)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ E*t^2*L),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ E*t^2*R*L) (by positivity),
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]
      congr 1
      dsimp [E]
      ring

/-- Actual precision zero-anchor linear error, retaining every real order and
no amplitude floor. The temporary upper scale is removed by the final source
wrapper using the proved exponential-budget bound. -/
theorem gaussianVectorLikelihoodMean_unbounded_linear_precision (a p : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) {κ K L R : ℝ}
    (hκ : 0 < κ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hLR : L ≤ R^2) (hR : 1 ≤ R)
    (hKR : K+1 ≤ R^2) (hκR : 4*K/κ ≤ R^2) (hap : a*p*R^2 ≤ 1/8)
    (hexp : Integrable (fun ω => Real.exp (κ*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (κ*‖U ω‖^2) ∂μ) ≤ Real.exp K)
    (hinit : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0) :
    MemLp (fun g => gaussianVectorLikelihoodMean μ (Real.sqrt a) U g-
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => gaussianVectorLikelihoodMean μ (Real.sqrt a) U g-
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ := μ) U) g)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (8*Real.exp (weightedSecondMomentGrowthConstant κ)*a*p*R*L) := by
  let t := Real.sqrt a*Real.sqrt (2*p-1)
  let ρ := 1/Real.sqrt (2*p-1)
  have hp1 : 0 < 2*p-1 := by linarith
  have hs : 1 ≤ Real.sqrt (2*p-1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ 2*p-1 by linarith)
  have hsp : 0 < Real.sqrt (2*p-1) := Real.sqrt_pos.mpr hp1
  have hρ : |ρ| ≤ 1 := by
    dsimp [ρ]
    rw [abs_of_pos (one_div_pos.mpr hsp), div_le_iff₀ hsp]
    simpa only [one_mul] using hs
  have hρp : (2*p-1)*ρ^2 ≤ 1 := by
    dsimp [ρ]
    rw [div_pow, Real.sq_sqrt hp1.le]
    simp [hp1.ne']
  have ht : t^2 = a*(2*p-1) := by
    dsimp [t]
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hp1.le]
  have htR : t^2*R^2 ≤ 1 := by rw [ht]; nlinarith [mul_nonneg ha.le (sq_nonneg R)]
  have htr : t*ρ = Real.sqrt a := by dsimp [t, ρ]; field_simp
  have hb := gaussianVectorLikelihoodMean_unbounded_linear_error_hypercontractive t ρ p hp hρ hρp
    U hU hκ hK hL hLR hR hKR hκR htR hexp hbudget hinit hcenter
  rw [htr] at hb
  refine ⟨hb.1, hb.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [ht]
  have hcoef : 0 ≤ Real.exp (weightedSecondMomentGrowthConstant κ)*R*L := by positivity
  nlinarith [mul_nonneg hcoef ha.le]

end SqrtDiffusion.Posterior
