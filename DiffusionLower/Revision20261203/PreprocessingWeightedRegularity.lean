import DiffusionLower.Revision20261203.PreprocessingWeightedCloud
import DiffusionLower.SquareRoot.RevisedLipschitz
import DiffusionLower.SquareRoot.RevisedSmooth
import DiffusionLower.Smoothness.SmoothClass

/-! Both score regularity estimates for the adjustable-mass (A.18) cloud. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
open DiffusionLower.SquareRoot.Revised
variable {m N : ℕ}

private theorem weightedCloudRatio_pos (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b t : ℝ} (hb : 0 < b) (hb1 : b < 1) (ht : 0 < t) (x : Euc m) :
    0 < weightedCloudRatio b S t x :=
  mul_pos (div_pos hb (sub_pos.mpr hb1)) (likelihoodRatio_pos hm hN S ht x)

private theorem weightedCloudRatio_hasFDerivAt (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    (b : ℝ) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    HasFDerivAt (weightedCloudRatio b S t)
      (weightedCloudRatio b S t x • innerSL ℝ (scoreDifference S t x)) x := by
  have h := (hasFDerivAt_likelihoodRatio hm hN S ht x).const_mul (b/(1-b))
  change HasFDerivAt (fun y : Euc m => (b/(1-b))*likelihoodRatio S t y)
    ((b/(1-b)*likelihoodRatio S t x) • innerSL ℝ (scoreDifference S t x)) x
  simpa only [smul_smul] using h

theorem weightedCloud_oracle_hasFDerivAt_bound (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {t esc M : ℝ} (ht : 0 < t) (he : 0 < esc) (hM : 0 ≤ M)
    (hχ : ∀ y, |deriv Dense.cutoff y| ≤ M) (x : Euc m) :
    ∃ T : Euc m →L[ℝ] Euc m,
      HasFDerivAt (weightedCloudOracle b S esc t) T x ∧ ‖T‖ ≤ t⁻¹+(13+40*M)*m/t^2 := by
  let π := DiffusionLower.Cloud.Revised.reference m
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let D : Euc m →L[ℝ] Euc m := differenceDerivative hm hN S t x
  obtain ⟨T,hT,hTb⟩ := maskedCorrection_derivative (weightedCloudRatio b S t) (scoreDifference S t)
    x D ht he hM hχ ((weightedCloudRatio_pos hm hN S hb hb1 ht x))
    (weightedCloudRatio_hasFDerivAt hm hN S b ht x) (hasFDerivAt_difference hm hN S ht x)
  have hD : ‖D‖ ≤ 8*m/t^2 := norm_Ddifference_le hm hN S ht x
  have hΔ := norm_difference_sq_le hm hN S ht x
  have hg := hasFDerivAt_exactPhysicalScore π (DiffusionLower.Cloud.Revised.memLp_reference hm) ht x
  let G := t⁻¹ • (physicalCovariance π t x - ContinuousLinearMap.id ℝ (Euc m))
  have hG : ‖G‖ ≤ t⁻¹+4*m/t^2 := by
    have hh := norm_fderiv_exactPhysicalScore_le π (Real.sqrt_nonneg _) ht
      (DiffusionLower.Cloud.Revised.ae_norm_reference_le m) x
    rw [hg.fderiv,Real.sq_sqrt (Nat.cast_nonneg m)] at hh
    exact hh
  have hId : weightedCloudOracle b S esc t = fun y => exactScore π t y +
      (timeMask t) • (Dense.cutoff (4*(t*weightedCloudRatio b S t y*‖scoreDifference S t y‖^2)/esc^2) •
        (weightedCloudRatio b S t y/(1+weightedCloudRatio b S t y)) • scoreDifference S t y) := by
    funext y
    simp only [weightedCloudOracle, ite_eq_left ht, referenceField_eq hm ht,
      weightedCloudCorrection, weightedCloudEnergy, weightedCloudRatio, energy,
      smul_smul,mul_assoc]
    congr 3
    ring
  refine ⟨G+(timeMask t) • T, ?_, ?_⟩
  · rw [hId]
    let f := fun z : Euc m =>
      Dense.cutoff (4 * (t * weightedCloudRatio b S t z * ‖scoreDifference S t z‖ ^ 2) / esc ^ 2) •
        (weightedCloudRatio b S t z / (1 + weightedCloudRatio b S t z)) • scoreDifference S t z
    change HasFDerivAt (exactScore π t + timeMask t • f) (G+timeMask t • T) x
    exact hg.add (hT.const_smul (timeMask t))
  · have hmask : 0 ≤ timeMask t ∧ timeMask t ≤ 1 :=
      ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩
    calc
      _ ≤ ‖G‖+‖(timeMask t) • T‖ := norm_add_le _ _
      _ ≤ (t⁻¹+4*m/t^2)+((1+4*M)*‖D‖+(1/4+2*M)*‖scoreDifference S t x‖^2) := by
        have htn : ‖timeMask t • T‖ ≤ ‖T‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hmask.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hmask.2
        exact add_le_add hG (htn.trans hTb)
      _ ≤ (t⁻¹+4*m/t^2)+((1+4*M)*(8*m/t^2)+(1/4+2*M)*(4*m/t^2)) := by gcongr
      _ = _ := by ring

theorem weightedCloud_oracle_spatialLipschitz (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {t esc M : ℝ} (ht : 0 < t) (he : 0 < esc) (hM : 0 ≤ M)
    (hχ : ∀ y, |deriv Dense.cutoff y| ≤ M) (x y : Euc m) :
    ‖weightedCloudOracle b S esc t x - weightedCloudOracle b S esc t y‖ ≤ (t⁻¹+(13+40*M)*m/t^2)*‖x-y‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=weightedCloudOracle b S esc t)
    (fun z _ => ?_) (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · obtain ⟨T,hT,_⟩ := weightedCloud_oracle_hasFDerivAt_bound hm hN S hb hb1 ht he hM hχ z
    exact hT.differentiableAt
  · obtain ⟨T,hT,hb⟩ := weightedCloud_oracle_hasFDerivAt_bound hm hN S hb hb1 ht he hM hχ z
    rwa [hT.fderiv]

theorem weightedCloud_oracle_smooth (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (esc : ℝ) :
    IsSmoothField m (weightedCloudOracle b S esc) := by
  intro q hq
  have hq' : (0 : ℝ) < q.1 := hq
  refine ContDiffAt.contDiffWithinAt ?_
  have htime : ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => timeMask p.1) q :=
    Dense.contDiff_cutoff.contDiffAt.comp q (contDiffAt_const.mul contDiffAt_fst)
  have hE : ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => weightedCloudEnergy b S p.1 p.2) q :=
    contDiffAt_const.mul (contDiffAt_energy hm hN S hq')
  have hmask : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc m => Dense.cutoff (4*weightedCloudEnergy b S p.1 p.2/esc^2)) q :=
    Dense.contDiff_cutoff.contDiffAt.comp q ((contDiffAt_const.mul hE).div_const _)
  have hF : ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => weightedCloudRatio b S p.1 p.2) q :=
    contDiffAt_const.mul (contDiffAt_likelihoodRatio hm S hq')
  have hpos : 1+weightedCloudRatio b S q.1 q.2 ≠ 0 := by
    have hh := weightedCloudRatio_pos hm hN S hb hb1 hq' q.2
    positivity
  have hmc : ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => weightedCloudCorrection b S p.1 p.2) q :=
    (hF.div (contDiffAt_const.add hF) hpos).smul (contDiffAt_scoreDifference hm hN S hq')
  have hmain := (contDiffAt_referenceField hm hq').add ((htime.mul hmask).smul hmc)
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime m).mem_nhds hq'] with p hp
  have hp' : (0 : ℝ) < p.1 := hp
  rw [weightedCloudOracle,ite_eq_left hp']
  rfl

theorem weightedCloud_true_spatialLipschitz (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b t : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (ht : 0 < t) (x y : Euc m) :
    ‖exactScore (weightedCloudPrior b S) t x-exactScore (weightedCloudPrior b S) t y‖ ≤
      (t⁻¹+4*m/t^2)*‖x-y‖ := by
  let _ := weightedCloud_probability hm hN S hb hb1
  have hNorm : ∀ᵐ u ∂weightedCloudPrior b S, ‖u‖ ≤ Real.sqrt m := ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (DiffusionLower.Cloud.Revised.ae_norm_reference_le m) _,
      Measure.ae_smul_measure (ae_norm_empiricalPrior_le S) _⟩
  have h := norm_sub_exactPhysicalScore_le (weightedCloudPrior b S) (Real.sqrt_nonneg _) ht hNorm x y
  rw [Real.sq_sqrt (Nat.cast_nonneg m)] at h
  exact h

end
end DiffusionLower.Revision20261203
