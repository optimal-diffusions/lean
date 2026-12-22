import DiffusionLower.SquareRoot.RevisedPointwise
import DiffusionLower.Cloud.RevisedRecognition

/-! Actual adjustable rare-cloud prior and same-reference score oracle for
(A.18), reusing the pinned independent-word ensemble and energy gate. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203

open DiffusionLower.SquareRoot.Revised
variable {m N : ℕ}

def weightedCloudPrior (b : ℝ) (S : Cloud m N) : Measure (Euc m) :=
  ENNReal.ofReal (1-b) • DiffusionLower.Cloud.Revised.reference m +
    ENNReal.ofReal b • empiricalPrior S

theorem weightedCloud_probability (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) : IsProbabilityMeasure (weightedCloudPrior b S) := by
  let _ := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let _ := isProbabilityMeasure_empiricalPrior hN S
  constructor
  simp only [weightedCloudPrior,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hb1) hb]
  ring_nf
  exact ENNReal.ofReal_one

private theorem weightedCloud_memLp (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) : MemLp id 2 (weightedCloudPrior b S) := by
  let _ := weightedCloud_probability hm hN S hb hb1
  exact MemLp.of_bound (by fun_prop) _ (ae_add_measure_iff.2
    ⟨Measure.ae_smul_measure (DiffusionLower.Cloud.Revised.ae_norm_reference_le m) _,
      Measure.ae_smul_measure (ae_norm_empiricalPrior_le S) _⟩)

private theorem weightedCloudIntegral (b : ℝ) (S : Cloud m N)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : Euc m → V) (hg : Integrable f (DiffusionLower.Cloud.Revised.reference m))
    (hp : Integrable f (empiricalPrior S)) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (∫ y, f y ∂weightedCloudPrior b S) =
      (1-b) • (∫ y, f y ∂DiffusionLower.Cloud.Revised.reference m) +
      b • (∫ y, f y ∂empiricalPrior S) := by
  unfold weightedCloudPrior
  rw [integral_add_measure (hg.smul_measure ENNReal.ofReal_ne_top)
    (hp.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hb1), ENNReal.toReal_ofReal hb]

def weightedCloudRatio (b : ℝ) (S : Cloud m N) (t : ℝ) (x : Euc m) : ℝ :=
  (b/(1-b))*likelihoodRatio S t x

def weightedCloudCorrection (b : ℝ) (S : Cloud m N) (t : ℝ) (x : Euc m) : Euc m :=
  (weightedCloudRatio b S t x/(1+weightedCloudRatio b S t x)) • scoreDifference S t x

def weightedCloudEnergy (b : ℝ) (S : Cloud m N) (t : ℝ) (x : Euc m) : ℝ :=
  (b/(1-b))*energy S t x

def weightedCloudOracle (b : ℝ) (S : Cloud m N) (esc : ℝ) : Field m := fun t x =>
  if 0 < t then referenceField m t x +
    (timeMask t * Dense.cutoff (4*weightedCloudEnergy b S t x/esc^2)) •
      weightedCloudCorrection b S t x else 0

theorem weightedCloud_score_identity (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b t : ℝ} (hb : 0 < b) (hb1 : b < 1) (ht : 0 < t) (x : Euc m) :
    exactScore (weightedCloudPrior b S) t x = referenceField m t x +
      weightedCloudCorrection b S t x := by
  let R := DiffusionLower.Cloud.Revised.reference m
  let priorW := weightedCloudPrior b S
  let _ := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let _ := isProbabilityMeasure_empiricalPrior hN S
  let _ := weightedCloud_probability hm hN S hb.le hb1.le
  let g := referenceDensity m t x
  let p := smoothedDensity (empiricalPrior S) t x
  let a := 1-b
  let Wg := ∫ y, gaussianKernel m t (x-y) • y ∂R
  let Wp := ∫ y, gaussianKernel m t (x-y) • y ∂empiricalPrior S
  have ha : 0 < a := sub_pos.mpr hb1
  have hg : 0 < g := DiffusionLower.Cloud.Revised.referenceDensity_pos hm ht x
  have hp : 0 < p := empiricalDensity_pos hN S ht x
  have hgp : 0 < a*g+b*p := by positivity
  have hf : 0 < 1+(b/a)*(p/g) := by positivity
  have hG : referenceMean m t x = g⁻¹ • Wg :=
    Dense.posteriorMean_eq_weighted_integral R (DiffusionLower.Cloud.Revised.memLp_reference hm) ht x
  have hP : empiricalMean S t x = p⁻¹ • Wp := by
    rw [← posteriorMean_empiricalPrior hN S ht]
    exact Dense.posteriorMean_eq_weighted_integral _ (memLp_id_empiricalPrior hN S) ht x
  have hmass : smoothedDensity priorW t x = a*g+b*p := by
    unfold smoothedDensity
    exact weightedCloudIntegral b S _
      (Dense.PhysicalChannel.integrable_gaussianKernel R ht x)
      (Dense.PhysicalChannel.integrable_gaussianKernel _ ht x) hb.le hb1.le
  have hI : (∫ y, gaussianKernel m t (x-y) • y ∂priorW) = a • Wg+b • Wp :=
    weightedCloudIntegral b S _
      (Dense.integrable_gaussianKernel_smul_id R (DiffusionLower.Cloud.Revised.memLp_reference hm) ht x)
      (Dense.integrable_gaussianKernel_smul_id _ (memLp_id_empiricalPrior hN S) ht x) hb.le hb1.le
  have hM : Dense.PhysicalChannel.posteriorMean priorW t x =
      (1+(b/a)*(p/g))⁻¹ • referenceMean m t x +
        (((b/a)*(p/g))/(1+(b/a)*(p/g))) • empiricalMean S t x := by
    rw [Dense.posteriorMean_eq_weighted_integral priorW (weightedCloud_memLp hm hN S hb.le hb1.le) ht,
      hmass,hI,hG,hP,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    have h₁ : (a*g+b*p)⁻¹*a = (1+(b/a)*(p/g))⁻¹*g⁻¹ := by
      field_simp [hgp.ne',hf.ne',ha.ne',hg.ne']
    have h₂ : (a*g+b*p)⁻¹*b = (((b/a)*(p/g))/(1+(b/a)*(p/g)))*p⁻¹ := by
      field_simp [hgp.ne',hf.ne',ha.ne',hg.ne',hp.ne']
    rw [h₁,h₂]
  rw [Dense.PhysicalChannel.exactScore_eq priorW (weightedCloud_memLp hm hN S hb.le hb1.le) ht,hM]
  unfold referenceField weightedCloudCorrection scoreDifference weightedCloudRatio likelihoodRatio
  rw [ite_eq_left ht]
  change t⁻¹ • (((1+(b/a)*(p/g))⁻¹ • referenceMean m t x +
      (((b/a)*(p/g))/(1+(b/a)*(p/g))) • empiricalMean S t x)-x) = _
  have hh : (1+(b/a)*(p/g))⁻¹ = 1-((b/a)*(p/g))/(1+(b/a)*(p/g)) := by
    field_simp [hf.ne']
    ring
  rw [hh]
  module

theorem weightedCloud_energy_controls (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b t : ℝ} (hb : 0 < b) (hb1 : b < 1) (ht : 0 < t) (x : Euc m) :
    t*‖weightedCloudCorrection b S t x‖^2 ≤ weightedCloudEnergy b S t x/4 := by
  let F := weightedCloudRatio b S t x
  have hF : 0 < F := by
    unfold F weightedCloudRatio
    exact mul_pos (div_pos hb (sub_pos.mpr hb1)) (likelihoodRatio_pos hm hN S ht x)
  have hpos : 0 < 1+F := by positivity
  have hsc : F/(1+F)^2 ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (F-1)]
  unfold weightedCloudCorrection
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hF.le hpos.le)]
  have hE : weightedCloudEnergy b S t x = t*F*‖scoreDifference S t x‖^2 := by
    unfold weightedCloudEnergy energy F weightedCloudRatio
    ring
  rw [hE]
  calc
    _ = (F/(1+F)^2)*(t*F*‖scoreDifference S t x‖^2) := by
      change t*((F/(1+F))*‖scoreDifference S t x‖)^2 = _
      field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hsc (show 0 ≤ t*F*‖scoreDifference S t x‖^2 from by positivity)
      linarith

theorem weightedCloud_pointwise (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b t esc : ℝ} (hb : 0 < b) (hb1 : b < 1) (ht : 1 ≤ t) (he : 0 < esc) (x : Euc m) :
    Real.sqrt t*‖weightedCloudOracle b S esc t x-exactScore (weightedCloudPrior b S) t x‖ ≤ esc := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [weightedCloud_score_identity hm hN S hb hb1 ht0]
  unfold weightedCloudOracle
  rw [ite_eq_left ht0,timeMask_eq_one ht,one_mul,add_sub_add_left_eq_sub]
  let H := weightedCloudEnergy b S t x
  let c := Dense.cutoff (4*H/esc^2)
  have hc : 0 ≤ c ∧ c ≤ 1 := ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩
  by_cases hH : esc^2/2 ≤ H
  · have hc1 : c = 1 := Dense.cutoff_of_two_le ((le_div_iff₀ (sq_pos_of_pos he)).2 (by linarith))
    change Real.sqrt t * ‖c • weightedCloudCorrection b S t x - weightedCloudCorrection b S t x‖ ≤ esc
    simp [hc1,he.le]
  · have hH' : H ≤ esc^2/2 := le_of_not_ge hH
    change Real.sqrt t * ‖c • weightedCloudCorrection b S t x - weightedCloudCorrection b S t x‖ ≤ esc
    rw [show c • weightedCloudCorrection b S t x - weightedCloudCorrection b S t x =
      (c-1) • weightedCloudCorrection b S t x by rw [sub_smul,one_smul]]
    have hnorm : ‖(c-1) • weightedCloudCorrection b S t x‖ ≤ ‖weightedCloudCorrection b S t x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hc.2)]
      simp only [neg_sub]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hc.1])
    apply (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans
    apply (sq_le_sq₀ (by positivity) he.le).mp
    rw [mul_pow,Real.sq_sqrt ht0.le]
    have hu := weightedCloud_energy_controls hm hN S hb hb1 ht0 x
    change t * ‖weightedCloudCorrection b S t x‖^2 ≤ H/4 at hu
    nlinarith [sq_nonneg esc,hH']

/-- Reducing the cloud weight cannot increase which queries need a private
answer. Thus the full prior window probability proof applies unchanged. -/
theorem weightedCloud_agrees_off_original_revealing (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {b t esc : ℝ} (hb : 0 < b) (hb1 : b ≤ 1/2)
    (ht : 0 < t) (he : 0 < esc) (x : Euc m) (hW : (t,x) ∉ revealingSet S esc) :
    weightedCloudOracle b S esc t x = referenceField m t x := by
  have hRatio : b/(1-b) ≤ (1:ℝ) := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hE := energy_nonneg hm hN S ht x
  unfold weightedCloudOracle
  rw [ite_eq_left ht]
  by_cases hT : t ≤ 1/2
  · rw [timeMask_eq_zero hT,zero_mul,zero_smul,add_zero]
  · have hD : energy S t x ≤ esc^2/4 := by
      by_contra! h
      exact hW ⟨lt_of_not_ge hT,h⟩
    have hEw : weightedCloudEnergy b S t x ≤ esc^2/4 :=
      (mul_le_of_le_one_left hE hRatio).trans hD
    have hg : Dense.cutoff (4*weightedCloudEnergy b S t x/esc^2)=0 :=
      Dense.cutoff_of_le_one ((div_le_iff₀ (sq_pos_of_pos he)).2 (by linarith))
    rw [hg,mul_zero,zero_smul,add_zero]

/-- Terminal recognition for the actual Gaussian-smoothed rare cloud, with
its exact mixture mass rather than the old hard-coded weight `1/2`. -/
theorem weightedCloud_private_mass (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {b δ : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ENNReal.ofReal ((1-Real.exp (-(m:ℝ)/20))*b) ≤ smoothed
      (DiffusionLower.Cloud.dilate (Real.sqrt δ) (weightedCloudPrior b S)) δ
      (DiffusionLower.Cloud.Revised.recognition δ (fun i => (S i : Euc m))) := by
  let _ := weightedCloud_probability hm hN S hb hb1
  rw [DiffusionLower.Cloud.Revised.recognition_mass_dilation hδ]
  let w : Fin N → ℝ := fun _ => b*(N:ℝ)⁻¹
  have hw : ∀ i, 0 ≤ w i := fun _ => by dsimp [w]; positivity
  have hsum : ∑ i, w i = b := by
    unfold w
    rw [← Finset.mul_sum,SquareRoot.sum_empiricalWeight hN,mul_one]
  have hSub : (∑ i, ENNReal.ofReal (w i) • Measure.dirac (S i : Euc m)) ≤ weightedCloudPrior b S := by
    simp only [w,ENNReal.ofReal_mul hb,mul_smul]
    rw [← Finset.smul_sum]
    exact Measure.le_add_left le_rfl
  simpa only [hsum] using DiffusionLower.Cloud.Revised.raw_private_mass S w hw
    (weightedCloudPrior b S) hSub

end DiffusionLower.Revision20261203
