import DiffusionLower.Revision20261203.PreprocessingOriginalCloud
import DiffusionLower.CurrentManuscript.PointwiseOracle

/-! The literal radial cutoff on the adjustable-mass mixture correction,
without a time mask. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
open DiffusionLower.SquareRoot.Revised
variable {d n : ℕ}

def weightedPointwiseOracle (b : ℝ) (S : Cloud d n) (esc : ℝ) : Field d := fun t x =>
  if 0<t then referenceField d t x+
    Dense.cutoff (2*t*‖weightedCloudCorrection b S t x‖^2/esc^2) •
      weightedCloudCorrection b S t x else 0

theorem measurable_weightedPointwiseOracle (hd : 1≤d) (b esc : ℝ) :
    Measurable (fun p : Cloud d n × Query d => weightedPointwiseOracle b p.1 esc p.2.1 p.2.2) := by
  have ht : Measurable (fun p : Cloud d n × Query d => p.2.1) := measurable_fst.comp measurable_snd
  have hR : Measurable (fun p : Cloud d n × Query d => weightedCloudRatio b p.1 p.2.1 p.2.2) :=
    measurable_const.mul (measurable_likelihoodRatio hd n)
  have hC : Measurable (fun p : Cloud d n × Query d => weightedCloudCorrection b p.1 p.2.1 p.2.2) :=
    (hR.div (measurable_const.add hR)).smul (measurable_scoreDifference hd n)
  have hc : Measurable (fun p : Cloud d n × Query d =>
      Dense.cutoff (2*p.2.1*‖weightedCloudCorrection b p.1 p.2.1 p.2.2‖^2/esc^2)) :=
    Dense.contDiff_cutoff.continuous.measurable.comp
    (((measurable_const.mul ht).mul (hC.norm.pow_const 2)).div_const (esc^2))
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (((measurable_referenceField hd).comp measurable_snd).add (hc.smul hC)) measurable_const

theorem weightedPointwiseOracle_score_error (hd : 1≤d) (hn : 0<n) (S : Cloud d n)
    {b t esc : ℝ} (hb : 0<b) (hb1 : b<1) (ht : 0<t) (he : 0<esc) (x : Euc d) :
    Real.sqrt t*‖weightedPointwiseOracle b S esc t x-exactScore (weightedCloudPrior b S) t x‖≤esc := by
  rw [weightedCloud_score_identity hd hn S hb hb1 ht]
  unfold weightedPointwiseOracle
  rw [ite_eq_left ht,add_sub_add_left_eq_sub]
  let Δ := weightedCloudCorrection b S t x
  let c := Dense.cutoff (2*t*‖Δ‖^2/esc^2)
  have hc0 := Dense.cutoff_nonneg (2*t*‖Δ‖^2/esc^2)
  have hc1 := Dense.cutoff_le_one (2*t*‖Δ‖^2/esc^2)
  change Real.sqrt t*‖c • Δ-Δ‖≤esc
  by_cases hlarge : esc^2≤t*‖Δ‖^2
  · have hc : c=1 := Dense.cutoff_of_two_le ((le_div_iff₀ (sq_pos_of_pos he)).2 (by nlinarith))
    simp only [hc,one_smul,sub_self,norm_zero,mul_zero]
    exact he.le
  · have hn : ‖c • Δ-Δ‖≤‖Δ‖ := by
      rw [show c • Δ-Δ=(c-1) • Δ by module,norm_smul,Real.norm_eq_abs,
        abs_of_nonpos (by dsimp only [c]; linarith)]
      exact mul_le_of_le_one_left (norm_nonneg Δ) (by dsimp only [c]; linarith)
    apply (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg t)).trans
    apply (sq_le_sq₀ (by positivity) he.le).mp
    rw [mul_pow,Real.sq_sqrt ht.le]
    exact le_of_not_ge hlarge

theorem weighted_correction_norm_le (hd : 1≤d) (hn : 0<n) (S : Cloud d n)
    {b t : ℝ} (hb : 0<b) (hb1 : b≤1/2) (ht : 0<t) (x : Euc d) :
    ‖weightedCloudCorrection b S t x‖≤‖mixtureCorrection S t x‖ := by
  have hF := likelihoodRatio_pos hd hn S ht x
  have hb' : 0<1-b := by linarith
  have hr : 0<b/(1-b) := div_pos hb hb'
  have hr1 : b/(1-b)≤1 := (div_le_one hb').2 (by linarith)
  have hW : 0<weightedCloudRatio b S t x := mul_pos hr hF
  have hcoef : weightedCloudRatio b S t x/(1+weightedCloudRatio b S t x)≤
      likelihoodRatio S t x/(1+likelihoodRatio S t x) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    dsimp only [weightedCloudRatio]
    nlinarith [mul_le_mul_of_nonneg_right hr1 hF.le]
  change ‖(weightedCloudRatio b S t x/(1+weightedCloudRatio b S t x)) • scoreDifference S t x‖≤
    ‖(likelihoodRatio S t x/(1+likelihoodRatio S t x)) • scoreDifference S t x‖
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (div_nonneg hW.le (by positivity)),
    Real.norm_of_nonneg (div_nonneg hF.le (by positivity))]
  exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

theorem weighted_disagreement_subset (hd : 1≤d) (hn : 0<n) (S : Cloud d n)
    {b t esc : ℝ} (hb : 0<b) (hb1 : b≤1/2) (ht : 0<t) (he : 0<esc) (x : Euc d) :
    weightedPointwiseOracle b S esc t x ≠ referenceField d t x →
      pointwiseOracle S esc t x ≠ referenceField d t x := by
  intro hw hh
  have hnorm := weighted_correction_norm_le hd hn S hb hb1 ht x
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm
  have harg : 2*t*‖weightedCloudCorrection b S t x‖^2/esc^2≤
      2*t*‖mixtureCorrection S t x‖^2/esc^2 := by gcongr
  have hcut := Real.smoothTransition.monotone (sub_le_sub_right harg 1)
  change Dense.cutoff _≤Dense.cutoff _ at hcut
  have hz : Dense.cutoff (2*t*‖mixtureCorrection S t x‖^2/esc^2) • mixtureCorrection S t x=0 := by
    simpa only [pointwiseOracle,ite_eq_left ht,add_eq_left] using hh
  rcases smul_eq_zero.mp hz with hc|hΔ
  · have hcw : Dense.cutoff (2*t*‖weightedCloudCorrection b S t x‖^2/esc^2)=0 :=
      le_antisymm (hc ▸ hcut) (Dense.cutoff_nonneg _)
    exact hw (by simp only [weightedPointwiseOracle,ite_eq_left ht,hcw,zero_smul,add_zero])
  · rw [hΔ,norm_zero] at hnorm
    have hΔw : weightedCloudCorrection b S t x=0 := norm_eq_zero.mp
      (le_antisymm hnorm (norm_nonneg _))
    exact hw (by simp only [weightedPointwiseOracle,ite_eq_left ht,hΔw,smul_zero,add_zero])

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
