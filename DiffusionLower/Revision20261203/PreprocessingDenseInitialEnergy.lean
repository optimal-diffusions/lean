import DiffusionLower.Revision20261203.PreprocessingLabeledHighVariance
import DiffusionLower.SquareRoot.ImportanceCutoff

/-! The initial high-time squared-density energy of the actual empirical
dense cloud is exponentially small at its original exponential sample size.
This uses its genuine independent law and physical Gaussian kernel. -/

open MeasureTheory ProbabilityTheory Real
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 950000

variable {X : Type*} [MeasurableSpace X]

theorem scalar_iid_variance_le (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) {n : ℕ} (hn : 0 < n) :
    (∫ u : Fin n → X, (likelihoodAverage f n u-(∫ x, f x ∂μ))^2 ∂iidLaw μ n) ≤
      (∫ x, (f x)^2 ∂μ)/n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hI : Integrable f μ := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hM : (∫ u, likelihoodAverage f n u ∂iidLaw μ n)=∫ x, f x ∂μ :=
    integral_average μ hI hn
  have hV : variance (likelihoodAverage f n) (iidLaw μ n) = variance f μ/n := by
    unfold likelihoodAverage
    rw [variance_const_mul]
    have hv := variance_sum_pi (X:=fun _ : Fin n => f) (μ:=fun _ : Fin n => μ) (fun _ => hf)
    have hv' : variance (fun u : Fin n → X => ∑ i, f (u i)) (iidLaw μ n) =
        (n:ℝ)*variance f μ := by
      have he : (∑ i : Fin n, (fun u : Fin n → X => f (u i))) =
          (fun u : Fin n → X => ∑ i, f (u i)) := by
        funext u
        exact Finset.sum_apply u _ _
      simpa only [iidLaw,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hv
    rw [hv']
    field_simp
  have hAvg := integrable_likelihoodAverage μ hI n
  rw [← hM,← variance_eq_integral hAvg.aemeasurable,hV]
  apply div_le_div_of_nonneg_right _ hnR.le
  rw [variance_eq_sub hf]
  exact sub_le_self _ (sq_nonneg _)

variable {m n : ℕ}

def denseRawEnergy (t : ℝ) (S : Fin n → Euc m) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal
    ((likelihoodAverage (fun z => gaussianKernel m t (x-z)) n S-
      smoothedDensity (Cloud.Revised.reference m) t x)^2 /
      smoothedDensity (Cloud.Revised.reference m) t x)

theorem dense_initial_large_variance_expected_energy (hm : 0 < m) (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ S, denseRawEnergy t S ∂iidLaw (Cloud.Revised.reference m) n) ≤
      ENNReal.ofReal (exp (3*(m:ℝ)/(2*t)))/(n:ℝ≥0∞) := by
  let μ := Cloud.Revised.reference m
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let ν := iidLaw μ n
  let g := smoothedDensity μ t
  let K := fun x y : Euc m => gaussianKernel m t (x-y)
  let e := fun x S => ENNReal.ofReal ((likelihoodAverage (K x) n S-g x)^2/g x)
  let k := fun x y => ENNReal.ofReal ((K x y)^2/g x)
  have hK : Measurable (fun p : Euc m × Euc m => K p.1 p.2) := by unfold K gaussianKernel; fun_prop
  have hG : Measurable g := by
    exact hK.stronglyMeasurable.integral_prod_right'.measurable
  have he : Measurable (fun p : Euc m × (Fin n → Euc m) => e p.1 p.2) := by
    have hAvg : Measurable (fun p : Euc m × (Fin n → Euc m) => likelihoodAverage (K p.1) n p.2) := by
      have hTerm (i : Fin n) : Measurable (fun p : Euc m × (Fin n → Euc m) => K p.1 (p.2 i)) := by
        unfold K gaussianKernel
        fun_prop
      have hSum : Measurable (fun p : Euc m × (Fin n → Euc m) => ∑ i, K p.1 (p.2 i)) :=
        Finset.measurable_sum Finset.univ (fun i _ => hTerm i)
      unfold likelihoodAverage
      exact (measurable_const (a:=(n:ℝ)⁻¹)).fun_mul hSum
    exact (((hAvg.sub (hG.comp measurable_fst)).pow_const 2).div (hG.comp measurable_fst)).ennreal_ofReal
  have hk : Measurable (fun p : Euc m × Euc m => k p.1 p.2) :=
    ((hK.pow_const 2).div (hG.comp measurable_fst)).ennreal_ofReal
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hnE : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hg (x : Euc m) : 0 < g x := Dense.PhysicalChannel.smoothedDensity_pos μ ht x
  have hPoint (x : Euc m) : (∫⁻ S, e x S ∂ν) ≤ (∫⁻ y, k x y ∂μ)/(n:ℝ≥0∞) := by
    have hKm : Measurable (K x) := by
      unfold K gaussianKernel
      fun_prop
    have hTop (y : Euc m) : ‖K x y‖ ≤ (2*Real.pi*t)^(-(m:ℝ)/2) := by
      unfold K gaussianKernel
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        (by positivity)).trans_eq (mul_one _)
    have hLp : MemLp (K x) 2 μ := MemLp.of_bound hKm.aestronglyMeasurable _
      (Filter.Eventually.of_forall hTop)
    have hBound := scalar_iid_variance_le μ hLp hn
    have hAvg : MemLp (fun S : Fin n → Euc m => likelihoodAverage (K x) n S) 2 ν := by
      unfold likelihoodAverage
      apply MemLp.const_mul
      exact memLp_finsetSum _ (fun i _ => hLp.comp_measurePreserving (measurePreserving_eval _ i))
    have hL : Integrable (fun S : Fin n → Euc m => (likelihoodAverage (K x) n S-g x)^2) ν :=
      (hAvg.sub (memLp_const _)).integrable_sq
    have hR : Integrable (fun y : Euc m => (K x y)^2) μ := hLp.integrable_sq
    have H := div_le_div_of_nonneg_right hBound (hg x).le
    have H' := ENNReal.ofReal_le_ofReal (H.trans_eq (by ring :
      (∫ y, (K x y)^2 ∂μ)/n/g x = (∫ y, (K x y)^2 ∂μ)/g x/n))
    change ENNReal.ofReal ((∫ S, (likelihoodAverage (K x) n S-g x)^2 ∂ν)/g x) ≤
      ENNReal.ofReal (((∫ y, (K x y)^2 ∂μ)/g x)/n) at H'
    -- In this rearrangement both denominators are strictly positive.
    rw [← integral_div,← integral_div,ENNReal.ofReal_div_of_pos hnR,ENNReal.ofReal_natCast,
      ofReal_integral_eq_lintegral_ofReal (hL.div_const _) (Filter.Eventually.of_forall (fun _ =>
        div_nonneg (sq_nonneg _) (hg x).le)),
      ofReal_integral_eq_lintegral_ofReal (hR.div_const _) (Filter.Eventually.of_forall (fun _ =>
        div_nonneg (sq_nonneg _) (hg x).le))] at H'
    exact H'
  change (∫⁻ S, ∫⁻ x, e x S ∂volume ∂ν) ≤ _
  rw [← lintegral_lintegral_swap he.aemeasurable]
  apply (lintegral_mono hPoint).trans
  simp_rw [div_eq_mul_inv,mul_comm _ ((n:ℝ≥0∞)⁻¹)]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hnE)]
  rw [lintegral_lintegral_swap hk.aemeasurable]
  let C := ENNReal.ofReal (exp (3*(m:ℝ)/(2*t)))
  have hW : ∀ᵐ y ∂μ, (∫⁻ x, k x y ∂volume) ≤ C := by
    filter_upwards [Cloud.Revised.ae_norm_reference_le m] with y hy
    exact labeled_single_word_relative_energy hm ht y hy
  have H : (∫⁻ y, ∫⁻ x, k x y ∂volume ∂μ) ≤ C :=
    (lintegral_mono_ae hW).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  change ((n:ℝ≥0∞)⁻¹)*(∫⁻ y, ∫⁻ x, k x y ∂volume ∂μ) ≤ ((n:ℝ≥0∞)⁻¹)*C
  exact mul_le_mul' le_rfl H

end
end DiffusionLower.Revision20261203
