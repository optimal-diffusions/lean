import DiffusionLower.Dense.RevisedFluctuation
import DiffusionLower.Cloud.RevisedInformation
import DiffusionLower.Dense.PosteriorGeometry
import SqrtDiffusion.Probability.MeanHellinger

/-!
# Revised Lemma 4.6: the posterior bias is one directional covariance

The log likelihood is the genuine revised conditioned-ball posterior
information. Its O(d) variance and the Lipschitz constant of the sum of
suppressed fractions control the mean as a vector without another dimension
factor. No direction or query is assumed typical.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense
  (removedFraction exists_bound_deriv_removedFraction hasDerivAt_removedFraction
    memLp_smooth_ballCond contDiff_removedFraction)
open DiffusionLower.Cloud.Revised
  (physicalPosterior_eq_posterior posterior_eq_ballCond variance_information_le covariance_le_posterior)

private theorem variance_comp_lipschitz {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} {g : ℝ → ℝ} {C : ℝ≥0}
    (hf : MemLp f 2 μ) (hgf : MemLp (fun x => g (f x)) 2 μ) (hg : LipschitzWith C g) :
    variance (fun x => g (f x)) μ ≤ (C:ℝ)^2*variance f μ := by
  let a := ∫ x, f x ∂μ
  have hv := variance_sub_const hgf.aestronglyMeasurable (g a)
  rw [← hv, variance_eq_integral hf.aemeasurable, ← integral_const_mul]
  have hi := (hgf.sub (memLp_const (g a))).integrable_sq
  have hj := ((hf.sub (memLp_const a)).integrable_sq).const_mul ((C:ℝ)^2)
  apply (variance_le_expectation_sq (hgf.sub (memLp_const (g a))).aestronglyMeasurable).trans
  change (∫ x, (g (f x)-g a)^2 ∂μ) ≤ _
  apply integral_mono hi hj
  intro x
  have h := hg.dist_le_mul (f x) a
  simp only [Real.dist_eq] at h
  simpa only [Pi.sub_apply, mul_pow, sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h

def suppressionLipschitz : ℝ≥0 :=
  ⟨Classical.choose exists_bound_deriv_removedFraction,
    (Classical.choose_spec exists_bound_deriv_removedFraction).1⟩

theorem lipschitz_suppression (M : ℕ) {K : ℝ} (hK : 0 < K) :
    LipschitzWith suppressionLipschitz (removedFraction M K) := by
  apply lipschitzWith_of_nnnorm_deriv_le (𝕜:=ℝ)
    (fun z => (hasDerivAt_removedFraction M K z).differentiableAt)
  intro z
  change |deriv (removedFraction M K) z| ≤ (suppressionLipschitz:ℝ)
  exact (Classical.choose_spec exists_bound_deriv_removedFraction).2 M K hK z

def biasConstant : ℝ := (suppressionLipschitz:ℝ)^2*(64*Real.exp (1/2))

theorem biasConstant_nonneg : 0 ≤ biasConstant := by unfold biasConstant; positivity

private theorem mean_posterior_id_memLp {d : ℕ} (hd : 0 < d) (t : ℝ) (x : Euc d) :
    MemLp (id : Euc d → Euc d) 2 (PhysicalChannel.posterior (Cloud.Revised.reference d) t x) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  let _ := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.Revised.reference d) t x
  have hb := (PhysicalChannel.posterior_absolutelyContinuous (Cloud.Revised.reference d) t x).ae_le
    (Cloud.Revised.ae_norm_reference_le d)
  exact MemLp.of_bound (by fun_prop) _ hb

private theorem memLp_posterior_smooth {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (x : Euc d) {f : Euc d → ℝ} (hf : ContDiff ℝ ∞ f) :
    MemLp f 2 (PhysicalChannel.posterior (Cloud.Revised.reference d) t x) := by
  rw [physicalPosterior_eq_posterior ht, posterior_eq_ballCond ht (by omega : 1 ≤ d)]
  exact memLp_smooth_ballCond (Cloud.postScale_pos ht)
    (Real.sqrt_pos.2 (by exact_mod_cast hd)) _ hf

private theorem information_smooth {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (x : Euc d) : ContDiff ℝ ∞ (Cloud.Revised.information d t x) := by
  have hc : ContDiff ℝ ∞ (fun y : Euc d => x-y) := contDiff_const.sub contDiff_id
  have hk : ContDiff ℝ ∞ (fun y : Euc d => gaussianKernel d t (x-y)) := by
    unfold gaussianKernel
    exact contDiff_const.mul (((hc.norm_sq (𝕜:=ℝ)).neg.div_const (2*t)).exp)
  exact (hk.div_const _).log fun y => (referenceLikelihood_pos hd ht x y).ne'

private theorem covariance_sq_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (covariance f g μ)^2 ≤ variance f μ * variance g μ := by
  have h := SqrtDiffusion.Probability.integral_mul_sq_le_integral_sq_mul_integral_sq μ
    (fun y => f y-∫ z, f z ∂μ) (fun y => g y-∫ z, g z ∂μ)
    (hf.sub (memLp_const _)) (hg.sub (memLp_const _))
  simpa only [covariance, ← variance_eq_integral hf.aemeasurable,
    ← variance_eq_integral hg.aemeasurable] using h

private theorem projection_bias {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x v : Euc d) :
    (inner ℝ v (removedNumeratorMean d M K t x))^2 ≤
      biasConstant*((d:ℝ)*t/(1+t))*‖v‖^2 := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  let _ := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.Revised.reference d) t x
  let P := PhysicalChannel.posterior (Cloud.Revised.reference d) t x
  let X := Cloud.Revised.information d t x
  let H := fun y => removedFraction M K (X y)
  let a := referenceMean d t x
  have hY : MemLp (id : Euc d → Euc d) 2 P := mean_posterior_id_memLp hd t x
  have hX : MemLp X 2 P := memLp_posterior_smooth hd ht x (information_smooth hd ht x)
  have hH : MemLp H 2 P := memLp_posterior_smooth hd ht x
    ((contDiff_removedFraction M K).comp (information_smooth hd ht x))
  have hL : MemLp (fun y => inner ℝ v y) 2 P := hY.const_inner v
  have hHU : Integrable (fun y => H y • (y-a)) P :=
    (show MemLp (fun y => H y • (y-a)) 1 P from hH.smul (hY.sub (memLp_const a))).integrable
      (by norm_num)
  have hmean : (∫ y, inner ℝ v y ∂P) = inner ℝ v a := by
    change (∫ y, inner ℝ v (id y) ∂P) = _
    rw [integral_inner (hY.integrable (by norm_num))]
    rfl
  have hz : removedNumeratorMean d M K t x = ∫ y, H y • (y-a) ∂P :=
    removedNumerator_mean_eq_posterior hd hK ht x
  have hcov : inner ℝ v (removedNumeratorMean d M K t x) =
      covariance (fun y => inner ℝ v y) H P := by
    rw [hz, ← integral_inner hHU, covariance_eq_sub hL hH, hmean]
    have hi1 : Integrable (fun y => H y*inner ℝ v y) P := hH.integrable_mul hL
    have hi2 : Integrable (fun y => H y*inner ℝ v a) P :=
      (hH.integrable (by norm_num)).mul_const _
    have he (y : Euc d) : inner ℝ v (H y • (y-a)) =
        H y*inner ℝ v y-H y*inner ℝ v a := by
      rw [inner_smul_right, inner_sub_right]
      ring
    simp_rw [he]
    rw [integral_sub hi1 hi2, integral_mul_const]
    congr 1
    · apply integral_congr_ae
      exact .of_forall (fun y => mul_comm _ _)
    · ring
  rw [hcov]
  apply (covariance_sq_le P hL hH).trans
  have hdir : variance (fun y => inner ℝ v y) P ≤ t/(1+t)*‖v‖^2 := by
    rw [show P = Cloud.Revised.posterior d t x from physicalPosterior_eq_posterior ht x]
    exact covariance_le_posterior (by omega : 1 ≤ d) ht x v
  have hvar : variance H P ≤ biasConstant*d := by
    apply (variance_comp_lipschitz P hX hH (lipschitz_suppression M hK)).trans
    have hi : variance X P ≤ (64*Real.exp (1/2))*(d:ℝ) := by
      rw [show P = Cloud.Revised.posterior d t x from physicalPosterior_eq_posterior ht x]
      exact variance_information_le (by omega : 1 ≤ d) ht x
    simpa only [biasConstant, mul_assoc] using
      mul_le_mul_of_nonneg_left hi (sq_nonneg (suppressionLipschitz:ℝ))
  have h := mul_le_mul hdir hvar (variance_nonneg _ _) (by positivity)
  convert h using 1
  ring

theorem norm_removedNumeratorMean_sq_le {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    ‖removedNumeratorMean d M K t x‖^2 ≤ biasConstant*((d:ℝ)*t/(1+t)) := by
  let z := removedNumeratorMean d M K t x
  by_cases hz : z = 0
  · change ‖z‖^2 ≤ _
    rw [hz, norm_zero, zero_pow (by decide)]
    exact mul_nonneg biasConstant_nonneg (by positivity)
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let v := ‖z‖⁻¹ • z
    have hv : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hn.ne']
    have hvz : inner ℝ v z = ‖z‖ := by
      dsimp [v]
      rw [inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      field_simp
    have h := projection_bias (M:=M) hd hK ht x v
    change (inner ℝ v z)^2 ≤ _ at h
    rw [hvz, hv, one_pow, mul_one] at h
    exact h

end
end DiffusionLower.Dense.Revised
