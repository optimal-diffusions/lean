import DiffusionLower.Revision20261203.PreprocessingSineActualCoordinates
import DiffusionLower.Revision20261203.PreprocessingSinePayloadTest

/-! Conditioning the genuine orthant-sine measure on its physical clean
label gives the exact scalar tilt whose signed expectation we checked. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {r : ℕ}

theorem orthantSineRatio_selected {h : ℝ} (hh : 0<h)
    (sg : Orthant r → Bool) (freq : Orthant r → ℝ) (z : Euc r) (x : ℝ) :
    orthantSineRatio h sg freq z x =
      1+(orthantMask h (trueOrthant z) z/2)*orthantSign (sg (trueOrthant z))*
        sin (freq (trueOrthant z)*x) := by
  classical
  unfold orthantSineRatio
  rw [Finset.sum_eq_single (trueOrthant z)]
  · ring
  · intro j _ hj
    rw [orthantMask_eq_zero_of_other hh z hj,zero_mul,zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem orthantSine_actual_conditional_payload {h : ℝ} (hh : 0<h)
    (sg : Orthant r → Bool) (freq : Orthant r → ℝ) (F : Euc r × ℝ → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ x, |F x|≤B) :
    (∫ p, F p ∂orthantSinePrior h sg freq) =
    ∫ z, ∫ x, F (z,x) ∂sineTiltedGaussian (freq (trueOrthant z))
      (orthantMask h (trueOrthant z) z/2) (orthantSign (sg (trueOrthant z))) ∂stdGaussian (Euc r) := by
  let G := stdGaussian (Euc r)
  let Q := gaussianReal 0 1
  let f := fun p : Euc r × ℝ => orthantSineRatio h sg freq p.1 p.2
  have hf : Measurable f := orthantSineRatio_measurable h sg freq
  have hf0 (p : Euc r × ℝ) : 0≤f p :=
    (by norm_num : (0:ℝ)≤1/2).trans (orthantSineRatio_interval hh sg freq p.1 p.2).1
  have hf1 (p : Euc r × ℝ) : f p≤3/2 :=
    (orthantSineRatio_interval hh sg freq p.1 p.2).2
  have hI : Integrable (fun p => f p*F p) (G.prod Q) := by
    apply Integrable.mono' (integrable_const ((3/2:ℝ)*B)) (hf.mul hF).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun p => by
      change |f p*F p|≤_
      rw [abs_mul,abs_of_nonneg (hf0 p)]
      exact (mul_le_mul_of_nonneg_left (hB p) (hf0 p)).trans
        (mul_le_mul_of_nonneg_right (hf1 p) ((abs_nonneg _).trans (hB p))))
  unfold orthantSinePrior
  change (∫ p, F p ∂(G.prod Q).withDensity (fun p => ENNReal.ofReal (f p)))=_
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hf0 _),smul_eq_mul]
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [] with z
  let j := trueOrthant z
  let w := orthantMask h j z/2
  let g := fun x : ℝ => 1+w*orthantSign (sg j)*sin (freq j*x)
  have hg : Measurable g := by unfold g; fun_prop
  have he (x : ℝ) : f (z,x)=g x := orthantSineRatio_selected hh sg freq z x
  have hg0 (x : ℝ) : 0≤g x := he x ▸ hf0 (z,x)
  unfold sineTiltedGaussian
  change _ = ∫ x, F (z,x) ∂Q.withDensity (fun x => ENNReal.ofReal (g x))
  rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hg0 _),smul_eq_mul,he]

end
end DiffusionLower.Revision20261203
