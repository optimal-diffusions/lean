import DiffusionLower.Dense.RevisedVarianceLoss
import DiffusionLower.Cloud.RevisedRecognitionGaussian
import DiffusionLower.Ambiguity.RevisedGaussianShiftEnergy

/-! The deterministic small-variance part of the dense score guarantee. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.CurrentManuscript
open Dense.Revised

theorem dense_referenceDensity_le {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : 0 < t) (x : Euc d) :
    referenceDensity d t x ≤ 2 * SqrtDiffusion.Channel.gaussianConstant (Fin d) := by
  let G := SqrtDiffusion.Channel.gaussianConstant (Fin d)
  have hG : 0 < G := SqrtDiffusion.Channel.gaussianConstant_pos
  have hdom : Cloud.Revised.reference d ≤ (2 : ℝ≥0∞) • stdGaussian (Euc d) := by
    exact Measure.le_iff.mpr fun s _ => by
      simpa only [Measure.smul_apply, smul_eq_mul] using
        Cloud.Revised.reference_le_double_gaussian hd s
  have hi := Dense.PhysicalChannel.integrable_gaussianKernel (stdGaussian (Euc d)) ht x
  have hm := integral_mono_measure hdom
    (Filter.Eventually.of_forall fun y => (gaussianKernel_pos ht (x-y)).le)
    (hi.smul_measure (by norm_num))
  change referenceDensity d t x ≤ _ at hm
  rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul] at hm
  apply hm.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  rw [SqrtDiffusion.Channel.integral_stdGaussian_density]
  have hiK : Integrable (fun y : Euc d => gaussianKernel d t (x-y)) volume := by
    have hh := Ambiguity.Revised.gaussianKernel_integrable ht (0 : Euc d)
    simpa only [sub_zero] using (integrable_comp_sub_left (fun y : Euc d =>
      gaussianKernel d t y) x).mpr (by simpa only [sub_zero] using hh)
  have hbound := integral_mono
    ((SqrtDiffusion.Channel.stdGaussian_integrable_iff_density _).mp hi)
    (hiK.const_mul G) (fun y => by
      have he : Real.exp (-‖y‖^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
      have hk := (gaussianKernel_pos ht (x-y)).le
      change G * Real.exp (-‖y‖^2/2) * gaussianKernel d t (x-y) ≤ G * gaussianKernel d t (x-y)
      nlinarith [mul_nonneg (show 0 ≤ G by positivity) hk,
        mul_le_mul_of_nonneg_right he (show 0 ≤ G * gaussianKernel d t (x-y) by positivity)])
  apply hbound.trans_eq
  rw [integral_const_mul, integral_sub_left_eq_self _ volume x]
  have he := Ambiguity.Revised.gaussianKernel_integral ht (0 : Euc d)
  simpa only [sub_zero, mul_one] using congrArg (fun r : ℝ => G*r) he

theorem dense_oracle_energy_moderate {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    (C : Book d M) {β K E t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2)
    (hK : 0 < K) (ht : 1/16 ≤ t) (hE : 0 < E) :
    t * (∫ x, ‖oracle C β K E t x - exactScore (prior C β) t x‖^2
      ∂smoothed (prior C β) t) ≤ 17*E := by
  have htp : 0 < t := by linarith
  rw [oracle_energy_identity hd hM C hβ hβ' hK htp E]
  have hg := gate_sq_mul_loss_le hd C hβ hβ' K hE htp
  have hr : (t+1)/t ≤ 17 := (div_le_iff₀ htp).mpr (by linarith)
  calc
    _ = ((gate C β K E t)^2 * loss C β K t) * ((t+1)/t) := by ring
    _ ≤ E*17 := mul_le_mul hg hr (by positivity) hE.le
    _ = _ := by ring

theorem dense_light_word_probability {d : ℕ} (hd : 0 < d) (y : Euc d)
    {t K : ℝ} (ht : 0 < t) (hK : 0 < K) (n : ℕ) (hn : 0 < n) :
    (stdGaussian (Euc d)).real {g : Euc d |
      gaussianKernel d t (y + Real.sqrt t • g - y) /
        ((n : ℝ) * referenceDensity d t (y + Real.sqrt t • g)) < 2*K} ≤
      2 * Real.sqrt (K*n) * Real.sqrt ((Real.sqrt t)^d) * (2 : ℝ)^((d : ℝ)/2) := by
  let a := Real.sqrt t
  let B := 2 * Real.sqrt (K*n) * Real.sqrt (a^d)
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : 0 < B := by dsimp only [B]; positivity
  have hsubset : {g : Euc d |
      gaussianKernel d t (y + Real.sqrt t • g - y) /
        ((n : ℝ) * referenceDensity d t (y + Real.sqrt t • g)) < 2*K} ⊆
      {g : Euc d | 1 ≤ B * Real.exp ((1/4 : ℝ)*‖g‖^2)} := by
    intro g hg
    have hD := referenceDensity_pos hd ht (y+Real.sqrt t • g)
    have hsmall := (div_lt_iff₀ (mul_pos hnR hD)).mp hg
    have hupper := dense_referenceDensity_le hd ht (y+Real.sqrt t • g)
    have hk : gaussianKernel d t (y+Real.sqrt t • g-y) =
        a⁻¹^d * SqrtDiffusion.Channel.gaussianConstant (Fin d) *
          Real.exp (-‖g‖^2/2) := by
      rw [show y+Real.sqrt t • g-y = (y+Real.sqrt t • g)-y by rfl,
        Ambiguity.gaussianKernel_eq_affine ht y (y+Real.sqrt t • g)]
      simp only [SqrtDiffusion.Oracle.affineGaussianDensity, Fintype.card_fin,
        add_sub_cancel_left, smul_smul]
      change a⁻¹^d * _ * Real.exp (-‖(a⁻¹*a) • g‖^2/2) = _
      rw [inv_mul_cancel₀ ha.ne', one_smul]
    have hG := SqrtDiffusion.Channel.gaussianConstant_pos (ι := Fin d)
    have hscaled : a⁻¹^d * Real.exp (-‖g‖^2/2) < 4*K*n := by
      rw [hk] at hsmall
      have hh := mul_le_mul_of_nonneg_left hupper (show 0 ≤ 2*K*n by positivity)
      nlinarith
    have hpow : a⁻¹^d * a^d = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
    have hexp : Real.exp (-‖g‖^2/2) * (Real.exp ((1/4 : ℝ)*‖g‖^2))^2 = 1 := by
      rw [show (Real.exp ((1/4 : ℝ)*‖g‖^2))^2 =
        Real.exp ((1/4 : ℝ)*‖g‖^2+(1/4 : ℝ)*‖g‖^2) by rw [Real.exp_add, pow_two]]
      rw [← Real.exp_add]
      have heq : -‖g‖^2/2 + ((1/4 : ℝ)*‖g‖^2+(1/4 : ℝ)*‖g‖^2) = 0 := by ring
      rw [heq, Real.exp_zero]
    have hh := mul_lt_mul_of_pos_right hscaled
      (show 0 < a^d * (Real.exp ((1/4 : ℝ)*‖g‖^2))^2 by positivity)
    have hprod : (a⁻¹^d * Real.exp (-‖g‖^2/2)) *
        (a^d * (Real.exp ((1/4 : ℝ)*‖g‖^2))^2) = 1 := by
      calc
        _ = (a⁻¹^d*a^d) * (Real.exp (-‖g‖^2/2) *
          (Real.exp ((1/4 : ℝ)*‖g‖^2))^2) := by ring
        _ = 1 := by rw [hpow, hexp, one_mul]
    rw [hprod] at hh
    have hBsq : B^2 = 4*K*n*a^d := by
      dsimp only [B]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hnB : 0 ≤ B * Real.exp ((1/4 : ℝ)*‖g‖^2) := by positivity
    have hh' : 1 < (B * Real.exp ((1/4 : ℝ)*‖g‖^2))^2 := by
      rw [mul_pow, hBsq]
      nlinarith only [hh]
    change 1 ≤ B * Real.exp ((1/4 : ℝ)*‖g‖^2)
    exact (sq_le_sq₀ zero_le_one hnB).mp (by simpa only [one_pow] using hh'.le)
  have hi := (SqrtDiffusion.Channel.integrable_stdGaussian_exp_norm_sq
    (ι := Fin d) (1/4) (by norm_num)).const_mul B
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun g : Euc d => by positivity :
      ∀ᵐ g ∂stdGaussian (Euc d), 0 ≤ B*Real.exp ((1/4 : ℝ)*‖g‖^2)) hi 1
  simp only [one_mul] at hmark
  apply (measureReal_mono hsubset (measure_ne_top _ _)).trans (hmark.trans_eq ?_)
  rw [integral_const_mul, SqrtDiffusion.Channel.integral_stdGaussian_exp_quarter_norm_sq]
  simp only [Fintype.card_fin, B, a]

def denseLightWeight {d M : ℕ} (C : Book d M) (K t : ℝ) (x : Euc d)
    (ij : WordIndex M) : ℝ :=
  if likelihoodWeight C t x ij < 2*K then likelihoodWeight C t x ij else 0

theorem denseLightWeight_nonneg {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {K t : ℝ} (ht : 0 < t) (x : Euc d) (ij : WordIndex M) :
    0 ≤ denseLightWeight C K t x ij := by
  unfold denseLightWeight
  split_ifs
  · exact likelihoodWeight_nonneg hd C ht x ij
  · rfl

theorem norm_removedNumerator_le_light_sum {d M : ℕ} (hd : 0 < d)
    (C : Book d M) {K t : ℝ} (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    ‖removedNumerator C K t x‖ ≤ 2*Real.sqrt d * ∑ ij, denseLightWeight C K t x ij := by
  classical
  unfold removedNumerator
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ij _
  have hw := likelihoodWeight_nonneg hd C ht x ij
  by_cases hlight : likelihoodWeight C t x ij < 2*K
  · rw [denseLightWeight, ite_eq_left hlight, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (suppression_nonneg hw)]
    have hc0 := Dense.cutoff_nonneg (likelihoodWeight C t x ij / K)
    have hc1 := Dense.cutoff_le_one (likelihoodWeight C t x ij / K)
    have hn := norm_posteriorResidual_le hd C t x ij
    have hs : likelihoodWeight C t x ij * (1-Dense.cutoff (likelihoodWeight C t x ij/K)) ≤
        likelihoodWeight C t x ij := by nlinarith
    apply (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hn hw
  · have hc := Dense.cutoff_of_two_le ((le_div_iff₀ hK).mpr (le_of_not_gt hlight))
    simp only [denseLightWeight, ite_eq_right hlight, hc, sub_self, mul_zero,
      zero_smul, norm_zero, le_refl]

theorem dense_lossIntegrand_light_bound {d M : ℕ} (hd : 0 < d)
    (C : Book d M) {β K t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2)
    (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    (Dense.omega M β)^2 * lossIntegrand C β K t x ≤
      4*d*Dense.omega M β * referenceDensity d t x * ∑ ij, denseLightWeight C K t x ij := by
  let ω := Dense.omega M β
  let R := 2*Real.sqrt d
  let V := ‖removedNumerator C K t x‖
  let Λ := likelihoodRatio C β t x
  let H := ∑ ij, denseLightWeight C K t x ij
  have hω : 0 ≤ ω := by dsimp only [ω, Dense.omega]; positivity
  have hV : 0 ≤ V := norm_nonneg _
  have hΛ : 0 < Λ := lt_of_lt_of_le (by norm_num) (half_le_likelihoodRatio hd C hβ hβ' ht x)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hR2 : R^2 = 4*d := by dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hpersp : ω*V ≤ R*Λ := omega_norm_removedNumerator_le hd C hβ hβ' ht K x
  have hlight : V ≤ R*H := norm_removedNumerator_le_light_sum hd C hK ht x
  have h1 := mul_le_mul_of_nonneg_right hpersp (mul_nonneg hω hV)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlight hω)
    (mul_nonneg hR hΛ.le)
  have henergy : ω^2*V^2 ≤ (4*d*ω*H)*Λ := by
    calc
      _ = ω*V*(ω*V) := by ring
      _ ≤ R*Λ*(ω*(R*H)) := h1.trans h2
      _ = R^2*ω*H*Λ := by ring
      _ = _ := by rw [hR2]
  have hg := (referenceDensity_pos hd ht x).le
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hΛ).mpr henergy) hg
  dsimp only [ω, V, Λ, H] at hh
  unfold lossIntegrand
  convert hh using 1 <;> ring

theorem dense_light_weight_integral {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {K t : ℝ} (ht : 0 < t) (ij : WordIndex M) :
    (∫ x, referenceDensity d t x * denseLightWeight C K t x ij) =
      (stdGaussian (Euc d)).real {g : Euc d |
        likelihoodWeight C t ((C ij : Euc d)+Real.sqrt t • g) ij < 2*K} /
        (Dense.cloudSize M ij.1 : ℝ) := by
  classical
  let E := {x : Euc d | likelihoodWeight C t x ij < 2*K}
  have hw : Measurable (fun x : Euc d => likelihoodWeight C t x ij) :=
    (measurable_likelihoodWeight hd ij).comp
      (show Measurable (fun x : Euc d => (C, (t,x))) by fun_prop)
  have hE : MeasurableSet E := measurableSet_lt hw measurable_const
  have hpoint (x : Euc d) : referenceDensity d t x * denseLightWeight C K t x ij =
      E.indicator (fun x => gaussianKernel d t (x-(C ij : Euc d)) /
        (Dense.cloudSize M ij.1 : ℝ)) x := by
    by_cases hx : x ∈ E
    · have hx' : likelihoodWeight C t x ij < 2*K := hx
      simpa only [denseLightWeight, Set.indicator_of_mem hx, ite_eq_left hx'] using
        referenceDensity_mul_likelihoodWeight hd C ht x ij
    · have hx' : ¬likelihoodWeight C t x ij < 2*K := hx
      simp only [denseLightWeight, Set.indicator_of_notMem hx, ite_eq_right hx', mul_zero]
  simp_rw [hpoint]
  rw [integral_indicator hE, integral_div]
  congr 1
  have hm : (smoothed (Measure.dirac (C ij : Euc d)) t).real E =
      ∫ x in E, gaussianKernel d t (x-(C ij : Euc d)) := by
    rw [Ambiguity.smoothed_dirac_eq_withDensity ht, Measure.real, withDensity_apply _ hE,
      ← ofReal_integral_eq_lintegral_ofReal
        ((Ambiguity.Revised.gaussianKernel_integrable ht _).restrict)
        (Filter.Eventually.of_forall fun x => (gaussianKernel_pos ht _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun x => (gaussianKernel_pos ht _).le)]
  rw [← hm, smoothed_dirac, Measure.real, Measure.map_apply (by fun_prop) hE]
  rfl

theorem integrable_dense_light_weight {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {K t : ℝ} (ht : 0 < t) (ij : WordIndex M) :
    Integrable (fun x => referenceDensity d t x * denseLightWeight C K t x ij) volume := by
  let E := {x : Euc d | likelihoodWeight C t x ij < 2*K}
  have hw : Measurable (fun x : Euc d => likelihoodWeight C t x ij) :=
    (measurable_likelihoodWeight hd ij).comp
      (show Measurable (fun x : Euc d => (C, (t,x))) by fun_prop)
  have hE : MeasurableSet E := measurableSet_lt hw measurable_const
  convert (integrable_referenceDensity_mul_likelihoodWeight hd C ht ij).indicator hE using 1
  funext x
  by_cases hx : x ∈ E
  · have hx' : likelihoodWeight C t x ij < 2*K := hx
    simp only [denseLightWeight, ite_eq_left hx', Set.indicator_of_mem hx]
  · have hx' : ¬likelihoodWeight C t x ij < 2*K := hx
    simp only [denseLightWeight, ite_eq_right hx', Set.indicator_of_notMem hx, mul_zero]

theorem dense_oracle_energy_light {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    (C : Book d M) {β K t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2)
    (hK : 0 < K) (ht : 0 < t) (E : ℝ) :
    t * (∫ x, ‖oracle C β K E t x - exactScore (prior C β) t x‖^2
      ∂smoothed (prior C β) t) ≤
      (4*d*Dense.omega M β/t) * ∑ ij,
        (stdGaussian (Euc d)).real {g : Euc d |
          likelihoodWeight C t ((C ij : Euc d)+Real.sqrt t • g) ij < 2*K} /
          (Dense.cloudSize M ij.1 : ℝ) := by
  let ω := Dense.omega M β
  have hω : 0 ≤ ω := by dsimp only [ω, Dense.omega]; positivity
  have hi (ij : WordIndex M) := integrable_dense_light_weight hd C (K := K) ht ij
  have hsum : Integrable (fun x => referenceDensity d t x *
      ∑ ij, denseLightWeight C K t x ij) volume := by
    simpa only [Finset.mul_sum] using integrable_finsetSum _ (fun ij _ => hi ij)
  have hb := integral_mono
    ((integrable_lossIntegrand hd C hβ hβ' hK ht).const_mul (ω^2))
    (hsum.const_mul (4*d*ω)) (fun x => by
      simpa only [ω, mul_assoc] using dense_lossIntegrand_light_bound hd C hβ hβ' hK ht x)
  rw [integral_const_mul, integral_const_mul] at hb
  have hsumI : (∫ x, referenceDensity d t x * ∑ ij, denseLightWeight C K t x ij) =
      ∑ ij, (stdGaussian (Euc d)).real {g : Euc d |
        likelihoodWeight C t ((C ij : Euc d)+Real.sqrt t • g) ij < 2*K} /
        (Dense.cloudSize M ij.1 : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun ij _ => hi ij)]
    exact Finset.sum_congr rfl (fun ij _ => dense_light_weight_integral hd C ht ij)
  rw [hsumI] at hb
  have hgn := gate_nonneg C β K E t
  have hgle := gate_le_one C β K E t
  have hgs : (gate C β K E t)^2 ≤ 1 := by nlinarith
  have hnon : 0 ≤ ω^2 * ∫ x, lossIntegrand C β K t x :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun x => lossIntegrand_nonneg hd C hβ hβ' K ht x)
  calc
    _ = ((gate C β K E t)^2 / t) * (ω^2 * ∫ x, lossIntegrand C β K t x) := by
      rw [oracle_energy_identity hd hM C hβ hβ' hK ht E]
      unfold loss
      dsimp only [ω]
      field_simp
    _ ≤ (1/t) * (4*d*ω * ∑ ij,
        (stdGaussian (Euc d)).real {g : Euc d |
          likelihoodWeight C t ((C ij : Euc d)+Real.sqrt t • g) ij < 2*K} /
          (Dense.cloudSize M ij.1 : ℝ)) :=
      mul_le_mul (div_le_div_of_nonneg_right hgs ht.le) hb hnon (by positivity)
    _ = _ := by ring

theorem dense_oracle_energy_small_raw {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    (C : Book d M) {β K t : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2)
    (hK : 0 < K) (ht : 0 < t) (E : ℝ) :
    t * (∫ x, ‖oracle C β K E t x - exactScore (prior C β) t x‖^2
      ∂smoothed (prior C β) t) ≤
      (8*β*d*Real.sqrt K*(2:ℝ)^M/t) *
        (Real.sqrt ((Real.sqrt t)^d) * (2:ℝ)^((d:ℝ)/2)) := by
  let A := Real.sqrt ((Real.sqrt t)^d) * (2:ℝ)^((d:ℝ)/2)
  let B := 2*Real.sqrt K*(2:ℝ)^M*A
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hn (ij : WordIndex M) : 0 < Dense.cloudSize M ij.1 := Dense.cloudSize_pos _ _
  have hnR (ij : WordIndex M) : (0 : ℝ) < Dense.cloudSize M ij.1 := by exact_mod_cast hn ij
  have hprob (ij : WordIndex M) :
      (stdGaussian (Euc d)).real {g : Euc d |
        likelihoodWeight C t ((C ij : Euc d)+Real.sqrt t • g) ij < 2*K} ≤ B := by
    have hh := dense_light_word_probability hd (C ij : Euc d) ht hK
      (Dense.cloudSize M ij.1) (hn ij)
    change (stdGaussian (Euc d)).real {g : Euc d |
      likelihoodWeight C t ((C ij : Euc d)+Real.sqrt t • g) ij < 2*K} ≤ _ at hh
    apply hh.trans
    have hncap : (Dense.cloudSize M ij.1 : ℝ) ≤ ((2:ℝ)^M)^2 := by
      simp only [Dense.cloudSize, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_mul]
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      have hi := ij.1.isLt
      omega
    have hs : Real.sqrt (Dense.cloudSize M ij.1) ≤ (2:ℝ)^M := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (hnR ij).le]
      exact hncap
    rw [Real.sqrt_mul hK.le]
    dsimp only [B, A]
    have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*Real.sqrt K by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hh hA]
  have hsum := Finset.sum_le_sum (fun ij (_ : ij ∈ (Finset.univ : Finset (WordIndex M))) =>
    div_le_div_of_nonneg_right (hprob ij) (hnR ij).le)
  have heq : (∑ ij : WordIndex M, B/(Dense.cloudSize M ij.1 : ℝ)) = M*B := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hf (i : Fin M) : (Dense.cloudSize M i : ℝ) * (B/(Dense.cloudSize M i : ℝ)) = B := by
      have hnz : (Dense.cloudSize M i : ℝ) ≠ 0 := by exact_mod_cast (Dense.cloudSize_pos M i).ne'
      field_simp
    simp_rw [hf]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [heq] at hsum
  apply (dense_oracle_energy_light hd hM C hβ hβ' hK ht E).trans
  apply (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4*d*Dense.omega M β/t by
    unfold Dense.omega; positivity)).trans_eq
  dsimp only [B, A, Dense.omega]
  have hMR : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  field_simp
  ring

theorem dense_small_variance_factor {d : ℕ} (hd : 4 ≤ d) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/16) :
    (Real.sqrt ((Real.sqrt t)^d) * (2:ℝ)^((d:ℝ)/2)) / t ≤
      16 * (2:ℝ)^(-(d:ℝ)/2) := by
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have htwo : (0:ℝ) < 2 := by norm_num
  have hsqrt : Real.sqrt ((Real.sqrt t)^d) = t^((d:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have hinv : t⁻¹ = Real.exp (-Real.log t) := by rw [Real.exp_neg, Real.exp_log ht]
  have h16 : (16:ℝ) = Real.exp (4*Real.log 2) := by
    change (16:ℝ) = Real.exp ((4:ℕ)*Real.log 2)
    rw [Real.exp_nat_mul, Real.exp_log htwo]
    norm_num
  have hlog : Real.log t ≤ -4*Real.log 2 := by
    have hh := Real.log_le_log ht ht'
    have he : Real.log (1/16:ℝ) = -4*Real.log 2 := by
      rw [show (1/16:ℝ) = (2^4:ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      ring
    rwa [he] at hh
  rw [hsqrt, div_eq_mul_inv, hinv, Real.rpow_def_of_pos ht,
    Real.rpow_def_of_pos htwo, ← Real.exp_add, ← Real.exp_add,
    h16, Real.rpow_def_of_pos htwo, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (d:ℝ)/4-1 by linarith)
  nlinarith only [hh]

theorem dense_size_mass_factor {d M : ℕ} (hM : (M:ℝ) ≤ (d:ℝ)/4)
    {β : ℝ} (hβ0 : (2:ℝ)^(-(M:ℝ)/4) ≤ β) :
    (2:ℝ)^M * (2:ℝ)^(-(d:ℝ)/2) ≤ β * (2:ℝ)^(-3*(d:ℝ)/16) := by
  have htwo : (0:ℝ) < 2 := by norm_num
  have hh := mul_le_mul_of_nonneg_right hβ0 (show 0 ≤ (2:ℝ)^(5*(M:ℝ)/4) by positivity)
  rw [← Real.rpow_add htwo] at hh
  have he : -(M:ℝ)/4+5*(M:ℝ)/4 = M := by ring
  rw [he, Real.rpow_natCast] at hh
  have hp := mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^(-(d:ℝ)/2) by positivity)
  apply hp.trans
  rw [mul_assoc, ← Real.rpow_add htwo]
  apply mul_le_mul_of_nonneg_left _ ((Real.rpow_pos_of_pos htwo _).le.trans hβ0)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  linarith

theorem dense_oracle_energy_small {d M : ℕ} (hd : 4 ≤ d) (hM : 1 ≤ M)
    (hMd : (M:ℝ) ≤ (d:ℝ)/4) (C : Book d M) {β K t A₀ : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 1/2) (hβ0 : (2:ℝ)^(-(M:ℝ)/4) ≤ β)
    (hK : 1 ≤ K) (hA₀ : 0 < A₀)
    (hdecay : 128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ A₀)
    (ht : 0 < t) (ht' : t ≤ 1/16) :
    t * (∫ x, ‖oracle C β K (budget d A₀ β K) t x - exactScore (prior C β) t x‖^2
      ∂smoothed (prior C β) t) ≤ budget d A₀ β K := by
  have hdp : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hdp
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hraw := dense_oracle_energy_small_raw hdp hM C hβ.le hβ' hKp ht (budget d A₀ β K)
  have hfactor := dense_small_variance_factor hd ht ht'
  have hsize := dense_size_mass_factor hMd hβ0
  have hsqrt : Real.sqrt K ≤ K := by
    nlinarith [Real.sq_sqrt hKp.le, Real.sqrt_nonneg K]
  calc
    _ ≤ (8*β*d*Real.sqrt K*(2:ℝ)^M) *
        ((Real.sqrt ((Real.sqrt t)^d) * (2:ℝ)^((d:ℝ)/2))/t) :=
      hraw.trans_eq (by ring)
    _ ≤ (8*β*d*Real.sqrt K*(2:ℝ)^M) * (16*(2:ℝ)^(-(d:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (128*β*d*Real.sqrt K) * ((2:ℝ)^M*(2:ℝ)^(-(d:ℝ)/2)) := by ring
    _ ≤ (128*β*d*Real.sqrt K) * (β*(2:ℝ)^(-3*(d:ℝ)/16)) :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = (128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16)) * (β^2*Real.sqrt K/d) := by
      field_simp
    _ ≤ A₀ * (β^2*K/d) :=
      mul_le_mul hdecay (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt (sq_nonneg β)) hdR.le) (by positivity) hA₀.le
    _ = _ := by unfold budget; ring

theorem dense_oracle_energy_allTime {d M : ℕ} (hd : 4 ≤ d) (hM : 1 ≤ M)
    (hMd : (M:ℝ) ≤ (d:ℝ)/4) (C : Book d M) {β K A₀ : ℝ}
    (hβ : 0 < β) (hβ' : β ≤ 1/2) (hβ0 : (2:ℝ)^(-(M:ℝ)/4) ≤ β)
    (hK : 1 ≤ K) (hA₀ : 0 < A₀)
    (hdecay : 128*(d:ℝ)^2*(2:ℝ)^(-3*(d:ℝ)/16) ≤ A₀) :
    ∀ t, 0 < t → t * (∫ x,
      ‖oracle C β K (budget d A₀ β K) t x - exactScore (prior C β) t x‖^2
      ∂smoothed (prior C β) t) ≤ 17*budget d A₀ β K := by
  intro t ht
  have hE : 0 < budget d A₀ β K := by unfold budget; positivity
  by_cases hsmall : t ≤ 1/16
  · exact (dense_oracle_energy_small hd hM hMd C hβ hβ' hβ0 hK hA₀ hdecay ht hsmall).trans
      (by linarith)
  · exact dense_oracle_energy_moderate (by omega) hM C hβ.le hβ'
      (zero_lt_one.trans_le hK) (le_of_not_ge hsmall) hE

end DiffusionLower.CurrentManuscript
