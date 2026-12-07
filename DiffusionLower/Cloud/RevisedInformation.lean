import DiffusionLower.Cloud.RevisedPosterior
import DiffusionLower.Cloud.InformationTail

/-!
# Uniform information concentration for the genuine revised posterior

The normalizing log-density is that of the radius-sqrt(d) reference.
Only the old radius-independent potential analytic lemmas are reused.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal ContDiff
open OAI.LeanBlast.KLS

namespace DiffusionLower.Cloud.Revised
variable {m : ℕ}
open DiffusionLower.SquareRoot.ScalarConcentration

def information (m : ℕ) (t : ℝ) (x y : Euc m) : ℝ :=
  Real.log (likelihood m t x y)

/-- The observation-dependent constant in the actual information variable. -/
def informationConstant (m : ℕ) (t : ℝ) (x : Euc m) : ℝ :=
  Real.log ((2 * Real.pi * t) ^ (-(m : ℝ) / 2)) -
    ‖x‖ ^ 2 / (2 * (1 + t)) - Real.log (smoothedDensity (reference m) t x)

/-- The actual information variable is the difference of the quadratic reference
and posterior energies, plus an observation-dependent constant. -/
theorem information_eq_energies (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x y : Euc m) :
    information m t x y =
      -gaussPotential (postCenter t x) (postScale t) y + referenceEnergy y +
        informationConstant m t x := by
  have hK : 0 < (2 * Real.pi * t) ^ (-(m : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [information, likelihood, Real.log_div (gaussianKernel_pos ht _).ne'
    (referenceDensity_pos hm ht x).ne', gaussianKernel,
    Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hs := gauss_likelihood_square ht x y
  dsimp [referenceEnergy, informationConstant]
  linarith

theorem integrable_information_posterior (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) : Integrable (information m t x) (posterior m t x) := by
  rw [posterior_eq_ballCond ht hm]
  apply integrable_continuous_ballCond (postScale_pos ht)
    (show 0 < Real.sqrt (m : ℝ) from Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))) _
  exact (continuous_likelihood m t x).log (fun y => (likelihood_pos hm ht x y).ne')

theorem centered_information_eq_energies (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x y : Euc m) :
    information m t x y - ∫ z, information m t x z ∂posterior m t x =
      -(gaussPotential (postCenter t x) (postScale t) y -
          ∫ z, gaussPotential (postCenter t x) (postScale t) z ∂posterior m t x) +
        (referenceEnergy y - ∫ z, referenceEnergy z ∂posterior m t x) := by
  let := isProbabilityMeasure_posterior ht hm x
  have hV : Integrable (gaussPotential (postCenter t x) (postScale t)) (posterior m t x) := by
    rw [posterior_eq_ballCond ht hm]
    apply integrable_continuous_ballCond (postScale_pos ht)
      (show 0 < Real.sqrt (m : ℝ) from Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))) _
    exact (contDiff_gaussPotential _ _).continuous
  have hF : Integrable (referenceEnergy (m := m)) (posterior m t x) := by
    rw [posterior_eq_ballCond ht hm]
    apply integrable_continuous_ballCond (postScale_pos ht)
      (show 0 < Real.sqrt (m : ℝ) from Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))) _
    exact contDiff_referenceEnergy.continuous
  have hi : (∫ z, information m t x z ∂posterior m t x) =
      -(∫ z, gaussPotential (postCenter t x) (postScale t) z ∂posterior m t x) +
        (∫ z, referenceEnergy z ∂posterior m t x) + informationConstant m t x := by
    simp_rw [information_eq_energies hm ht x]
    have hVneg : Integrable (fun z => -gaussPotential (postCenter t x) (postScale t) z)
        (posterior m t x) := hV.neg
    have hVF : Integrable (fun z => -gaussPotential (postCenter t x) (postScale t) z +
        referenceEnergy z) (posterior m t x) := hVneg.add hF
    rw [integral_add hVF (integrable_const _), integral_add hVneg hF, integral_neg]
    simp
  rw [hi, information_eq_energies hm ht x y]
  ring

def centeredInformation (m : ℕ) (t : ℝ) (x y : Euc m) : ℝ :=
  information m t x y - ∫ z, information m t x z ∂posterior m t x

theorem continuous_centeredInformation (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    Continuous (centeredInformation m t x) :=
  ((continuous_likelihood m t x).log (fun y => (likelihood_pos hm ht x y).ne')).sub
    continuous_const

theorem integral_exp_centeredInformation (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) (θ : ℝ) :
    Integrable (fun y => Real.exp (θ * centeredInformation m t x y)) (posterior m t x) := by
  rw [posterior_eq_ballCond ht hm x]
  exact integrable_exp_mul_continuous_ballCond (postScale_pos ht)
    (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))) _
    (continuous_centeredInformation hm ht x) θ

private theorem real_le_exp_of_log_le {r b : ℝ} (h : Real.log r ≤ b) : r ≤ Real.exp b := by
  by_cases hr : 0 < r
  · rw [← Real.exp_log hr]
    exact Real.exp_le_exp.mpr h
  · exact (le_of_not_gt hr).trans (Real.exp_pos _).le

/-- Actual signed log-likelihood MGF; no factor involving the possibly
unbounded query point or the noise variance. -/
theorem exp_centeredInformation_le (hm : 1 ≤ m) {t θ : ℝ}
    (ht : 0 < t) (hθ : |θ| ≤ 1/4) (x : Euc m) :
    (∫ y, Real.exp (θ * centeredInformation m t x y) ∂posterior m t x) ≤
      Real.exp (8 * (m : ℝ) * θ^2) := by
  let p := posterior m t x
  let V := gaussPotential (postCenter t x) (postScale t)
  let F := referenceEnergy (m := m)
  let Vc := fun y => V y - ∫ z, V z ∂p
  let Fc := fun y => F y - ∫ z, F z ∂p
  let R := Real.sqrt (m : ℝ)
  have hR : 0 < R := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
  have hR2 : R^2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hp : p = ballCond (postCenter t x) (postScale t) R := posterior_eq_ballCond ht hm x
  let := isProbabilityMeasure_posterior ht hm x
  have hσ := postScale_pos ht
  have hσ1 : postScale t^2 ≤ 1 := by
    rw [postScale_sq ht]
    exact (div_le_one (by positivity : 0 < 1+t)).mpr (by linarith)
  have hcutV : |(-2:ℝ)*θ| ≤ 1/2 := by rw [abs_mul]; norm_num; linarith
  have hcutF : |(2:ℝ)*θ| ≤ 1/2 := by rw [abs_mul]; norm_num; linarith
  have hVcont : Continuous Vc :=
    (contDiff_gaussPotential _ _).continuous.sub continuous_const
  have hFcont : Continuous Fc := contDiff_referenceEnergy.continuous.sub continuous_const
  have hVi : Integrable (fun y => Real.exp (((-2:ℝ)*θ) * Vc y)) p := by
    rw [hp]
    exact integrable_exp_mul_continuous_ballCond hσ hR _ hVcont _
  have hFi : Integrable (fun y => Real.exp (((2:ℝ)*θ) * Fc y)) p := by
    rw [hp]
    exact integrable_exp_mul_continuous_ballCond hσ hR _ hFcont _
  have hV : (∫ y, Real.exp (((-2:ℝ)*θ) * Vc y) ∂p) ≤ Real.exp (8 * (m : ℝ) * θ^2) := by
    apply real_le_exp_of_log_le
    have hh := log_mgf_gaussPotential_quadratic hσ hR hcutV (postCenter t x)
    simpa only [p, hp, Vc, V, mul_pow, neg_sq] using
      hh.trans (show 2 * (m : ℝ) * ((-2:ℝ)*θ)^2 ≤ 8 * (m : ℝ)*θ^2 by ring_nf; rfl)
  have hF : (∫ y, Real.exp (((2:ℝ)*θ) * Fc y) ∂p) ≤ Real.exp (8 * (m : ℝ) * θ^2) := by
    apply real_le_exp_of_log_le
    have hh := log_mgf_referenceEnergy_ballCond hσ hR hσ1 hcutF (postCenter t x)
    have hc : R^2*((2:ℝ)*θ)^2 ≤ 8 * (m : ℝ)*θ^2 := by
      rw [hR2]
      have he : 0 ≤ (m : ℝ)*θ^2 := by positivity
      nlinarith
    simpa only [p, hp, Fc, F] using hh.trans hc
  have hpoint (y : Euc m) :
      Real.exp (θ*centeredInformation m t x y) ≤
        (1/2 : ℝ)*Real.exp (((-2:ℝ)*θ) * Vc y) +
        (1/2 : ℝ)*Real.exp (((2:ℝ)*θ) * Fc y) := by
    have he : centeredInformation m t x y = -Vc y + Fc y :=
      centered_information_eq_energies hm ht x y
    rw [he]
    let a := -θ * Vc y
    let b := θ * Fc y
    have ha : ((-2:ℝ)*θ) * Vc y = a + a := by dsimp [a]; ring
    have hb : ((2:ℝ)*θ) * Fc y = b + b := by dsimp [b]; ring
    have hab : θ * (-Vc y + Fc y) = a+b := by dsimp [a,b]; ring
    rw [ha,hb,hab,Real.exp_add,Real.exp_add,Real.exp_add]
    nlinarith [sq_nonneg (Real.exp a - Real.exp b)]
  calc
    _ ≤ ∫ y, ((1/2 : ℝ)*Real.exp (((-2:ℝ)*θ) * Vc y) +
        (1/2 : ℝ)*Real.exp (((2:ℝ)*θ) * Fc y)) ∂p :=
      integral_mono (integral_exp_centeredInformation hm ht x θ)
        ((hVi.const_mul _).add (hFi.const_mul _)) hpoint
    _ = (1/2:ℝ) * (∫ y, Real.exp (((-2:ℝ)*θ) * Vc y) ∂p) +
        (1/2:ℝ) * (∫ y, Real.exp (((2:ℝ)*θ) * Fc y) ∂p) := by
      rw [integral_add (hVi.const_mul _) (hFi.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith

/-- Uniform two-sided information tail for every positive physical variance. -/
theorem posterior_information_tail (hm : 1 ≤ m) {t v : ℝ} (ht : 0 < t)
    (hv : 0 < v) (x : Euc m) :
    (posterior m t x).real {y | v < |centeredInformation m t x y|} ≤
      2 * Real.exp (-(1/32) * min (v^2/(m : ℝ)) v) := by
  let := isProbabilityMeasure_posterior ht hm x
  let X := fun y => centeredInformation m t x y / 2
  have hExp (θ : ℝ) (_ : |θ| ≤ 1/2) :
      Integrable (fun y => Real.exp (θ * X y)) (posterior m t x) := by
    convert integral_exp_centeredInformation hm ht x (θ/2) using 1
    ext y
    congr 1
    dsimp [X]
    ring
  have hcgf (θ : ℝ) (hθ : |θ| ≤ 1/2) :
      cgf X (posterior m t x) θ ≤ 2 * (m : ℝ) * θ^2 := by
    have hθ' : |θ/2| ≤ 1/4 := by rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
    have hb := exp_centeredInformation_le hm ht hθ' x
    have hEq : (fun y => Real.exp (θ * X y)) =
        fun y => Real.exp ((θ/2)*centeredInformation m t x y) := by
      ext y
      congr 1
      dsimp [X]
      ring
    unfold cgf mgf
    rw [hEq]
    have hB : 8 * (m : ℝ) * (θ/2)^2 = 2 * (m : ℝ) * θ^2 := by ring
    rw [hB] at hb
    have hp : 0 < ∫ y, Real.exp ((θ/2)*centeredInformation m t x y) ∂posterior m t x :=
      integral_exp_pos (integral_exp_centeredInformation hm ht x (θ/2))
    exact (Real.log_le_log hp hb).trans_eq (Real.log_exp _)
  have htail := two_sided_tail_of_cgf (posterior m t x) hExp (B := 2) (m := (m : ℝ))
    (by norm_num) (by exact_mod_cast hm) hcgf (v := v/2) (by positivity)
  have heq : {y | v/2 < |X y|} = {y | v < |centeredInformation m t x y|} := by
    ext y
    change v/2 < |centeredInformation m t x y / 2| ↔
      v < |centeredInformation m t x y|
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    constructor <;> intro h <;> linarith
  rw [heq] at htail
  apply htail.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hh : min (v^2/(m : ℝ)) v / 4 ≤ min ((v/2)^2/(m : ℝ)) (v/2) := by
    apply le_min
    · linarith [min_le_left (v^2/(m : ℝ)) v,
        show (v/2)^2/(m : ℝ) = (v^2/(m : ℝ))/4 by ring]
    · linarith [min_le_right (v^2/(m : ℝ)) v]
  linarith

private theorem half_sq_le_symmetric_exp (a : ℝ) :
    a^2/2 ≤ Real.exp a + Real.exp (-a) := by
  by_cases ha : 0 ≤ a
  · linarith [Real.quadratic_le_exp_of_nonneg ha, Real.add_one_le_exp (-a)]
  · have han : 0 ≤ -a := by linarith
    linarith [Real.quadratic_le_exp_of_nonneg han, Real.add_one_le_exp a, neg_sq a]

/-- Consequence required by the actual dense-codebook removal estimate, for
the same revised posterior and log weight (not the older public ball). -/
theorem variance_information_le (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    ProbabilityTheory.variance (information m t x) (posterior m t x) ≤
      (64 * Real.exp (1/2)) * (m : ℝ) := by
  let p := posterior m t x
  let θ := (4 * Real.sqrt (m : ℝ))⁻¹
  let X := centeredInformation m t x
  let := isProbabilityMeasure_posterior ht hm x
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm0
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ : |θ| ≤ 1/4 := by
    rw [abs_of_nonneg hθ0.le]
    dsimp [θ]
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by nlinarith [Real.one_le_sqrt.mpr hm1])
  have hθ' : |-θ| ≤ 1/4 := by simpa only [abs_neg] using hθ
  have hnorm : θ^2 * (m : ℝ) = (1:ℝ)/16 := by
    dsimp [θ]
    rw [inv_pow, mul_pow, Real.sq_sqrt hm0.le]
    field_simp
    norm_num
  have hex : 8 * (m : ℝ) * θ^2 = (1 : ℝ)/2 := by linarith
  have hex' : 8 * (m : ℝ) * (-θ)^2 = (1 : ℝ)/2 := by simpa only [neg_sq] using hex
  have h₁ := exp_centeredInformation_le hm ht hθ x
  have h₂ := exp_centeredInformation_le hm ht hθ' x
  rw [hex] at h₁
  rw [hex'] at h₂
  have hiX : Integrable (fun y => X y^2) p := by
    rw [show p = ballCond (postCenter t x) (postScale t) (Real.sqrt m) from posterior_eq_ballCond ht hm x]
    exact integrable_continuous_ballCond (postScale_pos ht) hr _
      ((continuous_centeredInformation hm ht x).pow 2)
  have h₃ : (θ^2/2) * (∫ y, X y^2 ∂p) ≤ 2*Real.exp (1/2) := by
    calc
      _ = ∫ y, (θ^2/2) * (X y^2) ∂p := (integral_const_mul _ _).symm
      _ ≤ ∫ y, Real.exp (θ*X y) + Real.exp ((-θ)*X y) ∂p :=
        integral_mono (hiX.const_mul _)
          ((integral_exp_centeredInformation hm ht x θ).add
            (integral_exp_centeredInformation hm ht x (-θ))) (fun y => by
              have h := half_sq_le_symmetric_exp (θ*X y)
              convert h using 1 <;> ring)
      _ = (∫ y, Real.exp (θ*X y) ∂p) + (∫ y, Real.exp ((-θ)*X y) ∂p) :=
        integral_add (integral_exp_centeredInformation hm ht x θ)
          (integral_exp_centeredInformation hm ht x (-θ))
      _ ≤ _ := by linarith
  have hmI : AEMeasurable (information m t x) (posterior m t x) :=
    ((continuous_likelihood m t x).log (fun y => (likelihood_pos hm ht x y).ne')).aemeasurable
  rw [ProbabilityTheory.variance_eq_integral hmI]
  change (∫ y, X y^2 ∂p) ≤ _
  apply le_of_mul_le_mul_left ?_ (by positivity : 0 < θ^2/2)
  calc
    _ ≤ 2*Real.exp (1/2) := h₃
    _ = (θ^2/2)*((64*Real.exp (1/2))*(m:ℝ)) := by
      rw [show (θ^2/2)*((64*Real.exp (1/2))*(m:ℝ)) =
        32*Real.exp (1/2)*(θ^2 * (m:ℝ)) by ring,hnorm]
      ring

end DiffusionLower.Cloud.Revised
