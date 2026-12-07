import SqrtDiffusion.Posterior.TiltConditioningRadiusChoices

/-! Scalar envelopes for the independently proved actual conditioning errors. -/
noncomputable section
namespace SqrtDiffusion.Posterior

def conditioningTailFactor (c K R : ℝ) : ℝ := Real.exp (K - c * R ^ 2 / 2)
def conditioningCovarianceError (c K R : ℝ) : ℝ := (14 * K / c) * conditioningTailFactor c K R
def conditioningInversePartitionEnvelope (c K a : ℝ) : ℝ := Real.exp (2 * a * K / c)
def conditioningGaussianTailEnvelope (c K R a p b : ℝ) : ℝ :=
  Real.exp (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * b / c)
/-- This constant is chosen before the moment, precision and radius data. -/
def conditioningRawEnvelopeConstant (c : ℝ) : ℝ :=
  Real.exp (2 / c) * (Real.sqrt (2 / c) + 100 / c + 10 / Real.sqrt c + 30)

/-- One scalar envelope includes all three normalized tail prefactors and the
conditional linearization, covariance, trace and even-mean corrections. -/
def conditioningRawErrorSum (c K R a p b : ℝ) : ℝ :=
  conditioningInversePartitionEnvelope c K a *
    ((Real.sqrt (2 * p / c) + R + 4 * p / c + R ^ 2) * conditioningGaussianTailEnvelope c K R a p b +
      (2 * p / Real.sqrt c + 16 * R * Real.sqrt p) * conditioningGaussianTailEnvelope c K R a (2 * p) b) +
    5 * conditioningCovarianceError c K R + 2 * conditioningTailFactor c K R / Real.sqrt c +
      4 * conditioningTailFactor c K R / c

theorem conditioningRawEnvelopeConstant_pos {c : ℝ} (hc : 0 < c) :
    0 < conditioningRawEnvelopeConstant c := by unfold conditioningRawEnvelopeConstant; positivity

/-- The doubled moment order and anchor exponent cost only a fixed exponential factor. -/
theorem conditioning_inverse_times_tail_le {c K R a p b : ℝ} (hc : 0 < c)
    (_hK : 1 ≤ K) (hKR : K ≤ R ^ 2) (hR : 1 ≤ R) (hp : 2 ≤ p)
    (ha : 0 < a) (haone : a ≤ 1) (hb : 0 ≤ b) (hbR : b ≤ R ^ 2)
    (hprec : a * p * R ^ 2 ≤ 1 / 32) :
    conditioningInversePartitionEnvelope c K a * conditioningGaussianTailEnvelope c K R a (2 * p) b ≤
      Real.exp (2 / c) * conditioningTailFactor c K R := by
  have hp₀ : 0 ≤ p := by linarith
  have haK := mul_le_mul_of_nonneg_left hKR ha.le
  have hapb := mul_le_mul_of_nonneg_left hbR (show 0 ≤ a * p by positivity)
  have hapb₀ : 0 ≤ a * p * b := by positivity
  have haa := mul_le_mul_of_nonneg_right haone hapb₀
  have hax : a * R ^ 2 ≤ a * p * R ^ 2 := by
    have h := mul_nonneg (show 0 ≤ a * R ^ 2 by positivity) (show 0 ≤ p - 1 by linarith)
    nlinarith
  have hbudget : 2 * a * K + 4 * a ^ 2 * p * b ≤ 2 := by nlinarith
  unfold conditioningInversePartitionEnvelope conditioningGaussianTailEnvelope conditioningTailFactor
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_monotone
  have hdiv := (div_le_div_of_nonneg_right hbudget hc.le)
  convert (add_le_add_left hdiv (K - c * R ^ 2 / 2)) using 1
  ring

theorem conditioningGaussianTailEnvelope_mono_order {c K R a p b : ℝ}
    (hc : 0 < c) (hp : 0 ≤ p) (hb : 0 ≤ b) :
    conditioningGaussianTailEnvelope c K R a p b ≤ conditioningGaussianTailEnvelope c K R a (2 * p) b := by
  unfold conditioningGaussianTailEnvelope
  apply Real.exp_monotone
  have h := mul_nonneg (show 0 ≤ 2 * a ^ 2 / c by positivity) (mul_nonneg hp hb)
  convert (add_le_add_left h (K - c * R ^ 2 / 2 + 2 * a ^ 2 * p * b / c)) using 1 <;> ring

/-- All three tail prefactors are bounded without any dimension-dependent Gaussian norm. -/
theorem conditioning_tail_prefactors_le {c R p : ℝ} (hc : 0 < c) (hR : 1 ≤ R)
    (hp : 2 ≤ p) (hpR : p ≤ R ^ 2) :
    Real.sqrt (2 * p / c) + R + 4 * p / c + R ^ 2 +
      2 * p / Real.sqrt c + 16 * R * Real.sqrt p ≤
      (Real.sqrt (2 / c) + 4 / c + 2 / Real.sqrt c + 18) * (1 + R ^ 2) ^ 2 := by
  have hR₀ : 0 ≤ R := by linarith
  have hp₀ : 0 ≤ p := by linarith
  have hs : Real.sqrt p ≤ R := (Real.sqrt_le_left hR₀).2 hpR
  have hs' : Real.sqrt (2 * p / c) ≤ Real.sqrt (2 / c) * R := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / c)]
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpR (by norm_num : (0 : ℝ) ≤ 2)) hc.le
    convert h using 1
    ring
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hq : R ^ 2 ≤ (1 + R ^ 2) ^ 2 := by nlinarith [sq_nonneg (R ^ 2)]
  have hvr := mul_le_mul_of_nonneg_left hR2 (Real.sqrt_nonneg (2 / c))
  have hres := mul_le_mul_of_nonneg_left hpR (show 0 ≤ 4 / c by positivity)
  have hgp := mul_le_mul_of_nonneg_left hpR (show 0 ≤ 2 / Real.sqrt c by positivity)
  have hgs := mul_le_mul_of_nonneg_left hs (show 0 ≤ 16 * R by positivity)
  have hco := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ Real.sqrt (2 / c) + 4 / c + 2 / Real.sqrt c + 18 by positivity)
  ring_nf at hs' hvr hres hgp hgs hco ⊢
  nlinarith only [hs', hR2, hvr, hres, hgp, hgs, hco]

/-- The conditional linear correction's actual scalar precision leaves at most four eta. -/
theorem conditioning_linear_extra_le {c K R a p : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hR : 1 ≤ R) (hp : 2 ≤ p) (ha : 0 < a)
    (hprec : a * p * R ^ 2 ≤ 1 / 32) :
    72 * a * p * R * conditioningCovarianceError c K R +
      2 * conditioningTailFactor c K R / Real.sqrt c +
      Real.sqrt (a * (p - 1)) * conditioningCovarianceError c K R ≤
    4 * conditioningCovarianceError c K R + 2 * conditioningTailFactor c K R / Real.sqrt c := by
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hapR := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ a * p by positivity)
  have hap : a * p ≤ a * p * R ^ 2 := by
    have h := mul_nonneg (show 0 ≤ a * p by positivity) (show 0 ≤ R ^ 2 - 1 by nlinarith)
    nlinarith
  have hs : Real.sqrt (a * (p - 1)) ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
  have hη : 0 ≤ conditioningCovarianceError c K R := by
    unfold conditioningCovarianceError conditioningTailFactor
    positivity
  have h1 := mul_le_mul_of_nonneg_right hapR hη
  have h2 := mul_le_mul_of_nonneg_right hs hη
  have h3 := mul_le_mul_of_nonneg_right hprec hη
  nlinarith

/-- Every term in the scalar raw-error ledger is absorbed by one fixed common envelope. -/
theorem conditioningRawErrorSum_le {c K R a p b : ℝ} (hc : 0 < c)
    (hK : 1 ≤ K) (hKR : K ≤ R ^ 2) (hR : 1 ≤ R) (hp : 2 ≤ p) (hpR : p ≤ R ^ 2)
    (ha : 0 < a) (haone : a ≤ 1) (hb : 0 ≤ b) (hbR : b ≤ R ^ 2)
    (hprec : a * p * R ^ 2 ≤ 1 / 32) :
    conditioningRawErrorSum c K R a p b ≤
      conditioningRawEnvelopeConstant c * (1 + R ^ 2) ^ 2 * conditioningTailFactor c K R := by
  let E := conditioningTailFactor c K R
  let F := Real.exp (2 / c)
  let S := (1 + R ^ 2) ^ 2
  let Q := Real.sqrt (2 / c) + 4 / c + 2 / Real.sqrt c + 18
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hF : 1 ≤ F := Real.one_le_exp_iff.mpr (by positivity)
  have hS : R ^ 2 ≤ S := by dsimp [S]; nlinarith [sq_nonneg (R ^ 2)]
  have hJ : 0 ≤ conditioningInversePartitionEnvelope c K a := Real.exp_nonneg _
  have hb2 := conditioning_inverse_times_tail_le hc hK hKR hR hp ha haone hb hbR hprec
  have hb1 : conditioningInversePartitionEnvelope c K a * conditioningGaussianTailEnvelope c K R a p b ≤ F * E :=
    (mul_le_mul_of_nonneg_left (conditioningGaussianTailEnvelope_mono_order hc (by linarith) hb) hJ).trans hb2
  let V := Real.sqrt (2 * p / c) + R + 4 * p / c + R ^ 2
  let G := 2 * p / Real.sqrt c + 16 * R * Real.sqrt p
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have htail : conditioningInversePartitionEnvelope c K a *
      (V * conditioningGaussianTailEnvelope c K R a p b + G * conditioningGaussianTailEnvelope c K R a (2 * p) b) ≤
      F * Q * S * E := by
    have hv := mul_le_mul_of_nonneg_left hb1 hV
    have hg := mul_le_mul_of_nonneg_left hb2 hG
    have hq := mul_le_mul_of_nonneg_right (conditioning_tail_prefactors_le hc hR hp hpR) (show 0 ≤ F * E by positivity)
    dsimp [V, G, Q, S, F, E] at *
    nlinarith
  have hη : conditioningCovarianceError c K R ≤ (14 / c) * S * E := by
    unfold conditioningCovarianceError
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKR.trans hS) (show 0 ≤ 14 / c by positivity)) hE
    convert h using 1
    ring
  have h1S : 1 ≤ S := by dsimp [S]; nlinarith [sq_nonneg (R ^ 2)]
  have hrec := mul_le_mul_of_nonneg_right h1S (show 0 ≤ 2 * E / Real.sqrt c by positivity)
  have hr := mul_le_mul_of_nonneg_right h1S (show 0 ≤ 4 * E / c by positivity)
  have hrest : 5 * conditioningCovarianceError c K R + 2 * E / Real.sqrt c + 4 * E / c ≤
      (74 / c + 2 / Real.sqrt c) * S * E := by
    ring_nf at hη hrec hr ⊢
    nlinarith only [hη, hrec, hr]
  have hrestF := mul_le_mul_of_nonneg_right hF (show 0 ≤ (74 / c + 2 / Real.sqrt c) * S * E by positivity)
  have hcoeff : F * Q + F * (74 / c + 2 / Real.sqrt c) ≤ conditioningRawEnvelopeConstant c := by
    unfold conditioningRawEnvelopeConstant
    dsimp [F, Q]
    have hh : 0 ≤ Real.exp (2 / c) * (22 / c + 6 / Real.sqrt c + 12) := by positivity
    ring_nf at hh ⊢
    linarith only [hh]
  have hfinal := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ S * E by positivity)
  unfold conditioningRawErrorSum
  change _ ≤ conditioningRawEnvelopeConstant c * S * E
  dsimp [V, G] at htail
  change _ + 5 * conditioningCovarianceError c K R + 2 * E / Real.sqrt c + 4 * E / c ≤ _
  ring_nf at htail hrest hrestF hfinal ⊢
  linarith only [htail, hrest, hrestF, hfinal]

/-- Actual bounded-projection scalar prefactors at order 2p reduce to the common support envelope. -/
theorem conditioning_bounded_projection_prefactor_le {R a p m b : ℝ}
    (hR : 1 ≤ R) (hp : 2 ≤ p) (ha : 0 < a) (hm : m ≤ R) (hb : b ≤ 2 * R)
    (hprec : a * p * R ^ 2 ≤ 1 / 32) :
    Real.sqrt (4 * p) * m + 2 * R * Real.sqrt (4 * p) *
      Real.exp (8 * a * p * R ^ 2 + 2 * a * R * b) ≤ 16 * R * Real.sqrt p := by
  have hR₀ : 0 ≤ R := by linarith
  have hab := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * a * R by positivity)
  have hap : 2 * a * R ^ 2 ≤ a * p * R ^ 2 := by
    have h := mul_nonneg (show 0 ≤ a * R ^ 2 by positivity) (show 0 ≤ p - 2 by linarith)
    nlinarith
  have hx : 8 * a * p * R ^ 2 + 2 * a * R * b ≤ 1 := by nlinarith
  have he : Real.exp (8 * a * p * R ^ 2 + 2 * a * R * b) ≤ 3 :=
    (Real.exp_monotone hx).trans Real.exp_one_lt_three.le
  have hs : Real.sqrt (4 * p) = 2 * Real.sqrt p := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show Real.sqrt 4 = 2 by
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  have hm' := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg (4 * p))
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * R * Real.sqrt (4 * p) by positivity)
  rw [hs] at hm' he' ⊢
  nlinarith only [hm', he', mul_nonneg hR₀ (Real.sqrt_nonneg p)]

end SqrtDiffusion.Posterior
