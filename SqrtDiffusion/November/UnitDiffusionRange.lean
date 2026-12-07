import SqrtDiffusion.November.CovarianceContraction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Set Real

namespace SqrtDiffusion.November

/-- Exact tilted-generator line of the occupation appendix retains both
dissipations throughout the closed unit interval. The last mixed moment is
bounded by the tilted expectation of Θ. -/
theorem occupation_generator_split {η k ε J F H Htilt mix Θ gen : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hk : 1 ≤ k) (hε : ε ≤ 1)
    (hJ : 0 ≤ J) (hH : 0 ≤ H) (hT : 0 ≤ Htilt) (hmix : mix ≤ Θ)
    (hid : gen = -(1-η)*J-η*F^2-(1-η)*(k-1)*H-η*k*(1-ε)*Htilt+k*mix) :
    (η ≤ 1/2 → gen ≤ -(1/2)*J+k*Θ) ∧
      (1/2 ≤ η → gen ≤ -(1/2)*F^2+k*Θ) := by
  have hkn : 0 ≤ k := by linarith
  have HD : gen ≤ -(1-η)*J-η*F^2+k*Θ := by
    rw [hid]
    linarith [mul_le_mul_of_nonneg_left hmix hkn,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hη1) (sub_nonneg.mpr hk)) hH,
      mul_nonneg (mul_nonneg (mul_nonneg hη hkn) (sub_nonneg.mpr hε)) hT]
  constructor
  · intro h
    nlinarith [mul_nonneg (by linarith : 0 ≤ (1-η)-1/2) hJ, mul_nonneg hη (sq_nonneg F)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr hη1) hJ,
      mul_nonneg (sub_nonneg.mpr h) (sq_nonneg F)]

/-- The mixed posterior integrand is bounded by Θ for η up to and including one. -/
theorem tilted_mixed_term_le {η a b : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    a-(1-η)*b ≤ a+|b| := by
  nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs b) (sub_nonneg.mpr hη1),
    mul_nonneg hη (abs_nonneg b)]

/-- Weighted finite-variation part of Itô's formula. On the large diffusion
branch its generator loss absorbs the cross term directly, without a Stein
estimate or a reverse covector. -/
theorem large_diffusion_weighted_drift {w slope rate V H F gen k Θ : ℝ}
    (hw : 0 ≤ w) (hs : 0 ≤ slope) (hs' : slope ≤ rate*w)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hV : V ≤ H/2)
    (hgen : gen ≤ -(1/2)*F^2+k*Θ) :
    w*gen+V*slope*F ≤ -(3/8)*w*F^2+k*(w*Θ)+rate^2*(w*H^2) := by
  have young : rate*H*F/2 ≤ F^2/8+rate^2*H^2 := by nlinarith [sq_nonneg (F-2*rate*H),sq_nonneg (rate*H)]
  nlinarith only [mul_le_mul_of_nonneg_left hgen hw, mul_le_mul_of_nonneg_left young hw,
    mul_le_mul_of_nonneg_right hV (mul_nonneg hs hF),
    mul_le_mul_of_nonneg_right hs' (mul_nonneg (div_nonneg hH (by norm_num : (0:ℝ) ≤ 2)) hF)]

/-- At η=1 the guide multiplies only the cached posterior mean, and its
explicit Gaussian mean obeys the posterior observation identity. -/
theorem unit_cache_reference {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (z cache : E) :
    exp τ • (exp (-τ) • z + (exp τ-exp (-τ)) • cache) =
      z + (exp (2*τ)-1) • cache := by
  rw [smul_add,smul_smul,smul_smul,←exp_add,add_neg_cancel,exp_zero,one_smul]
  congr 1
  rw [mul_sub,←exp_add,←exp_add,add_neg_cancel,exp_zero,two_mul]

/-- The guide coefficients retain uniform absolute constants, including the
endpoint and the case η=0. -/
theorem guide_unit_coefficients {η τ : ℝ} (hη : 0 ≤ η) (h1 : η ≤ 1)
    (ht : 0 ≤ τ) (ht1 : τ ≤ 1) :
    0 ≤ (1-η)*exp (-(η*τ)) ∧ (1-η)*exp (-(η*τ)) ≤ 1 ∧
    0 ≤ (1+η)*exp (η*τ)-(1-η)*exp (-(η*τ)) ∧
    (1+η)*exp (η*τ)-(1-η)*exp (-(η*τ)) ≤ (2*exp 1+2)*η := by
  let x := η*τ
  have hx : 0 ≤ x := mul_nonneg hη ht
  have hxe : x ≤ η := by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left ht1 hη]
  have hneg : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hplus : 1 ≤ exp x := one_le_exp_iff.mpr hx
  have sub : 1-exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have up : exp x-1 ≤ exp 1*x := by
    have eq : exp x-1 = exp x*(1-exp (-x)) := by rw [mul_sub,mul_one,←exp_add,add_neg_cancel,exp_zero]
    rw [eq]
    exact (mul_le_mul_of_nonneg_left sub (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hxe.trans h1)) hx)
  change 0 ≤ (1-η)*exp (-x) ∧ _ ∧ _ ∧ _
  have d := mul_le_mul_of_nonneg_left hneg (sub_nonneg.mpr h1)
  have p := mul_le_mul_of_nonneg_left hplus (by linarith : 0 ≤ 1+η)
  refine ⟨mul_nonneg (sub_nonneg.mpr h1) (exp_pos _).le,by linarith,by linarith,?_⟩
  change (1+η)*exp x-(1-η)*exp (-x) ≤ _
  nlinarith only [up,sub,mul_le_mul_of_nonneg_left hxe (exp_pos 1).le,
    hxe,mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hxe.trans h1)) hη,
    mul_le_mul_of_nonneg_left hneg hη]

/-- Uniform precision of the reference Gaussian observation. Thus a scheduled
small bound on p η h R² controls the actual (exp(2ητ)-1) p R². -/
theorem gaussian_tilt_precision_unit {η τ h : ℝ} (hη : 0 ≤ η) (h1 : η ≤ 1)
    (ht : 0 ≤ τ) (htt : τ ≤ h) (hh : h ≤ 1) :
    exp (2*η*τ)-1 ≤ 2*exp 2*η*h := by
  let x := 2*η*τ
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 2 := by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left (htt.trans hh) hη]
  have sub : 1-exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have eq : exp x-1 = exp x*(1-exp (-x)) := by rw [mul_sub,mul_one,←exp_add,add_neg_cancel,exp_zero]
  change exp x-1 ≤ _
  rw [eq]
  have H := (mul_le_mul_of_nonneg_left sub (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx') hx)
  refine H.trans ?_
  dsimp [x]
  nlinarith only [mul_le_mul_of_nonneg_left htt (mul_nonneg (exp_pos 2).le hη)]

/-- At η=1, D≥1 implies max{ηD,√D}=D. Even allowing the rounding of
Ngrid=ceil(U D/(4σ)), no full positive dyadic level can fit the coarse bound. -/
theorem unit_grid_only_fine {U D σ : ℝ} (hU : 0 < U) (hD : 0 < D) (hσ : 0 < σ)
    (hbig : 1 ≤ U*D/(4*σ)) (j : ℕ) :
    let hf := U/(⌈U*D/(4*σ)⌉₊ : ℝ)
    (2:ℝ)^j*hf ≤ 4*σ/D → j = 0 := by
  intro hf hj
  let X := U*D/(4*σ)
  let n : ℝ := ⌈X⌉₊
  have hX : 0 < X := by dsimp [X]; positivity
  have hn : 0 < n := lt_of_lt_of_le hX (Nat.le_ceil X)
  have up : n < 2*X := by
    have H := Nat.ceil_lt_add_one hX.le
    change 1 ≤ X at hbig
    dsimp [n]; linarith
  have bound : 4*σ/D < 2*hf := by
    change 4*σ/D < 2*(U/n)
    rw [show 2*(U/n) = (2*U)/n by ring, div_lt_div_iff₀ hD hn]
    dsimp [X] at up
    have H := mul_lt_mul_of_pos_right up (show 0 < 4*σ by positivity)
    field_simp at H
    nlinarith
  by_contra! h
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr h
  have two : (2:ℝ) ≤ 2^j := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj1)
  have hf0 : 0 ≤ hf := div_nonneg hU.le hn.le
  linarith [mul_le_mul_of_nonneg_right two hf0]

/-- The exact pointwise residual at η=1 depends on tilted mean and cache
error only, for any displacement velocity at the initial node. -/
theorem unit_cache_drift_residual {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (m cache offset tilt : E) (hm : m = exp τ • (cache+offset+tilt)) :
    (2:ℝ) • m - (2*exp τ) • cache = (2*exp τ) • (offset+tilt) := by
  rw [hm,smul_smul,add_assoc,smul_add]
  abel

end SqrtDiffusion.November
