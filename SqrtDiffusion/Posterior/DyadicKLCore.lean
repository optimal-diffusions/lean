import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.InformationTheory.KullbackLeibler.Basic
import SqrtDiffusion.Posterior.GaussianTiltQuotient

/-!
# Abstract core of the dyadic forward KL certificate

Measure-theoretic and real-analytic ingredients of manuscript `lem:dyadic-kl-certificate`
that do not mention posteriors:

* `toReal_klDiv_tilted`: `KL(μ ‖ μ.tilted f) = log ∫ e^f dμ - ∫ f dμ`;
* `klTilted_sub_ge`, `klTilted_sub_le`: two-point convexity of the log-partition function without
  differentiation (Jensen for `log E e^{f'-f}` under the two tilts);
* elementary properties of the nodes, the weights, and the Lipschitz bound for `γ`.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal

namespace SqrtDiffusion.Posterior

section Tilt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The real KL divergence from `μ` to its exponential tilt. -/
theorem toReal_klDiv_tilted (f : Ω → ℝ) (hfμ : Integrable f μ)
    (hf : Integrable (fun ω => Real.exp (f ω)) μ) :
    (klDiv μ (μ.tilted f)).toReal = Real.log (∫ ω, Real.exp (f ω) ∂μ) - ∫ ω, f ω ∂μ := by
  have hac : μ ≪ μ.tilted f := absolutelyContinuous_tilted hf
  have hllr : Integrable (llr μ (μ.tilted f)) μ := by
    refine integrable_llr_tilted_right (μ := μ) (ν := μ) (f := f) (Measure.AbsolutelyContinuous.refl _)
      hfμ ?_ hf
    exact (integrable_const (0 : ℝ)).congr (llr_self μ).symm
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hf
  rw [toReal_klDiv hac hllr]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [integral_llr_tilted_right (μ := μ) (ν := μ) (f := f) (Measure.AbsolutelyContinuous.refl _)
    hfμ hf ((integrable_const (0 : ℝ)).congr (llr_self μ).symm)]
  rw [integral_congr_ae (llr_self μ)]
  simp only [Pi.zero_apply, integral_zero]
  ring

omit [IsProbabilityMeasure μ] in
/-- Integrability of an exponential under a tilt, from the tilted exponent. -/
theorem integrable_exp_sub_tilted {f f' : Ω → ℝ} (hf : Integrable (fun ω => Real.exp (f ω)) μ)
    (hf' : Integrable (fun ω => Real.exp (f' ω)) μ) :
    Integrable (fun ω => Real.exp (f' ω - f ω)) (μ.tilted f) := by
  rw [integrable_tilted_iff hf]
  refine hf'.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Jensen: the increment of the log-partition function dominates the mean increment under the
first tilt. -/
theorem logPartition_sub_ge {f f' : Ω → ℝ}
    (hf : Integrable (fun ω => Real.exp (f ω)) μ)
    (hf' : Integrable (fun ω => Real.exp (f' ω)) μ)
    (hd : Integrable (fun ω => f' ω - f ω) (μ.tilted f)) :
    ∫ ω, (f' ω - f ω) ∂(μ.tilted f) ≤
      Real.log (∫ ω, Real.exp (f' ω) ∂μ) - Real.log (∫ ω, Real.exp (f ω) ∂μ) := by
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hf
  have hexp := integrable_exp_sub_tilted hf hf'
  have hJ := exp_integral_le_integral_exp_real (μ := μ.tilted f) _ hd hexp
  have hZ : ∫ ω, Real.exp (f' ω - f ω) ∂(μ.tilted f) =
      (∫ ω, Real.exp (f' ω) ∂μ) / ∫ ω, Real.exp (f ω) ∂μ := by
    rw [integral_exp_tilted]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]
    congr 1
    ring
  rw [hZ] at hJ
  have hZf : 0 < ∫ ω, Real.exp (f ω) ∂μ := integral_exp_pos hf
  have hZf' : 0 < ∫ ω, Real.exp (f' ω) ∂μ := integral_exp_pos hf'
  have := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp, Real.log_div hZf'.ne' hZf.ne'] at this
  exact this

/-- Two-point convexity, lower bound: for `K(f)=KL(μ‖μ.tilted f)`. -/
theorem klTilted_sub_ge {f f' : Ω → ℝ}
    (hfμ : Integrable f μ) (hf'μ : Integrable f' μ)
    (hf : Integrable (fun ω => Real.exp (f ω)) μ)
    (hf' : Integrable (fun ω => Real.exp (f' ω)) μ)
    (hd : Integrable (fun ω => f' ω - f ω) (μ.tilted f)) :
    ∫ ω, (f' ω - f ω) ∂(μ.tilted f) - ∫ ω, (f' ω - f ω) ∂μ ≤
      (klDiv μ (μ.tilted f')).toReal - (klDiv μ (μ.tilted f)).toReal := by
  rw [toReal_klDiv_tilted f' hf'μ hf', toReal_klDiv_tilted f hfμ hf,
    integral_sub hf'μ hfμ]
  have := logPartition_sub_ge hf hf' hd
  linarith

/-- Two-point convexity, upper bound. -/
theorem klTilted_sub_le {f f' : Ω → ℝ}
    (hfμ : Integrable f μ) (hf'μ : Integrable f' μ)
    (hf : Integrable (fun ω => Real.exp (f ω)) μ)
    (hf' : Integrable (fun ω => Real.exp (f' ω)) μ)
    (hd : Integrable (fun ω => f' ω - f ω) (μ.tilted f')) :
    (klDiv μ (μ.tilted f')).toReal - (klDiv μ (μ.tilted f)).toReal ≤
      ∫ ω, (f' ω - f ω) ∂(μ.tilted f') - ∫ ω, (f' ω - f ω) ∂μ := by
  rw [toReal_klDiv_tilted f' hf'μ hf', toReal_klDiv_tilted f hfμ hf,
    integral_sub hf'μ hfμ]
  have hd' : Integrable (fun ω => f ω - f' ω) (μ.tilted f') := by
    exact hd.neg.congr (Filter.Eventually.of_forall fun ω => by simp)
  have := logPartition_sub_ge hf' hf hd'
  have hneg : ∫ ω, (f ω - f' ω) ∂(μ.tilted f') = -∫ ω, (f' ω - f ω) ∂(μ.tilted f') := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp
  rw [hneg] at this
  linarith

end Tilt


/-! ### The dyadic nodes -/

/-- The quadrature parameters `θ_j = 1 - 2^{-j}` (`0 ≤ j ≤ J`) and `θ_{J+1} = 1`
(`eq:kl-quadrature-nodes`). -/
def klNode (J j : ℕ) : ℝ := if j ≤ J then 1 - (1 / 2 : ℝ) ^ j else 1

/-- The width of the `i`-th interval, `w_{i+1} = θ_{i+1} - θ_i` (`2^{-(i+1)}` for `i < J`, and `2^{-J}`
for `i = J`). -/
def klWidth (J i : ℕ) : ℝ := klNode J (i + 1) - klNode J i

theorem klNode_zero (J : ℕ) : klNode J 0 = 0 := by simp [klNode]

theorem klNode_succ_self (J : ℕ) : klNode J (J + 1) = 1 := by simp [klNode]

theorem klWidth_of_lt {J i : ℕ} (h : i < J) : klWidth J i = (1 / 2 : ℝ) ^ (i + 1) := by
  have h1 : i + 1 ≤ J := h
  have h2 : i ≤ J := by omega
  unfold klWidth klNode
  simp only [h1, h2, ite_true]
  ring

theorem klWidth_self (J : ℕ) : klWidth J J = (1 / 2 : ℝ) ^ J := by
  have h1 : ¬ J + 1 ≤ J := by omega
  unfold klWidth klNode
  simp only [h1, le_refl, ite_true, ite_false]
  ring

theorem klWidth_nonneg (J i : ℕ) : 0 ≤ klWidth J i := by
  by_cases h : i < J
  · rw [klWidth_of_lt h]; positivity
  · have : i = J ∨ J < i := by omega
    rcases this with rfl | h2
    · rw [klWidth_self]; positivity
    · have h1 : ¬ i + 1 ≤ J := by omega
      have h3 : ¬ i ≤ J := by omega
      unfold klWidth klNode
      simp only [h1, h3, ite_false]
      simp

theorem sum_klWidth (J : ℕ) : ∑ i ∈ Finset.range (J + 1), klWidth J i = 1 := by
  unfold klWidth
  rw [Finset.sum_range_sub (fun i => klNode J i), klNode_succ_self, klNode_zero]
  simp

theorem klNode_mem_Icc (J j : ℕ) : klNode J j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold klNode
  split_ifs
  · constructor
    · have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · have : (0 : ℝ) < (1 / 2) ^ j := by positivity
      linarith
  · exact ⟨zero_le_one, le_rfl⟩

/-! ### The abstract dyadic summation -/

/-- **Dyadic summation, lower bound for the quadrature.** Sequences `φ` (relative entropies), `g`
(the means of `Φ` at the nodes) and errors `ε` obeying the upper interval inequalities of
`lem:dyadic-kl-certificate` give `φ_{J+1} - φ_0 ≤ S + ∑ ε`, where `S = ∑ w_j g_j`. -/
theorem dyadic_sum_ge {J : ℕ} (φ g ε : ℕ → ℝ)
    (hU : ∀ i, i ≤ J → φ (i + 1) - φ i ≤ klWidth J i * g (i + 1) + ε i) :
    φ (J + 1) - φ 0 ≤ ∑ i ∈ Finset.range (J + 1), klWidth J i * g (i + 1) +
      ∑ i ∈ Finset.range (J + 1), ε i := by
  have h := Finset.sum_le_sum (s := Finset.range (J + 1))
    (fun i hi => hU i (by simpa [Nat.lt_succ_iff] using hi))
  rw [Finset.sum_range_sub φ, Finset.sum_add_distrib] at h
  exact h

/-- **Dyadic summation, upper bound for the quadrature** (`J = J' + 1`). The lower interval
inequalities give `S ≤ φ_{J+1} + φ_J - 2φ_1 + w_{J+1} g_{J+1} + 2∑ ε`. -/
theorem dyadic_sum_le {J' : ℕ} (φ g ε : ℕ → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hL : ∀ j, 1 ≤ j → j ≤ J' + 1 →
      klWidth (J' + 1) j * g j ≤ φ (j + 1) - φ j + ε j) :
    ∑ i ∈ Finset.range (J' + 2), klWidth (J' + 1) i * g (i + 1) ≤
      φ (J' + 2) + φ (J' + 1) - 2 * φ 1 + klWidth (J' + 1) (J' + 1) * g (J' + 2) +
        2 * ∑ i ∈ Finset.range (J' + 2), ε i := by
  have hdy : ∀ i, i < J' → klWidth (J' + 1) i * g (i + 1) =
      2 * (klWidth (J' + 1) (i + 1) * g (i + 1)) := by
    intro i hi
    rw [klWidth_of_lt (by omega : i < J' + 1), klWidth_of_lt (by omega : i + 1 < J' + 1)]
    ring
  have hlast : klWidth (J' + 1) J' = klWidth (J' + 1) (J' + 1) := by
    rw [klWidth_of_lt (by omega : J' < J' + 1), klWidth_self]
  have hmid : ∑ i ∈ Finset.range J', klWidth (J' + 1) i * g (i + 1) ≤
      2 * (φ (J' + 1) - φ 1) + 2 * ∑ i ∈ Finset.range J', ε (i + 1) := by
    calc ∑ i ∈ Finset.range J', klWidth (J' + 1) i * g (i + 1)
        = ∑ i ∈ Finset.range J', 2 * (klWidth (J' + 1) (i + 1) * g (i + 1)) :=
          Finset.sum_congr rfl fun i hi => hdy i (Finset.mem_range.mp hi)
      _ ≤ ∑ i ∈ Finset.range J', 2 * (φ (i + 2) - φ (i + 1) + ε (i + 1)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have := hL (i + 1) (by omega) (by omega)
          linarith
      _ = 2 * (φ (J' + 1) - φ 1) + 2 * ∑ i ∈ Finset.range J', ε (i + 1) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_range_sub (fun i => φ (i + 1)) J']
          ring
  have hJterm := hL (J' + 1) (by omega) le_rfl
  have hε0 : ∑ i ∈ Finset.range (J' + 2), ε i =
      ε 0 + (∑ i ∈ Finset.range J', ε (i + 1) + ε (J' + 1)) := by
    rw [Finset.sum_range_succ' ε (J' + 1), Finset.sum_range_succ (fun i => ε (i + 1)) J']
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hlast, hε0]
  have h0 := hε 0
  have hJ := hε (J' + 1)
  have hsum := Finset.sum_nonneg (s := Finset.range J') (fun i _ => hε (i + 1))
  have hε1 := hε (J' + 1)
  nlinarith [hmid, hJterm, h0, hJ, hsum]


/-! ### The Euler scale factors and the correction `γ` -/

/-- `v_θ = √(1 + θ(v_+² - 1))`, the scale factor of the real Euler point with parameter `θ`. -/
def klScale (vp θ : ℝ) : ℝ := Real.sqrt (1 + θ * (vp ^ 2 - 1))

/-- `γ_θ = v_θ - 1 - θ(v_+ - 1)`. -/
def klGamma (vp θ : ℝ) : ℝ := klScale vp θ - 1 - θ * (vp - 1)

section Scale

variable {vp θ α β : ℝ}

theorem klScale_sq (hvp : 1 ≤ vp) (hθ : 0 ≤ θ) : klScale vp θ ^ 2 = 1 + θ * (vp ^ 2 - 1) := by
  unfold klScale
  rw [Real.sq_sqrt]
  nlinarith [mul_nonneg hθ (by nlinarith : 0 ≤ vp ^ 2 - 1)]

theorem one_le_klScale (hvp : 1 ≤ vp) (hθ : 0 ≤ θ) : 1 ≤ klScale vp θ := by
  unfold klScale
  exact Real.one_le_sqrt.mpr (by nlinarith [mul_nonneg hθ (by nlinarith : 0 ≤ vp ^ 2 - 1)])

theorem klScale_le (hvp : 1 ≤ vp) (hθ1 : θ ≤ 1) : klScale vp θ ≤ vp := by
  unfold klScale
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (by nlinarith : 0 ≤ vp ^ 2 - 1)]

theorem klScale_zero (vp : ℝ) : klScale vp 0 = 1 := by simp [klScale]

theorem klScale_one (hvp : 1 ≤ vp) : klScale vp 1 = vp := by
  unfold klScale
  rw [show 1 + 1 * (vp ^ 2 - 1) = vp ^ 2 by ring, Real.sqrt_sq (by linarith)]

theorem klGamma_zero (vp : ℝ) : klGamma vp 0 = 0 := by simp [klGamma, klScale_zero]

theorem klGamma_one (hvp : 1 ≤ vp) : klGamma vp 1 = 0 := by
  simp [klGamma, klScale_one hvp]

/-- `γ` is nonnegative on `[0,1]`. -/
theorem klGamma_nonneg (hvp : 1 ≤ vp) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) : 0 ≤ klGamma vp θ := by
  unfold klGamma klScale
  have : 1 + θ * (vp - 1) ≤ Real.sqrt (1 + θ * (vp ^ 2 - 1)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hθ (sub_nonneg.mpr hvp), mul_nonneg (mul_nonneg hθ (sub_nonneg.mpr hvp))
      (mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hvp))]
  linarith

/-- `γ` is Lipschitz with constant `(v_+ - 1)²/2` on `[0,1]`. -/
theorem klGamma_sub_abs_le (hvp : 1 ≤ vp) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    |klGamma vp β - klGamma vp α| ≤ (β - α) * ((vp - 1) ^ 2 / 2) := by
  set a := klScale vp α with ha
  set b := klScale vp β with hb
  have ha1 : 1 ≤ a := one_le_klScale hvp hα
  have hb1 : 1 ≤ b := one_le_klScale hvp (hα.trans hαβ)
  have ha2 : a ≤ vp := klScale_le hvp (hαβ.trans hβ)
  have hb2 : b ≤ vp := klScale_le hvp hβ
  have hasq : a ^ 2 = 1 + α * (vp ^ 2 - 1) := klScale_sq hvp hα
  have hbsq : b ^ 2 = 1 + β * (vp ^ 2 - 1) := klScale_sq hvp (hα.trans hαβ)
  have key : (b - a) * (a + b) = (β - α) * (vp ^ 2 - 1) := by nlinarith
  have hD : 0 ≤ β - α := sub_nonneg.mpr hαβ
  set m := vp - 1 with hm
  have hm0 : 0 ≤ m := by linarith
  have hab : 0 < a + b := by linarith
  -- (γβ - γα)(a+b) = D m ((vp+1) - (a+b))
  have hγ : klGamma vp β - klGamma vp α = (b - a) - (β - α) * m := by
    simp only [klGamma, ← ha, ← hb, hm]; ring
  rw [hγ]
  have hmul : ((b - a) - (β - α) * m) * (a + b) = (β - α) * m * ((vp + 1) - (a + b)) := by
    have : ((b - a) - (β - α) * m) * (a + b) = (b - a) * (a + b) - (β - α) * m * (a + b) := by ring
    rw [this, key, hm]; ring
  have hup : (vp + 1) - (a + b) ≤ m * (a + b) / 2 := by
    have : vp + 1 = m + 2 := by rw [hm]; ring
    rw [this]
    nlinarith
  have hlo : -(m * (a + b) / 2) ≤ (vp + 1) - (a + b) := by
    have : vp + 1 = m + 2 := by rw [hm]; ring
    rw [this]
    have hvm : vp = m + 1 := by rw [hm]; ring
    rcases le_total m 2 with h2 | h2
    · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0:ℝ) ≤ (m + 1) * 2 - (a + b)),
        mul_nonneg hm0 (sub_nonneg.mpr h2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h2) hab.le]
  have hDm : 0 ≤ (β - α) * m := mul_nonneg hD hm0
  rw [abs_le]
  constructor
  · -- lower
    have h := mul_le_mul_of_nonneg_left hlo hDm
    have h' : -((β - α) * (m ^ 2 / 2)) * (a + b) ≤ ((b - a) - (β - α) * m) * (a + b) := by
      rw [hmul]; nlinarith [h]
    have := le_of_mul_le_mul_right h' hab
    linarith
  · have h := mul_le_mul_of_nonneg_left hup hDm
    have h' : ((b - a) - (β - α) * m) * (a + b) ≤ ((β - α) * (m ^ 2 / 2)) * (a + b) := by
      rw [hmul]; nlinarith [h]
    exact le_of_mul_le_mul_right h' hab

/-- `γ ≤ (v_+ - 1)²/2` on `[0,1]`. -/
theorem klGamma_le (hvp : 1 ≤ vp) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    klGamma vp θ ≤ (vp - 1) ^ 2 / 2 := by
  have h := klGamma_sub_abs_le hvp (le_refl 0) hθ hθ1
  rw [klGamma_zero, sub_zero] at h
  have := le_abs_self (klGamma vp θ)
  have hs : θ * ((vp - 1) ^ 2 / 2) ≤ (vp - 1) ^ 2 / 2 :=
    mul_le_of_le_one_left (by positivity) hθ1
  linarith [sub_zero (θ : ℝ)]

/-- The total variation of `γ` along the dyadic nodes is at most `(v_+ - 1)²/2`. -/
theorem sum_klGamma_diff_le (hvp : 1 ≤ vp) (J : ℕ) :
    ∑ i ∈ Finset.range (J + 1),
        |klGamma vp (klNode J (i + 1)) - klGamma vp (klNode J i)| ≤ (vp - 1) ^ 2 / 2 := by
  have hnode : ∀ i, klNode J i ≤ klNode J (i + 1) := by
    intro i
    have := klWidth_nonneg J i
    unfold klWidth at this
    linarith
  calc ∑ i ∈ Finset.range (J + 1), |klGamma vp (klNode J (i + 1)) - klGamma vp (klNode J i)|
      ≤ ∑ i ∈ Finset.range (J + 1), klWidth J i * ((vp - 1) ^ 2 / 2) := by
        apply Finset.sum_le_sum
        intro i _
        exact klGamma_sub_abs_le hvp (klNode_mem_Icc J i).1 (hnode i) (klNode_mem_Icc J (i + 1)).2
    _ = (vp - 1) ^ 2 / 2 := by rw [← Finset.sum_mul, sum_klWidth, one_mul]

end Scale

end SqrtDiffusion.Posterior
