import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace SqrtDiffusion.November

/-- Appendix query-tail, lines 146–159: the terminal Markov step keeps the atom
at 2q/rate. The input is the clipped exponential moment supplied by weighted energy. -/
theorem occupation_tail_of_clipped_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → ℝ) (hS : Measurable S)
    {q rate : ℝ} (hq : 2 ≤ q) (hrate : 0 < rate)
    (hm : ∫ ω, Real.exp (min (rate * S ω) (2 * q)) ∂P ≤ 2 * Real.exp (q / 2)) :
    P.real {ω | 2 * q / rate ≤ S ω} ≤ Real.exp (-q) := by
  let W := fun ω ↦ Real.exp (min (rate * S ω) (2 * q))
  have hw : Measurable W := (measurable_const.mul hS |>.min measurable_const).exp
  have hi : Integrable W P :=
    (integrable_const (Real.exp (2 * q))).mono' hw.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (min_le_right _ _))
  have markov := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := W)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hi (Real.exp (2 * q))
  have incl : {ω | 2 * q / rate ≤ S ω} ⊆ {ω | Real.exp (2 * q) ≤ W ω} := by
    intro ω hx
    apply Real.exp_le_exp.mpr
    exact le_min (by simpa [mul_comm] using (div_le_iff₀ hrate).mp hx) le_rfl
  have hmass := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) incl)
    (Real.exp_pos (2 * q)).le).trans (markov.trans hm)
  have htwo : 2 ≤ Real.exp (q / 2) := by linarith [Real.add_one_le_exp (q / 2)]
  apply le_of_mul_le_mul_left (a := Real.exp (2 * q)) _ (Real.exp_pos _)
  refine hmass.trans ?_
  calc
    _ ≤ Real.exp (q / 2) * Real.exp (q / 2) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = Real.exp (2 * q) * Real.exp (-q) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring


private theorem sqrt_sum_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]⟩

/-- Appendix terminal threshold, with D = C₁(d+q) factored out. -/
theorem occupation_threshold {T d q : ℝ} (hT : 0 ≤ T) (hd : 0 ≤ d) (hq : 2 ≤ q) :
    Real.sqrt (T * (q + T) * (d + q)) + q ^ 2 ≤
      2 * (Real.sqrt (T * (q + T) * d) + T * Real.sqrt q + q ^ 2) := by
  have hq₀ : 0 ≤ q := by linarith
  have hTq : 0 ≤ T * (q + T) := by positivity
  have hsplit := sqrt_sum_le (mul_nonneg hTq hd) (mul_nonneg hTq hq₀)
  rw [← mul_add] at hsplit
  have hmix : Real.sqrt (T * (q + T) * q) ≤ T * Real.sqrt q + q * Real.sqrt T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h₁ := congrArg (fun z : ℝ ↦ T ^ 2 * z) (Real.sq_sqrt hq₀)
    have h₂ := congrArg (fun z : ℝ ↦ q ^ 2 * z) (Real.sq_sqrt hT)
    nlinarith [mul_nonneg (mul_nonneg hT (Real.sqrt_nonneg q)) (mul_nonneg hq₀ (Real.sqrt_nonneg T))]
  have hbal : 2 * (q * Real.sqrt T) ≤ T * Real.sqrt q + q * Real.sqrt q := by
    have h := mul_nonneg (Real.sqrt_nonneg q) (sq_nonneg (Real.sqrt T - Real.sqrt q))
    have h₁ := congrArg (fun z : ℝ ↦ Real.sqrt q * z) (Real.sq_sqrt hT)
    have h₂ := congrArg (fun z : ℝ ↦ Real.sqrt T * z) (Real.sq_sqrt hq₀)
    have h₃ := congrArg (fun z : ℝ ↦ Real.sqrt q * z) (Real.sq_sqrt hq₀)
    nlinarith
  have hroot : Real.sqrt q ≤ q := Real.sqrt_le_iff.mpr ⟨hq₀, by nlinarith [mul_nonneg hq₀ (by linarith : 0 ≤ q - 1)]⟩
  nlinarith [mul_le_mul_of_nonneg_left hroot hq₀, mul_nonneg hT (Real.sqrt_nonneg q),
    Real.sqrt_nonneg (T * (q + T) * d), sq_nonneg q]

/-- The sampler uses T=L and q=4L; the hypothesis 2≤4L is exactly q≥2. -/
theorem sampler_occupation_threshold {L d : ℝ} (hL : 2 ≤ 4 * L) (hd : 0 ≤ d) :
    Real.sqrt (L * (4 * L + L) * d) + L * Real.sqrt (4 * L) + (4 * L) ^ 2 ≤
      19 * L * (Real.sqrt d + L) := by
  have hL₀ : 0 ≤ L := by linarith
  have hs : Real.sqrt (L * (4 * L + L) * d) ≤ 3 * L * Real.sqrt d := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have H := congrArg (fun z : ℝ ↦ L ^ 2 * z) (Real.sq_sqrt hd)
    nlinarith [mul_nonneg (sq_nonneg L) hd]
  have hr : Real.sqrt (4 * L) ≤ 3 * L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hL₀ (by linarith : 0 ≤ 9 * L - 4)]
  nlinarith [mul_le_mul_of_nonneg_left hr hL₀, mul_nonneg hL₀ (Real.sqrt_nonneg d)]


/-- The full T,q,d threshold follows from the one missing terminal weighted
moment estimate for the appendix's specified rate. S can be the occupation
integral of any exact path on the deterministic interval under consideration. -/
theorem occupation_tail_from_weighted_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → ℝ) (hS : Measurable S)
    (T d q C₁ c₂ : ℝ) (hT : 0 < T) (hd : 0 ≤ d) (hq : 2 ≤ q)
    (hC : 1 ≤ C₁) (hc : 0 < c₂)
    (hm : let rate := c₂ * q / (Real.sqrt (T * (q + T) * (C₁ * (d + q))) + q ^ 2)
          ∫ ω, Real.exp (min (rate * S ω) (2 * q)) ∂P ≤ 2 * Real.exp (q / 2)) :
    P.real {ω | (4 * Real.sqrt C₁ / c₂) *
      (Real.sqrt (T * (q + T) * d) + T * Real.sqrt q + q ^ 2) ≤ S ω} ≤ Real.exp (-q) := by
  have hq' : 0 < q := by linarith
  have hC' : 0 ≤ C₁ := by linarith
  have hden : 0 < Real.sqrt (T * (q + T) * (C₁ * (d + q))) + q ^ 2 := by positivity
  have hr := occupation_tail_of_clipped_moment P S hS hq (div_pos (mul_pos hc hq') hden) hm
  refine (measureReal_mono (μ := P) ?_).trans hr
  intro ω hω
  change 2 * q / _ ≤ S ω
  refine le_trans ?_ hω
  have heq : (2 * q) / (c₂ * q / (Real.sqrt (T * (q + T) * (C₁ * (d + q))) + q ^ 2)) =
      2 / c₂ * (Real.sqrt C₁ * Real.sqrt (T * (q + T) * (d + q)) + q ^ 2) := by
    rw [show T * (q + T) * (C₁ * (d + q)) = C₁ * (T * (q + T) * (d + q)) by ring, Real.sqrt_mul hC']
    field_simp
  rw [heq]
  have hone : 1 ≤ Real.sqrt C₁ := (Real.one_le_sqrt).mpr hC
  have hth := occupation_threshold hT.le hd hq
  have h₁ := mul_le_mul_of_nonneg_right hone (sq_nonneg q)
  calc
    _ ≤ (2 / c₂) * (Real.sqrt C₁ * (Real.sqrt (T * (q + T) * (d + q)) + q ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    _ ≤ (2 / c₂) * (Real.sqrt C₁ * (2 * (Real.sqrt (T * (q + T) * d) + T * Real.sqrt q + q ^ 2))) := by
      gcongr
    _ = _ := by ring

end SqrtDiffusion.November
