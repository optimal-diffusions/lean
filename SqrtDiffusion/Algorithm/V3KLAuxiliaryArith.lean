import SqrtDiffusion.Simulation.NestedOneCoinBudget
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # The parameters and the arithmetic of the auxiliary sampler
(`top_down_proof.tex`, `eq:auxiliary-parameters`, `eq:auxiliary-count`, proof of `prop:auxiliary-kl`)

`docs/implementation/V3-kl.md`.

Parameters (`eq:auxiliary-parameters`), with `L_u = u_max - u_min`:
`M_aux = max {1, ⌈L_u⌉}`, `h_aux = L_u / M_aux`, `R_aux² = C_aux (d⋆ + 1 + log((1 + L_u)/ε))`.
On every interval the bounded-drift simulation (Theorem `thm:bounded-drift`, `α = η = 1`) is run
with accuracy `ε / (4 M_aux)`; the moment order is the existing
`Simulation.OneCoin.sourceMomentOrder C R_aux 1 h_aux (ε/(4 M_aux))`
(`= C (1 + log (4 C M_aux (1 + R_aux² h_aux) / ε))`, the document's `p_aux` with `C_bd = C`), and its
evaluation count on every execution is `≤ (C+1) p + C (C+1) R_aux² h_aux p²`
(`Simulation.OneCoin.source_prescribed_calls_bound`).  Adding the cached evaluation of each of the
`M_aux` intervals gives the count `auxCountBound`.

This file contains the scalar arithmetic only:

* `auxCountBound_le`: for `ε = ε_H` the count is `≤ K d⋆ 𝔏₀⁴` (the document's "this count is `Õ(d⋆)`");
* `drift_energy_le`: the time integral of the drift comparison energy, from the pointwise bound
  built from the clipping tail `eq:auxiliary-clipping-tail` and the score error assumption.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Algorithm.V3KL

/-- The number of intervals `M_aux = max {1, ⌈L_u⌉}` (as a real number). -/
def auxM (Lu : ℝ) : ℝ := ((max 1 ⌈Lu⌉₊ : ℕ) : ℝ)

/-- The squared clipping radius `R_aux² = C_aux (d⋆ + 1 + log((1 + L_u)/ε))`. -/
def auxRadiusSq (Caux dstar Lu ε : ℝ) : ℝ := Caux * (dstar + 1 + Real.log ((1 + Lu) / ε))

/-- The moment order of the bounded-drift simulation on one interval. -/
def auxP (C R Lu ε : ℝ) : ℝ :=
  Simulation.OneCoin.sourceMomentOrder C R 1 (Lu / auxM Lu) (ε / (4 * auxM Lu))

/-- The number of score evaluations on every execution of the auxiliary sampler:
`M_aux` intervals, each with one cached evaluation and at most
`(C+1) p + C (C+1) R² h_aux p²` evaluations of the bounded-drift simulation. -/
def auxCountBound (C R Lu ε : ℝ) : ℝ :=
  auxM Lu * (1 + (C + 1) * auxP C R Lu ε +
    C * (C + 1) * (R ^ 2 * (Lu / auxM Lu)) * (auxP C R Lu ε) ^ 2)

theorem one_le_auxM (Lu : ℝ) : 1 ≤ auxM Lu := by
  unfold auxM
  exact_mod_cast le_max_left _ _

theorem auxM_pos (Lu : ℝ) : 0 < auxM Lu := lt_of_lt_of_le one_pos (one_le_auxM Lu)

theorem auxM_le (Lu : ℝ) (hLu : 0 ≤ Lu) : auxM Lu ≤ 1 + Lu := by
  unfold auxM
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le (by linarith)
  linarith [Nat.ceil_lt_add_one hLu]

theorem le_auxM (Lu : ℝ) : Lu ≤ auxM Lu := by
  unfold auxM
  rw [Nat.cast_max]
  exact (Nat.le_ceil Lu).trans (le_max_right _ _)

theorem auxRadiusSq_nonneg {Caux dstar Lu ε : ℝ} (hC : 0 ≤ Caux) (hd : 1 ≤ dstar)
    (hLu : 0 ≤ Lu) (hε0 : 0 < ε) (hε1 : ε < 1) : 0 ≤ auxRadiusSq Caux dstar Lu ε := by
  unfold auxRadiusSq
  apply mul_nonneg hC
  have h1 : 1 ≤ (1 + Lu) / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have := Real.log_nonneg h1
  linarith

theorem auxRadiusSq_le {Caux Cu Ce dstar L0 Lu ε : ℝ}
    (hCaux : 0 ≤ Caux) (hCu : 0 ≤ Cu) (hCe : 0 ≤ Ce)
    (hd : 1 ≤ dstar) (hL0 : 1 ≤ L0)
    (hLu0 : 0 ≤ Lu) (hLu : Lu ≤ Cu * L0) (hε0 : 0 < ε)
    (hlogε : -Real.log ε ≤ Ce * L0) :
    auxRadiusSq Caux dstar Lu ε ≤ (Caux * (2 + Cu + Ce)) * dstar * L0 := by
  have hlog1 : Real.log ((1 + Lu) / ε) ≤ Lu + Ce * L0 := by
    rw [Real.log_div (by linarith) hε0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Lu by linarith)
    linarith
  have e1 : 1 ≤ dstar * L0 := by nlinarith
  have e2 : L0 ≤ dstar * L0 := by nlinarith
  have e3 : dstar ≤ dstar * L0 := by nlinarith
  have h1 : dstar + 1 + Real.log ((1 + Lu) / ε) ≤ (2 + Cu + Ce) * dstar * L0 := by
    have : Cu * L0 ≤ Cu * (dstar * L0) := mul_le_mul_of_nonneg_left e2 hCu
    have : Ce * L0 ≤ Ce * (dstar * L0) := mul_le_mul_of_nonneg_left e2 hCe
    nlinarith
  unfold auxRadiusSq
  calc Caux * (dstar + 1 + Real.log ((1 + Lu) / ε)) ≤ Caux * ((2 + Cu + Ce) * dstar * L0) :=
        mul_le_mul_of_nonneg_left h1 hCaux
    _ = (Caux * (2 + Cu + Ce)) * dstar * L0 := by ring

/-- The moment order of the bounded-drift simulation is `≤ C (1 + Q) 𝔏₀`. -/
theorem auxP_le {C R2 Cu Ce A dstar L0 Lu ε : ℝ}
    (hC : 1 ≤ C) (hCu : 0 ≤ Cu) (hCe : 0 ≤ Ce) (hA0 : 0 ≤ A)
    (hd : 1 ≤ dstar) (hL0 : 1 ≤ L0) (hlogd : Real.log dstar ≤ L0)
    (hLu0 : 0 ≤ Lu) (hLu : Lu ≤ Cu * L0) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlogε : -Real.log ε ≤ Ce * L0) (hR2nn : 0 ≤ R2) (hR2le : R2 ≤ A * dstar * L0) :
    0 ≤ auxP C (Real.sqrt R2) Lu ε ∧
      auxP C (Real.sqrt R2) Lu ε ≤ (C * (1 + (4 * C + Cu + A + 2 + Ce))) * L0 := by
  have hMx1 : 1 ≤ auxM Lu := one_le_auxM Lu
  have hMx0 : 0 < auxM Lu := auxM_pos Lu
  have hh0 : 0 ≤ Lu / auxM Lu := div_nonneg hLu0 hMx0.le
  have hh1 : Lu / auxM Lu ≤ 1 := by rw [div_le_one hMx0]; exact le_auxM Lu
  have hRsq : (Real.sqrt R2) ^ 2 = R2 := Real.sq_sqrt hR2nn
  have hprod : 0 ≤ R2 * (Lu / auxM Lu) := mul_nonneg hR2nn hh0
  have hprod1 : R2 * (Lu / auxM Lu) ≤ R2 := by
    calc R2 * (Lu / auxM Lu) ≤ R2 * 1 := mul_le_mul_of_nonneg_left hh1 hR2nn
      _ = R2 := mul_one _
  have hB1 : 0 < 1 + R2 * (Lu / auxM Lu) := by linarith
  have hpEq : auxP C (Real.sqrt R2) Lu ε =
      C * (1 + Real.log (C * (1 + R2 * (Lu / auxM Lu)) / (ε / (4 * auxM Lu)))) := by
    unfold auxP
    rw [Simulation.OneCoin.sourceMomentOrder_literal _ _ _ _ _ one_ne_zero, hRsq, div_one]
  have harg : C * (1 + R2 * (Lu / auxM Lu)) / (ε / (4 * auxM Lu)) =
      (4 * C) * auxM Lu * (1 + R2 * (Lu / auxM Lu)) / ε := by
    field_simp
  have hlogarg : Real.log (C * (1 + R2 * (Lu / auxM Lu)) / (ε / (4 * auxM Lu))) =
      Real.log (4 * C) + Real.log (auxM Lu) + Real.log (1 + R2 * (Lu / auxM Lu)) +
        -Real.log ε := by
    rw [harg, Real.log_div (by positivity) hε0.ne',
      Real.log_mul (by positivity) hB1.ne',
      Real.log_mul (by positivity) hMx0.ne']
    ring
  have hlogC : Real.log (4 * C) ≤ 4 * C := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 4 * C by linarith)]
  have hlogM : Real.log (auxM Lu) ≤ Cu * L0 := by
    have := Real.log_le_sub_one_of_pos hMx0
    have h2 := auxM_le Lu hLu0
    linarith
  have hlogB : Real.log (1 + R2 * (Lu / auxM Lu)) ≤ A + 2 * L0 := by
    have e1 : 1 ≤ dstar * L0 := by nlinarith
    have hle : 1 + R2 * (Lu / auxM Lu) ≤ (1 + A) * (dstar * L0) := by
      have : R2 ≤ A * (dstar * L0) := by linarith
      nlinarith
    have := Real.log_le_log hB1 hle
    rw [Real.log_mul (by linarith) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + A by linarith)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < L0 by linarith)
    linarith
  have hlognn : 0 ≤ Real.log (C * (1 + R2 * (Lu / auxM Lu)) / (ε / (4 * auxM Lu))) := by
    rw [hlogarg]
    have h1 : 0 ≤ Real.log (4 * C) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (auxM Lu) := Real.log_nonneg hMx1
    have h3 : 0 ≤ Real.log (1 + R2 * (Lu / auxM Lu)) := Real.log_nonneg (by linarith)
    have h4 : 0 ≤ -Real.log ε := by
      have := Real.log_nonpos hε0.le hε1.le
      linarith
    linarith
  have hlogtot : Real.log (C * (1 + R2 * (Lu / auxM Lu)) / (ε / (4 * auxM Lu))) ≤
      (4 * C + Cu + A + 2 + Ce) * L0 := by
    rw [hlogarg]
    have : 4 * C ≤ 4 * C * L0 := by nlinarith
    nlinarith
  rw [hpEq]
  refine ⟨by nlinarith, ?_⟩
  have : 1 + Real.log (C * (1 + R2 * (Lu / auxM Lu)) / (ε / (4 * auxM Lu))) ≤
      (1 + (4 * C + Cu + A + 2 + Ce)) * L0 := by
    have : 0 ≤ 4 * C + Cu + A + 2 + Ce := by linarith
    nlinarith
  calc C * (1 + Real.log (C * (1 + R2 * (Lu / auxM Lu)) / (ε / (4 * auxM Lu))))
      ≤ C * ((1 + (4 * C + Cu + A + 2 + Ce)) * L0) :=
        mul_le_mul_of_nonneg_left this (by linarith)
    _ = (C * (1 + (4 * C + Cu + A + 2 + Ce))) * L0 := by ring

/-- With `ε = ε_H`, the evaluation count of the auxiliary sampler is `≤ K d⋆ 𝔏₀⁴`.
Here `L0 ≥ 1` stands for `𝔏₀`, `L_u ≤ C_u 𝔏₀`, `log d⋆ ≤ 𝔏₀` and `log(1/ε) ≤ C_e 𝔏₀`. -/
theorem auxCount_le {C Caux Cu Ce dstar L0 Lu ε : ℝ}
    (hC : 1 ≤ C) (hCaux : 0 ≤ Caux) (hCu : 0 ≤ Cu) (hCe : 0 ≤ Ce)
    (hd : 1 ≤ dstar) (hL0 : 1 ≤ L0) (hlogd : Real.log dstar ≤ L0)
    (hLu0 : 0 ≤ Lu) (hLu : Lu ≤ Cu * L0) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlogε : -Real.log ε ≤ Ce * L0) :
    auxCountBound C (Real.sqrt (auxRadiusSq Caux dstar Lu ε)) Lu ε ≤
      ((1 + Cu) * (1 + (C + 1) * (C * (1 + (4 * C + Cu + Caux * (2 + Cu + Ce) + 2 + Ce))) +
        C * (C + 1) * (Caux * (2 + Cu + Ce)) *
          (C * (1 + (4 * C + Cu + Caux * (2 + Cu + Ce) + 2 + Ce))) ^ 2)) * dstar * L0 ^ 4 := by
  have hMx1 : 1 ≤ auxM Lu := one_le_auxM Lu
  have hMx0 : 0 < auxM Lu := auxM_pos Lu
  have hMxle : auxM Lu ≤ (1 + Cu) * L0 := by
    have := auxM_le Lu hLu0
    nlinarith
  have hh0 : 0 ≤ Lu / auxM Lu := div_nonneg hLu0 hMx0.le
  have hh1 : Lu / auxM Lu ≤ 1 := by rw [div_le_one hMx0]; exact le_auxM Lu
  have hR2nn := auxRadiusSq_nonneg hCaux hd hLu0 hε0 hε1
  have hR2le := auxRadiusSq_le hCaux hCu hCe hd hL0 hLu0 hLu hε0 hlogε
  have hA0 : 0 ≤ Caux * (2 + Cu + Ce) := by positivity
  obtain ⟨hP0, hP1⟩ := auxP_le hC hCu hCe hA0 hd hL0 hlogd hLu0 hLu hε0 hε1 hlogε hR2nn hR2le
  have hRsq : (Real.sqrt (auxRadiusSq Caux dstar Lu ε)) ^ 2 = auxRadiusSq Caux dstar Lu ε :=
    Real.sq_sqrt hR2nn
  unfold auxCountBound
  rw [hRsq]
  generalize auxRadiusSq Caux dstar Lu ε = R2 at hRsq hR2nn hR2le hP0 hP1 ⊢
  generalize auxP C (Real.sqrt R2) Lu ε = Pq at hP0 hP1 ⊢
  generalize hAdef : Caux * (2 + Cu + Ce) = A at hR2le hA0 hP1 ⊢
  generalize hP1def : C * (1 + (4 * C + Cu + A + 2 + Ce)) = P1 at hP1 ⊢
  have hP1nn : 0 ≤ P1 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hL03 : 1 ≤ L0 ^ 3 := one_le_pow₀ hL0
  have hPq2 : Pq ^ 2 ≤ (P1 * L0) ^ 2 := pow_le_pow_left₀ hP0 hP1 2
  have hR2h : R2 * (Lu / auxM Lu) ≤ A * dstar * L0 := by
    have : R2 * (Lu / auxM Lu) ≤ R2 := by
      calc R2 * (Lu / auxM Lu) ≤ R2 * 1 := mul_le_mul_of_nonneg_left hh1 hR2nn
        _ = R2 := mul_one _
    linarith
  have hterm2 : C * (C + 1) * (R2 * (Lu / auxM Lu)) * Pq ^ 2 ≤
      C * (C + 1) * (A * dstar * L0) * (P1 * L0) ^ 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hR2h (by positivity)) hPq2 (by positivity)
    positivity
  have hterm1 : (C + 1) * Pq ≤ (C + 1) * (P1 * L0) :=
    mul_le_mul_of_nonneg_left hP1 (by linarith)
  have e0 : 1 ≤ dstar * L0 ^ 3 := by nlinarith
  have e1 : L0 ≤ dstar * L0 ^ 3 := by
    have : L0 ≤ L0 ^ 3 := by nlinarith [sq_nonneg L0]
    nlinarith
  have h2' : C * (C + 1) * (A * dstar * L0) * (P1 * L0) ^ 2 =
      C * (C + 1) * A * P1 ^ 2 * (dstar * L0 ^ 3) := by ring
  have h1' : (C + 1) * (P1 * L0) ≤ (C + 1) * P1 * (dstar * L0 ^ 3) := by
    have : (C + 1) * (P1 * L0) = (C + 1) * P1 * L0 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have hinner : 1 + (C + 1) * Pq + C * (C + 1) * (R2 * (Lu / auxM Lu)) * Pq ^ 2 ≤
      (1 + (C + 1) * P1 + C * (C + 1) * A * P1 ^ 2) * (dstar * L0 ^ 3) := by
    nlinarith
  calc auxM Lu * (1 + (C + 1) * Pq + C * (C + 1) * (R2 * (Lu / auxM Lu)) * Pq ^ 2)
      ≤ ((1 + Cu) * L0) * ((1 + (C + 1) * P1 + C * (C + 1) * A * P1 ^ 2) * (dstar * L0 ^ 3)) :=
        mul_le_mul hMxle hinner (by positivity) (by positivity)
    _ = ((1 + Cu) * (1 + (C + 1) * P1 + C * (C + 1) * A * P1 ^ 2)) * dstar * L0 ^ 4 := by ring

/-- The time integral of the drift comparison energy of the auxiliary sampler.  `E u` is
`E_P |f_exact - f_clipped|²` at time `u` along the exact diffusion `P`; the pointwise bound
`3 (τ + 4 e² ε_sc² + 4 ε_sc²)` is the document's: the clipping tail `τ ≤ ε / (C (1 + L_u))`
(`eq:auxiliary-clipping-tail`), the cached score error `2 e^{u-s} |e_s|` with `e^{u-s} ≤ e`, and the
score error `2 |m̂_u - m_u|`, each controlled by the score error assumption, combined by
`(a+b+c)² ≤ 3 (a²+b²+c²)`. -/
theorem drift_energy_le (E : ℝ → ℝ) {umin umax τ εsc ε : ℝ}
    (hu : umin ≤ umax) (hint : IntervalIntegrable E MeasureTheory.volume umin umax)
    {C : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (hτ : τ ≤ ε / (C * (1 + (umax - umin))))
    (hE : ∀ u ∈ Icc umin umax, E u ≤ 3 * (τ + 4 * Real.exp 2 * εsc ^ 2 + 4 * εsc ^ 2)) :
    (1 / 4) * ∫ u in umin..umax, E u ≤
      ε + 3 * (Real.exp 2 + 1) * (umax - umin) * εsc ^ 2 := by
  set Lu := umax - umin with hLu
  have hLu0 : 0 ≤ Lu := by rw [hLu]; linarith
  have hmono := intervalIntegral.integral_mono_on hu hint intervalIntegrable_const hE
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hτ' : Lu * τ ≤ ε := by
    have h1 : 0 < C * (1 + Lu) := by positivity
    have h2 : τ ≤ ε / (C * (1 + Lu)) := hτ
    have h3 : Lu * τ ≤ Lu * (ε / (C * (1 + Lu))) := mul_le_mul_of_nonneg_left h2 hLu0
    have h4 : Lu * (ε / (C * (1 + Lu))) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ h1]
      nlinarith [mul_nonneg hε hLu0, mul_nonneg (mul_nonneg hε hLu0) (sub_nonneg.2 hC)]
    linarith
  nlinarith [sq_nonneg εsc, mul_nonneg hLu0 (sq_nonneg εsc), Real.exp_pos 2]

end SqrtDiffusion.Algorithm.V3KL
