import SqrtDiffusion.Simulation.DriftAcceptance

/-! # Actual bounded-drift coefficient bounds at the original local scale

The Gamma normalizer is the one used by every finite estimator order.
The bounds hold for real moment orders and never divide by a coefficient.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Simulation

/-- The actual scalar majorant from the finite estimator's moment theorem. -/
def driftMomentCoefficient (n : ℕ) (h β p : ℝ) : ℝ :=
  simplexNormalizer n h * (β*Real.sqrt (p-1)/Real.sqrt 2)^n

@[simp] theorem driftMomentCoefficient_zero (h β p : ℝ) :
    driftMomentCoefficient 0 h β p = 1 := by
  simp [driftMomentCoefficient]

theorem driftMomentCoefficient_one (h β p : ℝ) :
    driftMomentCoefficient 1 h β p = 2*Real.sqrt h*(β*Real.sqrt (p-1)/Real.sqrt 2) := by
  simp only [driftMomentCoefficient,simplexNormalizer_one,pow_one]

theorem driftMomentCoefficient_nonneg (n : ℕ) {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) : 0 ≤ driftMomentCoefficient n h β p := by
  exact mul_nonneg (simplexNormalizer_pos n hh).le (pow_nonneg (by positivity) _)

/-- Gamma recurrence is used only at the strictly positive argument 1+n/2. -/
theorem simplexNormalizer_add_two (n : ℕ) {h : ℝ} (hh : 0 < h) :
    simplexNormalizer (n+2) h = (2*h*Real.pi/(n+2))*simplexNormalizer n h := by
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  have hg : Real.Gamma (1+(n:ℝ)/2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hhalf : Real.Gamma (1/2)^2 = Real.pi := by
    rw [Real.Gamma_one_half_eq,Real.sq_sqrt Real.pi_pos.le]
  have he : ((n:ℝ)+2)/2 = (n:ℝ)/2+1 := by ring
  have he' : 1+((n:ℝ)+2)/2 = (1+(n:ℝ)/2)+1 := by ring
  unfold simplexNormalizer
  simp only [Nat.cast_add,Nat.cast_ofNat,pow_add]
  rw [he',Real.Gamma_add_one (by positivity : 1+(n:ℝ)/2 ≠ 0),he,
    Real.rpow_add hh,Real.rpow_one,hhalf]
  field_simp
  ring

theorem driftMomentCoefficient_add_two (n : ℕ) {h β p : ℝ} (hh : 0 < h) :
    driftMomentCoefficient (n+2) h β p =
      (2*h*Real.pi/(n+2))*(β*Real.sqrt (p-1)/Real.sqrt 2)^2*
        driftMomentCoefficient n h β p := by
  rw [driftMomentCoefficient,simplexNormalizer_add_two n hh,pow_add]
  unfold driftMomentCoefficient
  ring

private theorem moment_factor_sq {β p : ℝ} (hp : 2 ≤ p) :
    (β*Real.sqrt (p-1)/Real.sqrt 2)^2 = β^2*(p-1)/2 := by
  rw [div_pow,mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by norm_num)]

theorem driftMomentCoefficient_multiplier_le (n : ℕ) {h β p : ℝ}
    (hh : 0 < h) (hp : 2 ≤ p) (hsmall : β^2*h*p ≤ 1/128) :
    (2*h*Real.pi/(n+2))*(β*Real.sqrt (p-1)/Real.sqrt 2)^2 ≤ 1/64 := by
  rw [moment_factor_sq hp]
  have hpm : 0 ≤ p-1 := by linarith
  have hnon : 0 ≤ h*β^2*(p-1) := by positivity
  have hpi := mul_le_mul_of_nonneg_right Real.pi_le_four hnon
  have hhβ : 0 ≤ h*β^2 := by positivity
  have hn : (2:ℝ) ≤ n+2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hbound : Real.pi*h*β^2*(p-1) ≤ 1/32 := by nlinarith
  have hnpos : (0:ℝ) < n+2 := by positivity
  have he : (2*h*Real.pi/(n+2))*(β^2*(p-1)/2) = Real.pi*h*β^2*(p-1)/(n+2) := by ring
  rw [he,div_le_iff₀ hnpos]
  linarith

theorem driftMomentCoefficient_one_le {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hsmall : β^2*h*p ≤ 1/128) :
    driftMomentCoefficient 1 h β p ≤ 1/8 := by
  have hn := driftMomentCoefficient_nonneg (p := p) 1 hh hβ
  have hs : (driftMomentCoefficient 1 h β p)^2 = 2*h*β^2*(p-1) := by
    rw [driftMomentCoefficient_one,mul_pow,moment_factor_sq hp,mul_pow,Real.sq_sqrt hh.le]
    ring
  have hhβ : 0 ≤ h*β^2 := by positivity
  nlinarith

/-- Two-step induction preserves the literal coefficients, including beta=0. -/
theorem driftMomentCoefficient_le_geometric {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hsmall : β^2*h*p ≤ 1/128) (n : ℕ) :
    driftMomentCoefficient n h β p ≤ (1/8:ℝ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using driftMomentCoefficient_one_le hh hβ hp hsmall
  | more n hn _ =>
    rw [driftMomentCoefficient_add_two n hh]
    calc
      _ ≤ (1/64:ℝ)*driftMomentCoefficient n h β p :=
        mul_le_mul_of_nonneg_right (driftMomentCoefficient_multiplier_le n hh hp hsmall)
          (driftMomentCoefficient_nonneg n hh hβ)
      _ ≤ (1/64:ℝ)*(1/8:ℝ)^n := mul_le_mul_of_nonneg_left hn (by norm_num)
      _ = (1/8:ℝ)^(n+2) := by rw [pow_add]; ring

/-- The actual positive-order finite sum is bounded uniformly in truncation. -/
theorem sum_driftMomentCoefficient_le {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hsmall : β^2*h*p ≤ 1/128) (m : ℕ) :
    (∑ i : Fin m, driftMomentCoefficient (i.val+1) h β p) ≤ 1/7 := by
  have hgeom : (∑ i ∈ Finset.range m, (1/8:ℝ)^(i+1)) ≤ 1/7 := by
    have he := geom_sum_mul (1/8:ℝ) m
    have hnn : 0 ≤ (1/8:ℝ)^m := by positivity
    simp_rw [pow_succ]
    rw [← Finset.sum_mul]
    nlinarith
  exact (Finset.sum_le_sum (fun i _ => driftMomentCoefficient_le_geometric hh hβ hp hsmall (i.val+1))).trans
    (by simpa only [← Fin.sum_univ_eq_sum_range] using hgeom)

/-- Precisely the ENNReal finite sum required by the existing acceptance theorem. -/
theorem sum_ofReal_driftMomentCoefficient_le_quarter {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p) (hsmall : β^2*h*p ≤ 1/128) (m : ℕ) :
    (∑ i : Fin m, ENNReal.ofReal (simplexNormalizer (i.val+1) h *
      (β*Real.sqrt (p-1)/Real.sqrt 2)^(i.val+1))) ≤ ENNReal.ofReal (1/4:ℝ) := by
  change (∑ i : Fin m, ENNReal.ofReal (driftMomentCoefficient (i.val+1) h β p)) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => driftMomentCoefficient_nonneg (i.val+1) hh hβ)]
  exact ENNReal.ofReal_le_ofReal ((sum_driftMomentCoefficient_le hh hβ hp hsmall m).trans (by norm_num))

end SqrtDiffusion.Simulation
