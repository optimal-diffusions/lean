import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Posterior-energy and terminal-event estimates for the log-uniform tail construction

These real-variable lemmas are shared by the ambient and covering-constrained
constructions of Theorem 4.4 and Lemma 5.2 of the December 3 manuscript. The kernel
and measure-valued constructions must separately prove the analytic hypotheses.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace DiffusionLower.Revision20261203

/-- The actual likelihood ratio when tail mass changes from `β` to `(1+h)β`. -/
noncomputable def ambientRatio (β h m : ℝ) : ℝ :=
  1 + h * (m - β) / (1 - β)

/-- The ratio stays above one half with no lower bound on the posterior. -/
theorem ambientRatio_ge_half {β h m : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hm : 0 ≤ m) :
    (1 : ℝ) / 2 ≤ ambientRatio β h m := by
  have hw : 0 < 1 - β := by linarith
  unfold ambientRatio
  have hprod : h * (m - β) ≥ -β := by
    nlinarith [mul_nonneg hh0 hm, mul_nonneg (sub_nonneg.mpr hh1) hβ0]
  have hf : -(1 : ℝ) / 2 ≤ h * (m - β) / (1 - β) :=
    (le_div_iff₀ hw).2 (by linarith)
  linarith

/-- Derivative of the normalized posterior of the continuous tail, expressed
without division by a potentially tiny tail density. -/
theorem posterior_hasDerivAt {f k : ℝ → ℝ} {x β F' K' : ℝ}
    (hf : HasDerivAt f F' x) (hk : HasDerivAt k K' x)
    (hg : (1 - β) * k x + f x ≠ 0) :
    HasDerivAt (fun z => f z / ((1 - β) * k z + f z))
      ((1 - β) * (F' * k x - f x * K') /
        (((1 - β) * k x + f x) ^ 2)) x := by
  convert hf.div (((hasDerivAt_const x (1 - β)).mul hk).add hf) hg using 1
  simp only [Pi.add_apply, Pi.mul_apply, zero_mul, zero_add]
  field_simp [hg]
  ring

/-- Pointwise score-energy bound in the logistic-smoothed construction. -/
theorem ambient_posterior_energy_pointwise
    {t g m D b : ℝ} (ht : 0 < t) (hg : 0 < g)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D) (hb : t * D ≤ b)
    {mp : ℝ} (hderiv : g * mp = (1 - m) * D) :
    0 ≤ mp ∧ t * g * mp ^ 2 ≤ b * mp := by
  have hmp : 0 ≤ mp := by
    have hp : 0 ≤ g * mp := hderiv.trans_ge <|
      mul_nonneg (sub_nonneg.mpr hm1) hD0
    exact (mul_nonneg_iff_of_pos_left hg).1 hp
  have hprod : (1 - m) * D ≤ D := by nlinarith [mul_nonneg hm0 hD0]
  have hmain : t * (g * mp) ≤ b := by
    rw [hderiv]
    exact (mul_le_mul_of_nonneg_left hprod ht.le).trans hb
  exact ⟨hmp, by simpa only [mul_assoc, ← pow_two] using
    mul_le_mul_of_nonneg_right hmain hmp⟩

/-- Pointwise score-energy bound in the compact Gaussian construction:
the exact posterior mean obeys `g * E[U|z] ≤ b`. -/
theorem compact_posterior_energy_pointwise
    {g m pmean b mp : ℝ} (hg : 0 ≤ g)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hpmean : 0 ≤ pmean) (hb : g * pmean ≤ b)
    (hderiv : mp = (1 - m) * pmean) :
    0 ≤ mp ∧ g * mp ^ 2 ≤ b * mp := by
  have hmp : 0 ≤ mp := by rw [hderiv]; positivity
  have hpm : mp ≤ pmean := by rw [hderiv]; nlinarith [mul_nonneg hm0 hpmean]
  have H := (mul_le_mul_of_nonneg_left hpm hg).trans hb
  exact ⟨hmp, by simpa only [mul_assoc, ← pow_two] using
    mul_le_mul_of_nonneg_right H hmp⟩

/-- A close score under changed tail mass with the ambient normalization. -/
theorem ambient_normalized_score_energy_pointwise
    {β h t g m mp u : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (ht : 0 ≤ t) (hg : 0 ≤ g) (hm : 0 ≤ m)
    (hu : u = ambientRatio β h m) :
    t * g * u * (h * mp / ((1 - β) * u)) ^ 2 ≤ 5 * h ^ 2 * (t * g * mp ^ 2) := by
  have hu' : (1 : ℝ) / 2 ≤ u := hu ▸ ambientRatio_ge_half hβ0 hβ hh0 hh1 hm
  have hu0 : 0 < u := by linarith
  have hb0 : 0 < 1 - β := by linarith
  have hb2 : 4 / 9 ≤ (1 - β) ^ 2 := by
    nlinarith [sq_nonneg ((1 - β) - 2 / 3 : ℝ)]
  have hden : (0 : ℝ) < (1 - β) ^ 2 * u := by positivity
  have hhden : (1 : ℝ) ≤ 5 * ((1 - β) ^ 2 * u) := by
    nlinarith [mul_le_mul hb2 hu' (by norm_num) (sq_nonneg (1 - β))]
  calc
    t * g * u * (h * mp / ((1 - β) * u)) ^ 2 =
        (h ^ 2 * (t * g * mp ^ 2)) / ((1 - β) ^ 2 * u) := by
          field_simp
    _ ≤ 5 * h ^ 2 * (t * g * mp ^ 2) := (div_le_iff₀ hden).2 <| by
          have hn : 0 ≤ h ^ 2 * (t * g * mp ^ 2) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hhden hn]

/-- A close score under changed tail mass with the compact normalization. -/
theorem compact_normalized_score_energy_pointwise
    {β h g m mp : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (hg : 0 ≤ g) (hm : 0 ≤ m) :
    g * ((1 + h * m) / (1 + h * β)) * (h * mp / (1 + h * m)) ^ 2 ≤
      h ^ 2 * (g * mp ^ 2) := by
  have hu : 0 < 1 + h * m := by positivity
  have hv : 0 < 1 + h * β := by positivity
  have hden : 0 < (1 + h * β) * (1 + h * m) := mul_pos hv hu
  calc
    g * ((1 + h * m) / (1 + h * β)) * (h * mp / (1 + h * m)) ^ 2 =
        (h ^ 2 * (g * mp ^ 2)) / ((1 + h * β) * (1 + h * m)) := by
          field_simp
    _ ≤ h ^ 2 * (g * mp ^ 2) := (div_le_iff₀ hden).2 <| by
          have hden' : 1 ≤ (1 + h * β) * (1 + h * m) := by
            nlinarith [mul_nonneg hh hβ, mul_nonneg hh hm,
              mul_nonneg (mul_nonneg hh hβ) (mul_nonneg hh hm)]
          exact le_mul_of_one_le_right (by positivity) hden'

end DiffusionLower.Revision20261203
