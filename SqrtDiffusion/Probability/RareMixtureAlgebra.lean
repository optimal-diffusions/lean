import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Scalar logarithmic estimates for rare mixtures

The logarithmic square-root bound matches source `lem:rare-mixture`.
The nonnegative entropy remainder −log(s)+s−1 gives a pointwise majorant
that can be integrated without splitting the sample space or losing singular
mass. These algebraic helpers impose their positivity domains explicitly.
-/

namespace SqrtDiffusion.Probability

/-- The scalar logarithmic estimate used by the source rare-mixture proof. -/
theorem neg_log_le_quadratic (u : ℝ) (hu : (1 / 2 : ℝ) ≤ u) :
    -Real.log u ≤ (1 - u) + (1 - u) ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ Real.log x + (1 - x) + (1 - x) ^ 2
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt F ((2 * x - 1) * (x - 1) / x) x := by
    convert ((Real.hasDerivAt_log hx.ne').add
      ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).add
      (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 2) using 1
    · rfl
    · dsimp
      field_simp
      ring
  have hF1 : F 1 = 0 := by simp [F]
  have hF : 0 ≤ F u := by
    by_cases hu1 : u ≤ 1
    · have hanti : AntitoneOn F (Set.Icc (1 / 2) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · intro x hx
          exact (hd x (by have := hx.1; linarith)).continuousAt.continuousWithinAt
        · intro x hx
          have hx' := interior_subset hx
          exact (hd x (by have := hx'.1; linarith)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Icc (1 / 2 : ℝ) 1 := interior_subset hx
          rw [(hd x (by have := hx'.1; linarith)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx'.1]) (by linarith [hx'.2]))
            (by linarith [hx'.1])
      simpa only [hF1] using hanti ⟨hu, hu1⟩ (by norm_num) hu1
    · have hmono : MonotoneOn F (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        · intro x hx
          exact (hd x (by have := hx; simp only [Set.mem_Ici] at this; linarith)).continuousAt.continuousWithinAt
        · intro x hx
          have hx' : 1 ≤ x := interior_subset hx
          exact (hd x (by linarith)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : 1 ≤ x := interior_subset hx
          rw [(hd x (by linarith)).deriv]
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      simpa only [hF1] using hmono (by simp) (by exact (not_le.mp hu1).le) (not_le.mp hu1).le
  dsimp [F] at hF
  linarith

theorem neg_log_le_sqrt_quadratic (q : ℝ) (hq : (1 / 4 : ℝ) ≤ q) :
    -Real.log q ≤ 2 * (1 - Real.sqrt q) + 2 * (1 - Real.sqrt q) ^ 2 := by
  have hq0 : 0 ≤ q := by linarith
  have hu : (1 / 2 : ℝ) ≤ Real.sqrt q := by
    have := Real.sq_sqrt hq0
    have := Real.sqrt_nonneg q
    nlinarith
  have h := neg_log_le_quadratic (Real.sqrt q) hu
  rw [Real.log_sqrt hq0] at h
  linarith

/-- A pointwise entropy-remainder bound that avoids discarding singular mass. -/
theorem neg_log_mix_le (q s θ : ℝ) (hq : 0 ≤ q) (hs : 0 < s)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    -Real.log ((1 - θ) * q + θ * s) ≤
      2 * (1 - Real.sqrt q) + 2 * (1 - Real.sqrt q) ^ 2 - Real.log (1 - θ) +
      4 * (1 - Real.sqrt q) ^ 2 * Real.log (1 / θ) + (-Real.log s + s - 1) := by
  have hθ : 0 < 1 - θ := by linarith
  have hL : 0 ≤ Real.log (1 / θ) := Real.log_nonneg (by
    rw [le_div_iff₀ hθ0]
    linarith)
  have hC : 0 ≤ -Real.log (1 - θ) := neg_nonneg.mpr (Real.log_nonpos hθ.le (by linarith))
  have hR : 0 ≤ -Real.log s + s - 1 := by linarith [Real.log_le_sub_one_of_pos hs]
  by_cases hq4 : (1 / 4 : ℝ) ≤ q
  · have hqpos : 0 < q := by linarith
    have hlog := Real.log_le_log (mul_pos hθ hqpos)
      (le_add_of_nonneg_right (mul_nonneg hθ0.le hs.le))
    rw [Real.log_mul hθ.ne' hqpos.ne'] at hlog
    have hbound := neg_log_le_sqrt_quadratic q hq4
    have hnonneg : 0 ≤ 4 * (1 - Real.sqrt q) ^ 2 * Real.log (1 / θ) := by positivity
    linarith
  · have hu0 := Real.sqrt_nonneg q
    have husq := Real.sq_sqrt hq
    have hu : Real.sqrt q < (1 / 2 : ℝ) := by nlinarith
    have hB : 1 ≤ 2 * (1 - Real.sqrt q) + 2 * (1 - Real.sqrt q) ^ 2 := by nlinarith
    have hsq : 1 ≤ 4 * (1 - Real.sqrt q) ^ 2 := by nlinarith
    have hLL := mul_le_mul_of_nonneg_right hsq hL
    have hlog := Real.log_le_log (mul_pos hθ0 hs)
      (le_add_of_nonneg_left (mul_nonneg hθ.le hq))
    rw [Real.log_mul hθ0.ne' hs.ne'] at hlog
    have hLi : Real.log (1 / θ) = -Real.log θ := by simp
    rw [hLi] at hLL ⊢
    nlinarith

end SqrtDiffusion.Probability
