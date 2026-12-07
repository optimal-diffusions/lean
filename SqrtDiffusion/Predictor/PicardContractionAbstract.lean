import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential

/-!
# Abstract Picard contraction, stability, and the mean value inequality

This module is the operator-level (posterior-free) layer of
`lem:picard-contraction`(b) and `lem:picard-error-stability`.
Nothing is assumed about posteriors. The only inputs are

* a linear operator `𝒰` from data to curves with a norm bound `‖𝒰 g‖ ≤ A ‖g‖`
  (in the manuscript `A = A_U h`; the norms are arbitrary, so the same statement covers the real
  nodal norm and the analytic norm `‖·‖_ρ`);
* a centered-field map `Φ` with a Lipschitz bound `L` *along the sequence of iterates*, which is
  exactly what the covariance bound `|C_u| ≤ L` gives through the segment mean value inequality;
* geometric-sum bookkeeping that is uniform in the iteration count.

The segment mean value inequality `norm_sub_le_of_hasFDerivAt_segment` converts a bound `‖C‖ ≤ L` on
a Fréchet derivative along a segment into the Lipschitz hypothesis. No `≲_log` is used: all
constants are explicit.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Predictor

/-! ### Numerical recurrences -/

/-- A recurrence `x_{k+1} ≤ c + κ x_k` with `x_0 ≤ c/(1-κ)` stays below `c/(1-κ)` for every `k`. -/
theorem le_of_affine_recurrence {x : ℕ → ℝ} {c κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (h0 : x 0 ≤ c / (1 - κ)) (hstep : ∀ k, x (k + 1) ≤ c + κ * x k) :
    ∀ k, x k ≤ c / (1 - κ) := by
  have hpos : 0 < 1 - κ := by linarith
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    calc x (k + 1) ≤ c + κ * x k := hstep k
      _ ≤ c + κ * (c / (1 - κ)) := by gcongr
      _ = c / (1 - κ) := by field_simp; ring

/-- The affine recurrence with `κ ≤ 1/4` gives the bound `(4/3) c`, uniformly in `k`. -/
theorem le_four_thirds_of_affine_recurrence {x : ℕ → ℝ} {c κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 4)
    (hc : 0 ≤ c) (h0 : x 0 ≤ c) (hstep : ∀ k, x (k + 1) ≤ c + κ * x k) :
    ∀ k, x k ≤ 4 / 3 * c := by
  intro k
  have hκ1 : κ < 1 := by linarith
  have hpos : 0 < 1 - κ := by linarith
  have hle : c / (1 - κ) ≤ 4 / 3 * c := by
    rw [div_le_iff₀ hpos]
    nlinarith
  refine (le_of_affine_recurrence hκ0 hκ1 ?_ hstep k).trans hle
  refine h0.trans ?_
  rw [le_div_iff₀ hpos]
  nlinarith

/-- A ratio bound `a_{k+1} ≤ κ a_k` gives `a_k ≤ κ^k a_0`. -/
theorem le_pow_mul_of_ratio {a : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ k, a (k + 1) ≤ κ * a k) : ∀ k, a k ≤ κ ^ k * a 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc a (k + 1) ≤ κ * a k := h k
      _ ≤ κ * (κ ^ k * a 0) := by gcongr
      _ = κ ^ (k + 1) * a 0 := by ring

/-- Geometric-sum consequence, uniform in the iteration count: if consecutive differences of a
sequence in a normed space are at most `κ^k A`, then `‖z_n - z_m‖ ≤ κ^m A/(1-κ)` for `m ≤ n`. -/
theorem norm_sub_le_of_geometric_differences {X : Type*} [NormedAddCommGroup X] {z : ℕ → X}
    {κ A : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hA : 0 ≤ A)
    (hd : ∀ k, ‖z (k + 1) - z k‖ ≤ κ ^ k * A) {m n : ℕ} (hmn : m ≤ n) :
    ‖z n - z m‖ ≤ κ ^ m * A / (1 - κ) := by
  have hstep : ∀ n, m ≤ n → ‖z n - z m‖ ≤ (κ ^ m - κ ^ n) / (1 - κ) * A := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      calc ‖z (n + 1) - z m‖ = ‖(z (n + 1) - z n) + (z n - z m)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z (n + 1) - z n‖ + ‖z n - z m‖ := norm_add_le _ _
        _ ≤ κ ^ n * A + (κ ^ m - κ ^ n) / (1 - κ) * A := add_le_add (hd n) ih
        _ = (κ ^ m - κ ^ (n + 1)) / (1 - κ) * A := by
          have : 1 - κ ≠ 0 := by linarith
          field_simp
          ring
  refine (hstep n hmn).trans ?_
  have hpos : 0 < 1 - κ := by linarith
  calc (κ ^ m - κ ^ n) / (1 - κ) * A ≤ κ ^ m / (1 - κ) * A := by
        have := pow_nonneg hκ0 n
        gcongr
        linarith
    _ = κ ^ m * A / (1 - κ) := by ring

/-- Uniform bound in the case `κ ≤ 1/4`. -/
theorem norm_sub_le_four_thirds_of_geometric_differences {X : Type*} [NormedAddCommGroup X]
    {z : ℕ → X} {κ A : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 4) (hA : 0 ≤ A)
    (hd : ∀ k, ‖z (k + 1) - z k‖ ≤ κ ^ k * A) (n : ℕ) :
    ‖z n - z 0‖ ≤ 4 / 3 * A := by
  have h := norm_sub_le_of_geometric_differences hκ0 (by linarith) hA hd (Nat.zero_le n)
  have hpos : 0 < 1 - κ := by linarith
  refine h.trans ?_
  rw [pow_zero, one_mul, div_le_iff₀ hpos]
  nlinarith

/-- `e^h ≤ 1 + 2h` for `0 ≤ h ≤ 1/2`. -/
theorem exp_le_one_add_two_mul {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) :
    Real.exp h ≤ 1 + 2 * h := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  · have hlt := Real.exp_bound_div_one_sub_of_interval' hpos (by linarith)
    have : 1 / (1 - h) ≤ 1 + 2 * h := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- `0 ≤ e^h - 1 ≤ 2h` for `0 ≤ h ≤ 1/2`. -/
theorem exp_sub_one_le_two_mul {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) :
    Real.exp h - 1 ≤ 2 * h := by
  linarith [exp_le_one_add_two_mul h0 h1]

/-! ### The segment mean value inequality -/

section MeanValue

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The consequence of a covariance bound used by the contraction. If `f` has Fréchet derivative
`C w` (the covariance, `Dm_u = C_u`) at every point `w` of the segment `[x, y]` with
`‖C w‖ ≤ L` in the operator norm, then `‖f y - f x‖ ≤ L ‖y - x‖`. -/
theorem norm_sub_le_of_hasFDerivAt_segment {f : E → G} {C : E → E →L[ℝ] G} {L : ℝ} {x y : E}
    (hf : ∀ w ∈ segment ℝ x y, HasFDerivAt f (C w) w)
    (hC : ∀ w ∈ segment ℝ x y, ‖C w‖ ≤ L) :
    ‖f y - f x‖ ≤ L * ‖y - x‖ :=
  (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (hf w hw).hasFDerivWithinAt) hC (left_mem_segment ℝ x y)
    (right_mem_segment ℝ x y)

/-- The Lipschitz hypothesis used by the contraction, from a covariance bound: for every `u` of an
index set `I`, if `F u` has Fréchet derivative `C u w` (the identity `Dm_u = C_u`) at each point of the
segment between the two iterates `Y u` and `Y' u`, and `‖C u w‖ ≤ L` there (the covariance bound
on the connecting segments), then `F u` is `L`-Lipschitz between them. -/
theorem lipschitz_along_iterates_of_covariance_bound {I : Set ℝ} {F : ℝ → E → G}
    {C : ℝ → E → E →L[ℝ] G} {L : ℝ} {Y Y' : ℝ → E}
    (hF : ∀ u ∈ I, ∀ w ∈ segment ℝ (Y u) (Y' u), HasFDerivAt (F u) (C u w) w)
    (hC : ∀ u ∈ I, ∀ w ∈ segment ℝ (Y u) (Y' u), ‖C u w‖ ≤ L) :
    ∀ u ∈ I, ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖ :=
  fun u hu => norm_sub_le_of_hasFDerivAt_segment (hF u hu) (hC u hu)

end MeanValue

/-! ### Abstract contraction (operator version) -/

section Abstract

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- **Abstract exact-score contraction** (`lem:picard-contraction`(b), operator form).

`z` is a Picard sequence `z_{k+1} = Z^E + 𝒰 (Φ z_k)` with a *linear* operator `𝒰 : D → X`
(`‖𝒰 g‖ ≤ A ‖g‖`, `A = A_U h`) and centered-field map `Φ : X → D`, Lipschitz with constant `L` along
consecutive iterates. Then each difference is `A L` times the previous one. The Euler term `E0`
cancels. Different norms on `X` and `D` are allowed (e.g. `‖·‖_ρ` and the nodal norm). -/
theorem abstract_picard_contraction (U : D →ₗ[ℝ] X) (Φ : X → D) (E0 : X) (z : ℕ → X)
    (hz : ∀ k, z (k + 1) = E0 + U (Φ (z k))) {A L : ℝ}
    (hU : ∀ g, ‖U g‖ ≤ A * ‖g‖)
    (hΦ : ∀ k, ‖Φ (z (k + 1)) - Φ (z k)‖ ≤ L * ‖z (k + 1) - z k‖) (hA : 0 ≤ A) (k : ℕ) :
    ‖z (k + 2) - z (k + 1)‖ ≤ A * L * ‖z (k + 1) - z k‖ := by
  have h : z (k + 2) - z (k + 1) = U (Φ (z (k + 1)) - Φ (z k)) := by
    rw [map_sub, hz (k + 1), hz k]; abel
  rw [h]
  calc ‖U (Φ (z (k + 1)) - Φ (z k))‖ ≤ A * ‖Φ (z (k + 1)) - Φ (z k)‖ := hU _
    _ ≤ A * (L * ‖z (k + 1) - z k‖) := by gcongr; exact hΦ k
    _ = A * L * ‖z (k + 1) - z k‖ := by ring

/-- Geometric decay of the differences and its sums, uniform in the iteration count, for the
abstract Picard sequence. `A₀` bounds the first difference `‖z₁ - z₀‖`. -/
theorem abstract_picard_geometric (U : D →ₗ[ℝ] X) (Φ : X → D) (E0 : X) (z : ℕ → X)
    (hz : ∀ k, z (k + 1) = E0 + U (Φ (z k))) {A L A₀ : ℝ}
    (hU : ∀ g, ‖U g‖ ≤ A * ‖g‖)
    (hΦ : ∀ k, ‖Φ (z (k + 1)) - Φ (z k)‖ ≤ L * ‖z (k + 1) - z k‖) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (h0 : ‖z 1 - z 0‖ ≤ A₀) :
    (∀ k, ‖z (k + 1) - z k‖ ≤ (A * L) ^ k * A₀) ∧
    (A * L ≤ 1 / 4 → ∀ n, ‖z n - z 0‖ ≤ 4 / 3 * A₀) := by
  have hκ : 0 ≤ A * L := mul_nonneg hA hL
  have hA₀ : 0 ≤ A₀ := (norm_nonneg _).trans h0
  have hd : ∀ k, ‖z (k + 1) - z k‖ ≤ (A * L) ^ k * A₀ := by
    have := le_pow_mul_of_ratio (a := fun k => ‖z (k + 1) - z k‖) hκ
      (fun k => abstract_picard_contraction U Φ E0 z hz hU hΦ hA k)
    intro k
    exact (this k).trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg hκ k))
  exact ⟨hd, fun h => norm_sub_le_four_thirds_of_geometric_differences hκ h hA₀ hd⟩

/-- **Abstract stability under nodal errors** (`lem:picard-error-stability`, operator form).
Two Picard sequences with the same linear operator `𝒰`, base curves `E0, Ê0`, and centered-field
maps `Φ, Φ̂`. If `‖Ê0 - E0‖ ≤ e₀` (the Euler-initial error) and the centered data satisfy
`‖Φ̂ ẑ_k - Φ z_k‖ ≤ e + L ‖ẑ_k - z_k‖` (estimate error `e` plus the change of the exact field),
then, with `κ = A L < 1`, `‖ẑ_k - z_k‖ ≤ (e₀ + A e)/(1 - κ)` for every `k`. -/
theorem abstract_picard_stability (U : D →ₗ[ℝ] X) (Φ Φ' : X → D) (E0 E0' : X)
    (z z' : ℕ → X) (hz : ∀ k, z (k + 1) = E0 + U (Φ (z k)))
    (hz' : ∀ k, z' (k + 1) = E0' + U (Φ' (z' k))) (h00 : z' 0 - z 0 = E0' - E0)
    {A L e e₀ : ℝ} (hU : ∀ g, ‖U g‖ ≤ A * ‖g‖) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hE : ‖E0' - E0‖ ≤ e₀) (he : 0 ≤ e)
    (hΦ : ∀ k, ‖Φ' (z' k) - Φ (z k)‖ ≤ e + L * ‖z' k - z k‖) (hκ : A * L < 1) :
    ∀ k, ‖z' k - z k‖ ≤ (e₀ + A * e) / (1 - A * L) := by
  have hκ0 : 0 ≤ A * L := mul_nonneg hA hL
  have he₀ : 0 ≤ e₀ := (norm_nonneg _).trans hE
  refine le_of_affine_recurrence (x := fun k => ‖z' k - z k‖) hκ0 hκ ?_ ?_
  · rw [h00]
    refine hE.trans ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hA he]
  · intro k
    have h : z' (k + 1) - z k.succ = (E0' - E0) + U (Φ' (z' k) - Φ (z k)) := by
      rw [map_sub, hz' k, hz k]; abel
    show ‖z' (k + 1) - z (k + 1)‖ ≤ (e₀ + A * e) + A * L * ‖z' k - z k‖
    rw [h]
    calc ‖(E0' - E0) + U (Φ' (z' k) - Φ (z k))‖ ≤ ‖E0' - E0‖ + ‖U (Φ' (z' k) - Φ (z k))‖ :=
          norm_add_le _ _
      _ ≤ e₀ + A * (e + L * ‖z' k - z k‖) :=
          add_le_add hE ((hU _).trans (by gcongr; exact hΦ k))
      _ = (e₀ + A * e) + A * L * ‖z' k - z k‖ := by ring

end Abstract

end SqrtDiffusion.Predictor
