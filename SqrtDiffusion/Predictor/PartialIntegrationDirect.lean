import SqrtDiffusion.Predictor.PartialIntegration
import SqrtDiffusion.Predictor.DirectOperatorBounds

/-!
# Log-free real nodal bound for the direct integrated operator

`eq:integrated-picard-nodal-bounds`, first line, of `lem:integrated-picard`:
`|(𝒰^int f)(u)| ≲ (u - s) ‖f‖_nodes` for `s ≤ u ≤ s + h` and arbitrary nodal data, **without**
the logarithmic Lebesgue factor `6 + 2 log N` of `DirectOperatorBounds`
(`norm_directCoarseNodalIntegral_le_log`).  The ingredient is the log-free partial-integration
estimate `norm_integratedLobatto_le_two_mul` (`PartialIntegration`):
each completed panel contributes at most `2 B` times its width, and the current panel at most
`2 B` times its width, which is at most `u - s`.  The explicit constant is `4`.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The completed-panel prefix is at most `2 B` times the total length `(2^i - 1) τ_0` of the
preceding panels, when the nodal data of those panels are bounded by `B`. -/
theorem norm_directCoarseIntegralPrefix_le_two_mul {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → E) (i : Fin (N + 1)) {B : ℝ}
    (hB : ∀ k : Fin (N + 1), k < i → ‖v k‖ ≤ B) :
    ‖directCoarseIntegralPrefix (by omega : 2 ≤ N + 1) s h v i‖ ≤
      2 * B * ((2 ^ (i : ℕ) - 1) * directCoarseStartup (N + 1) h) := by
  unfold directCoarseIntegralPrefix primitivePrefix
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k : Fin (N + 1), ‖(if k < i then
        directCoarsePanelPrimitive (by omega : 2 ≤ N + 1) s h v k
          (directCoarseEndpoint (N + 1) s h k.succ) -
        directCoarsePanelPrimitive (by omega : 2 ≤ N + 1) s h v k
          (directCoarseEndpoint (N + 1) s h k.castSucc)
        else 0)‖ ≤
      2 * B * directCoarseStartup (N + 1) h * (if k < i then (2 : ℝ) ^ (k : ℕ) else 0) := by
    intro k
    by_cases hk : k < i
    · simp only [hk, ↓reduceIte, directCoarsePanelPrimitive_self, sub_zero]
      have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh k)
      have hmem : directCoarseEndpoint (N + 1) s h k.succ ∈
          Icc (directCoarseEndpoint (N + 1) s h k.castSucc)
            (directCoarseEndpoint (N + 1) s h k.succ) := ⟨hab.le, le_rfl⟩
      have h' := norm_integratedLobatto_le_two_mul_of_le hN hab hmem (v k) (hB k hk)
      refine h'.trans ?_
      have hd : directCoarseEndpoint (N + 1) s h k.succ -
          directCoarseEndpoint (N + 1) s h k.castSucc =
          2 ^ (k : ℕ) * directCoarseStartup (N + 1) h := directCoarsePanel_width (N + 1) s h k
      rw [hd]; exact le_of_eq (by ring)
    · simp [hk]
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [← Finset.mul_sum, sum_ite_lt_two_pow]
  apply le_of_eq
  ring

/-- **Log-free real nodal bound on one panel**: if `‖v k‖ ≤ B` for the panels `k ≤ i` and
`u ∈ I_i`, then `‖(𝒰^int f)(u)‖ ≤ 4 B (u - s)`. -/
theorem norm_directCoarseNodalIntegral_le_four_mul_of_mem_panel {N : ℕ} (hN : 0 < N) (s : ℝ)
    {h : ℝ} (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → E) (i : Fin (N + 1)) {B : ℝ}
    (hB : ∀ k : Fin (N + 1), k ≤ i → ‖v k‖ ≤ B)
    {u : ℝ} (hu : u ∈ directCoarsePanel (N + 1) s h i) :
    ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤ 4 * B * (u - s) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB i le_rfl)
  have hτ := directCoarseStartup_pos (N + 1) hh
  rw [directCoarseNodalIntegral_on_panel _ s hh v i hu]
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
  have h1 := norm_directCoarseIntegralPrefix_le_two_mul hN s hh v i
    (fun k hk => hB k hk.le)
  have h2 : ‖directCoarsePanelPrimitive (by omega : 2 ≤ N + 1) s h v i u‖ ≤
      2 * (directCoarseEndpoint (N + 1) s h i.succ -
        directCoarseEndpoint (N + 1) s h i.castSucc) * B :=
    norm_integratedLobatto_le_two_mul_of_le hN hab hu (v i) (hB i le_rfl)
  have hleft : directCoarseEndpoint (N + 1) s h i.castSucc =
      s + 2 ^ (i : ℕ) * directCoarseStartup (N + 1) h := by
    simp [directCoarseEndpoint]
  have hd : directCoarseEndpoint (N + 1) s h i.succ - directCoarseEndpoint (N + 1) s h i.castSucc =
      2 ^ (i : ℕ) * directCoarseStartup (N + 1) h := directCoarsePanel_width (N + 1) s h i
  have hu1 : s + 2 ^ (i : ℕ) * directCoarseStartup (N + 1) h ≤ u := by
    rw [← hleft]; exact hu.1
  set w : ℝ := 2 ^ (i : ℕ) * directCoarseStartup (N + 1) h with hw
  have hw0 : 0 < w := by positivity
  have h3 : (2 ^ (i : ℕ) - 1) * directCoarseStartup (N + 1) h ≤ w := by
    rw [hw]; exact mul_le_mul_of_nonneg_right (by linarith) hτ.le
  rw [hd] at h2
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h4 : 2 * B * ((2 ^ (i : ℕ) - 1) * directCoarseStartup (N + 1) h) ≤ 2 * B * w :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  nlinarith

/-- **Log-free real nodal bound** (`eq:integrated-picard-nodal-bounds`, first line, with the
explicit constant `4`): for every `u ∈ [s, s + h]`, `‖(𝒰^int f)(u)‖ ≤ 4 ‖f‖_nodes (u - s)`. -/
theorem norm_directCoarseNodalIntegral_le_four_mul {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → E) {B : ℝ}
    (hB : ∀ k : Fin (N + 1), ‖v k‖ ≤ B) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤ 4 * B * (u - s) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, by omega⟩)
  by_cases hs : u ≤ s + directCoarseStartup (N + 1) h
  · rw [directCoarseNodalIntegral_of_le_startup _ s hh v hs, norm_zero]
    have : 0 ≤ u - s := by linarith [hu.1]
    positivity
  · have hmem : u ∈ Icc (s + directCoarseStartup (N + 1) h) (s + h) :=
      ⟨(not_le.mp hs).le, hu.2⟩
    rw [← iUnion_directCoarsePanel (by omega : 2 ≤ N + 1) s hh, mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact norm_directCoarseNodalIntegral_le_four_mul_of_mem_panel hN s hh v i (fun k _ => hB k) hi

/-- In terms of the nodal norm `‖f‖_nodes = max_k ‖v k‖` (Pi norm of the stacked nodal data). -/
theorem norm_directCoarseNodalIntegral_le_four_mul_pi {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (v : Fin (N + 1) → Fin (N + 1) → E) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤ 4 * ‖v‖ * (u - s) :=
  norm_directCoarseNodalIntegral_le_four_mul hN s hh v (fun k => norm_le_pi_norm v k) hu

end SqrtDiffusion.Predictor
