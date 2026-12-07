import SqrtDiffusion.Predictor.DirectOperatorBounds
import SqrtDiffusion.Predictor.PicardJacobian
import SqrtDiffusion.Predictor.PicardResidual

/-!
# The deterministic Picard layer with the logarithmic Lebesgue constant

Discharges the real nodal operator bound `Λ` and the interpolant bound `ΛI` of
`DirectPicardContraction`, `PicardJacobian`, `NodalErrorStability`, and `PicardResidual` for the
actual direct operators, with `Λ = ΛI = 6 + 2 log N` (`J = N + 1` nodes) from
`DirectOperatorBounds.norm_directCoarseNodalIntegral_le_log`, `norm_integratedLobatto_le_log` and
`LebesgueConstant.norm_lobattoInterpolate_le_log`. The results are unconditional in the operator
bounds. The remaining hypotheses are the field-level ones (Lipschitz constant `L`, estimate errors,
analytic extensions), which the posterior modules supply.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Predictor

/-- The logarithmic Lebesgue constant `6 + 2 log N` used for the real nodal operator bounds. -/
def lebesgueLog (N : ℕ) : ℝ := 6 + 2 * Real.log N

theorem lebesgueLog_nonneg (N : ℕ) : 0 ≤ lebesgueLog N := by
  unfold lebesgueLog
  have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  linarith

theorem one_le_lebesgueLog (N : ℕ) : 1 ≤ lebesgueLog N := by
  have := lebesgueLog_nonneg N
  unfold lebesgueLog at *
  have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  linarith

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- The real nodal bound for the direct coarse integral, with `Λ = 6 + 2 log N`, in the form
used by the abstract theorems. -/
theorem directCoarse_nodal_bound_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    ∀ (v : Fin (N + 1) → Fin (N + 1) → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤
        lebesgueLog N * B * (u - s) := by
  intro v B hB hv u hu
  exact norm_directCoarseNodalIntegral_le_log hN s hh v
    (fun k => (pi_norm_le_iff_of_nonneg hB).mpr (hv k)) hu

/-- The real nodal bound for the direct fine integral, with `Λ = 6 + 2 log N`. -/
theorem directFine_nodal_bound_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    ∀ (v : Fin (N + 1) → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral (by omega : 2 ≤ N + 1) s h v u‖ ≤
        lebesgueLog N * B * (u - s) := by
  intro v B hB hv u hu
  have hΛ := lebesgueLog_nonneg N
  have := norm_integratedLobatto_le_log hN (a := s) (b := s + h) (by linarith) hu v
  refine this.trans ?_
  have hvB : ‖v‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr hv
  have : 0 ≤ u - s := by linarith [hu.1]
  have hΛ' : lebesgueLog N = 6 + 2 * Real.log N := rfl
  rw [← hΛ']
  gcongr

/-- The interpolant bound (Lebesgue constant) on every coarse panel. -/
theorem directCoarse_interpolant_bound_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    ∀ (i : Fin (N + 1)) (w : Fin (N + 1) → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ directCoarsePanel (N + 1) s h i,
        ‖lobattoInterpolate (by omega : 2 ≤ N + 1) (directCoarseEndpoint (N + 1) s h i.castSucc)
          (directCoarseEndpoint (N + 1) s h i.succ) w x‖ ≤ lebesgueLog N * B := by
  intro i w B hB hw x hx
  have := norm_lobattoInterpolate_le_log hN
    (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)) hx w
  refine this.trans ?_
  have hwB : ‖w‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr hw
  have hΛ := lebesgueLog_nonneg N
  exact mul_le_mul_of_nonneg_left hwB hΛ

/-- The interpolant bound (Lebesgue constant) on the fine interval. -/
theorem directFine_interpolant_bound_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    ∀ (w : Fin (N + 1) → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ Icc s (s + h),
        ‖lobattoInterpolate (by omega : 2 ≤ N + 1) s (s + h) w x‖ ≤ lebesgueLog N * B := by
  intro w B hB hw x hx
  have := norm_lobattoInterpolate_le_log hN (a := s) (b := s + h) (by linarith) hx w
  refine this.trans ?_
  have hwB : ‖w‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr hw
  exact mul_le_mul_of_nonneg_left hwB (lebesgueLog_nonneg N)

end Bounds

/-! ### Unconditional-in-the-operator statements -/

section Instantiated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- **Contraction of the stored coarse recursion** with `Λ = 6 + 2 log N`: for every `k` and `u`,
`‖Z^{[k+1]}(u) - Z^{[k]}(u)‖ ≤ κ^k Λ B₀ h`, `κ = (6 + 2 log N) h L`. -/
theorem directCoarsePicard_diff_le_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : E) (F : ℝ → E → E) {L B₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ i j, ‖directCoarseSamples (by omega : 2 ≤ N + 1) s h m F (directEulerCurve s z m) i j‖ ≤ B₀)
    (k : ℕ)
    (hLip : ∀ j, j < k → ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F j u)‖ ≤
        L * ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u -
          directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F j u‖) :
    ∀ u ∈ Icc s (s + h),
      ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (k + 1) u -
        directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u‖ ≤
        (lebesgueLog N * h * L) ^ k * (lebesgueLog N * B₀ * h) :=
  directCoarsePicard_diff_le _ s hh (lebesgueLog_nonneg N) (directCoarse_nodal_bound_log hN s hh)
    z m F hL hB₀0 hB₀ k hLip

/-- The contraction in the supremum norm with `Λ = 6 + 2 log N` (stored coarse recursion). -/
theorem directCoarsePicard_contraction_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : E) (F : ℝ → E → E) {L : ℝ} (hL : 0 ≤ L) (k : ℕ)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (k + 1) u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u)‖ ≤
        L * ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (k + 1) u -
          directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u‖) :
    segSup s h (fun u => directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (k + 2) u -
        directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (k + 1) u) ≤
      lebesgueLog N * h * L * segSup s h (fun u =>
        directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (k + 1) u -
          directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u) :=
  directCoarsePicard_contraction _ s hh (lebesgueLog_nonneg N) (directCoarse_nodal_bound_log hN s hh)
    z m F hL k hLip

/-- **Stability under nodal errors** for the stored coarse recursion, final candidate, with
`Λ = ΛI = 6 + 2 log N`; see `directCoarsePicard_final_stability`. -/
theorem directCoarsePicard_final_stability_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i j : Fin (N + 1)), ‖F' (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j))
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k
          (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j))) -
      F (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j))
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k
          (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u)‖ ≤
        L * ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k u -
          directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u‖)
    (hκ : lebesgueLog N * h * L < 1) (K : ℕ) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' (K + 1) u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤
        L * (((Real.exp h - 1) * ε + lebesgueLog N * h * (1 + Real.exp h) * ε) /
          (1 - lebesgueLog N * h * L))) ∧
    (∀ (i : Fin (N + 1)) {u : ℝ}, u ∈ directCoarsePanel (N + 1) s h i →
      ∃ d' d : E,
        HasDerivWithinAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' (K + 1)) d'
          (directCoarsePanel (N + 1) s h i) u ∧
        HasDerivWithinAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d
          (directCoarsePanel (N + 1) s h i) u ∧
        ‖d' - d‖ ≤ Real.exp h * ε + lebesgueLog N * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + lebesgueLog N * h * (1 + Real.exp h) * ε) /
            (1 - lebesgueLog N * h * L)))) :=
  directCoarsePicard_final_stability _ s hh (lebesgueLog_nonneg N) (directCoarse_nodal_bound_log hN s hh)
    (directCoarse_interpolant_bound_log hN s hh) z m m' F F' hL hε hm hest hLip hκ K

/-- The simplified `≲ ε` form of the same stability: for `h ≤ 1/2` and `Λ h L ≤ 1/4`,
`sup_k ‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ (4/3)(2 + 3Λ) h ε` with `Λ = 6 + 2 log N`. -/
theorem directCoarsePicard_stability_simple_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i j : Fin (N + 1)), ‖F' (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j))
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k
          (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j))) -
      F (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j))
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k
          (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u)‖ ≤
        L * ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k u -
          directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u‖)
    (hκ : lebesgueLog N * h * L ≤ 1 / 4) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k u -
        directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u‖ ≤
        4 / 3 * (2 + 3 * lebesgueLog N) * h * ε :=
  directCoarsePicard_stability_simple _ s hh hh2 (lebesgueLog_nonneg N)
    (directCoarse_nodal_bound_log hN s hh) z m m' F F' hL hε hm hest hLip hκ k

/-- Simplified final-candidate stability with `Λ = ΛI = 6 + 2 log N`: the candidate means differ by
at most `(5/3) ε` and the derivatives by at most `(2 + 5 (6 + 2 log N)) ε`. -/
theorem directCoarsePicard_final_stability_simple_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i j : Fin (N + 1)), ‖F' (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j))
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k
          (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j))) -
      F (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j))
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k
          (directCoarseNode (by omega : 2 ≤ N + 1) s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u)‖ ≤
        L * ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' k u -
          directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F k u‖)
    (hκ : lebesgueLog N * h * L ≤ 1 / 4) (K : ℕ) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' (K + 1) u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤ 5 / 3 * ε) ∧
    (∀ (i : Fin (N + 1)) {u : ℝ}, u ∈ directCoarsePanel (N + 1) s h i →
      ∃ d' d : E,
        HasDerivWithinAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m' F' (K + 1)) d'
          (directCoarsePanel (N + 1) s h i) u ∧
        HasDerivWithinAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d
          (directCoarsePanel (N + 1) s h i) u ∧
        ‖d' - d‖ ≤ (2 + 5 * lebesgueLog N) * ε) :=
  directCoarsePicard_final_stability_simple _ s hh hh2 (one_le_lebesgueLog N)
    (lebesgueLog_nonneg N) (directCoarse_nodal_bound_log hN s hh)
    (directCoarse_interpolant_bound_log hN s hh) z m m' F F' hL hε hm hest hLip hκ K

/-- Jacobian deviation `𝒜_k ≲ hL + κ` for the stored coarse recursion with `Λ = 6 + 2 log N`
(operator norm): `‖D_z Z^{[k]} - I‖ ≤ (8/3) h L + 4 κ` for `h ≤ 1/2`, `κ = Λ h L ≤ 1/4`. -/
theorem norm_picardJacobian_coarse_sub_one_le_log (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) {L : ℝ} (hL : 0 ≤ L) (z : E) (F : ℝ → E → E) (C : ℝ → E → E →L[ℝ] E)
    (hCs : ‖C s z‖ ≤ L)
    (hC : ∀ k (p : Fin (N + 1) × Fin (N + 1)),
      ‖C (directCoarseNode (by omega : 2 ≤ N + 1) s h p)
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z (F s z) F k
          (directCoarseNode (by omega : 2 ≤ N + 1) s h p))‖ ≤ L)
    (hκ : lebesgueLog N * h * L ≤ 1 / 4) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖picardJacobian (directCoarseNode (by omega : 2 ≤ N + 1) s h)
        (directCoarseCoeff (by omega : 2 ≤ N + 1) s h) s z F C k u - 1‖ ≤
        8 / 3 * h * L + 4 * (lebesgueLog N * h * L) :=
  norm_picardJacobian_coarse_sub_one_le_simple _ s hh hh2 (lebesgueLog_nonneg N) hL
    (directCoarse_nodal_bound_log hN s hh) z F C hCs hC hκ k

/-- **Final residual of the coarse candidate** with `Λ = 6 + 2 log N`: see
`directCoarsePredictor_residual_le`. -/
theorem directCoarsePredictor_residual_le_log {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : V) (F : ℝ → V → V) {L B₀ ρ M δ₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ i j, ‖directCoarseSamples (by omega : 2 ≤ N + 1) s h m F (directEulerCurve s z m) i j‖ ≤ B₀)
    (K : ℕ)
    (hLip : ∀ j, j ≤ K → ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u) -
        F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F j u)‖ ≤
        L * ‖directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (j + 1) u -
          directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F j u‖)
    (hρ : 1 < ρ)
    (hg : ∀ i : Fin (N + 1), ∃ g : ℂ → V,
      (∀ t ∈ directCoarsePanel (N + 1) s h i, g (t : ℂ) = directCenteredField F s m
        (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F K) t) ∧
      AnalyticOnBernsteinEllipse (directCoarseEndpoint (N + 1) s h i.castSucc)
        (directCoarseEndpoint (N + 1) s h i.succ) ρ M g)
    (hstart : ∀ u ∈ directCoarseStartupInterval (N + 1) s h,
      ‖Real.exp (u - s) • m - F u (directEulerCurve s z m u)‖ ≤ δ₀) :
    (∀ i : Fin (N + 1), ∀ u ∈ directCoarsePanel (N + 1) s h i, ∀ d : V,
      HasDerivWithinAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d
        (directCoarsePanel (N + 1) s h i) u →
      ‖d - F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤
        picardResidualBound N M ρ (lebesgueLog N * h * L) B₀ K) ∧
    (∀ u ∈ directCoarseStartupInterval (N + 1) s h, ∀ d : V,
      HasDerivWithinAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d
        (directCoarseStartupInterval (N + 1) s h) u →
      ‖d - F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤ δ₀) ∧
    (∀ u ∈ Icc s (s + h), ∀ d : V,
      HasDerivAt (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1)) d u →
      ‖d - F u (directCoarsePicard (by omega : 2 ≤ N + 1) s h z m F (K + 1) u)‖ ≤
        max δ₀ (picardResidualBound N M ρ (lebesgueLog N * h * L) B₀ K)) :=
  directCoarsePredictor_residual_le hN s hh (lebesgueLog_nonneg N)
    (directCoarse_nodal_bound_log hN s hh) z m F hL hB₀0 hB₀ K hLip hρ hg hstart

end Instantiated

end SqrtDiffusion.Predictor
