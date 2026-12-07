import SqrtDiffusion.Algorithm.DirectApprox.DirApproxEndpoints
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxFineStability

/-!
# Log-free instantiation of the estimated nodal-error stability

The generic statements of `DirApproxStability.lean`, `DirApproxEndpoints.lean`, and
`DirApproxFineStability.lean` take the real operator bound `hΛ` (`‖𝒰 v (u)‖ ≤ Λ B h`) as a hypothesis.
Here it is proved, with explicit absolute constants:

* coarse step (`J = N + 1` panels): `Λ = 4`, from `norm_directCoarseNodalIntegral_le_four_mul`
  (`‖𝒰 v (u)‖ ≤ 4 B (u - s) ≤ 4 B h`);
* single-panel fine step: `Λ = 2`, from `norm_integratedLobatto_le_two_mul`
  (`‖𝒰 v (u)‖ ≤ 2 (b - a) ‖v‖ = 2 h ‖v‖`).

The interpolant constant of the derivative statements is the Lebesgue constant
`ΛI = lebesgueLog N = 6 + 2 log N` (`directCoarse_interpolant_bound_log`,
`directFine_interpolant_bound_log`).  `hJ : 2 ≤ N + 1` is the trivial inequality, taken as an argument
only to avoid repeating its proof in every statement.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Algorithm.DirectApprox

open SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- **Log-free real nodal bound for the coarse step, `h`-form, `Λ = 4`.** -/
theorem dirApproxCoarse_opBound_logfree (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ}
    (hh : 0 < h) :
    ∀ (v : Fin (N + 1) → Fin (N + 1) → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ 4 * B * h := by
  intro v B hB hv u hu
  have h1 := norm_directCoarseNodalIntegral_le_four_mul hN s hh v
    (fun k => (pi_norm_le_iff_of_nonneg hB).mpr (hv k)) hu
  have hus : u - s ≤ h := by linarith [hu.2]
  refine h1.trans ?_
  nlinarith

/-- **Log-free real nodal bound for the single-panel fine step, `h`-form, `Λ = 2`.** -/
theorem dirApproxFine_opBound_logfree (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ}
    (hh : 0 < h) :
    ∀ (v : Fin (N + 1) → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ 2 * B * h := by
  intro v B hB hv u hu
  have h1 := norm_integratedLobatto_le_two_mul hN (a := s) (b := s + h) (by linarith) hu v
  have hvB : ‖v‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr hv
  refine h1.trans ?_
  have : s + h - s = h := by ring
  rw [this]
  nlinarith

/-! ### Coarse step with `Λ = 4`, `ΛI = 6 + 2 log N` -/

section Coarse

variable (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ} (hh : 0 < h)
  (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ}

include hN hh in
/-- **Iterate stability, coarse, `Λ = 4`, `UpTo n`**: for `k ≤ n` and `4 h L < 1`,
`‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ ((e^h - 1) ε + 4 h (1 + e^h) ε)/(1 - 4 h L)`. -/
theorem dirApproxCoarsePicard_stability_logfree_upTo (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L < 1) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖ ≤
        ((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L) :=
  dirApproxCoarsePicard_stability_upTo hJ s hh (by norm_num) (dirApproxCoarse_opBound_logfree hN hJ s hh)
    z m m' F F' hL hε hm n hest hLip hκ

include hN hh in
/-- **Simple form, coarse, `Λ = 4`**: for `h ≤ 1/2` and `4 h L ≤ 1/4`,
`‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ (56/3) h ε` for `k ≤ n`. -/
theorem dirApproxCoarsePicard_stability_simple_logfree_upTo (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hh2 : h ≤ 1 / 2) (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L ≤ 1 / 4) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖ ≤
        56 / 3 * h * ε := by
  intro k hk u hu
  refine (dirApproxCoarsePicard_stability_simple_upTo hJ s hh (by norm_num)
    (dirApproxCoarse_opBound_logfree hN hJ s hh) z m m' F F' hL hε hh2 hm n hest hLip hκ k hk u
    hu).trans (le_of_eq ?_)
  ring

include hN hh in
/-- **Nodal data difference, coarse, `Λ = 4`** (simple regime): for the rounds `k < n` every nodal row
of the estimated data differs from the exact-score data by at most `5 ε` (hence by at most `7 ε`). -/
theorem dirApproxCoarseSamples_row_sub_le_five (hL : 0 ≤ L) (hε : 0 ≤ ε) (hh2 : h ≤ 1 / 2)
    (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L ≤ 1 / 4) :
    ∀ k < n, ∀ i : Fin (N + 1),
      ‖directCoarseSamples hJ s h m' (F' k) (dirApproxCoarsePicard hJ s h z m' F' k) i -
        directCoarseSamples hJ s h m F (directCoarsePicard hJ s h z m F k) i‖ ≤ 5 * ε := by
  intro k hk i
  have hD := dirApproxCoarsePicard_stability_simple_logfree_upTo hN hJ s hh z m m' F F' hL hε hh2 hm n
    hest hLip hκ k hk.le
  refine (dirApproxCoarseSamples_row_sub_le hJ s hh m m' F (F' k) hL hm _ _ (hest k hk)
    (hLip k hk) hD i).trans ?_
  exact dirApprox_nodal_bound_simple (by norm_num) hh.le hh2 hL hε hκ (le_of_eq (by ring))

include hN hh in
/-- **Final-candidate stability, coarse, `Λ = 4`, `ΛI = 6 + 2 log N`** (`eq:picard-error-stability`):
with `4 h L < 1`, the candidate means differ by at most `L D*` and the within-panel derivatives by at most
`e^h ε + (6 + 2 log N)((1 + e^h) ε + L D*)`, where
`D* = ((e^h - 1) ε + 4 h (1 + e^h) ε)/(1 - 4 h L)`. -/
theorem dirApproxCoarsePicard_final_stability_logfree (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L < 1) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' (K + 1) u) -
        F u (directCoarsePicard hJ s h z m F (K + 1) u)‖ ≤
        L * (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L))) ∧
    (∀ (i : Fin (N + 1)) {u : ℝ}, u ∈ directCoarsePanel (N + 1) s h i →
      ∃ d' d : E,
        HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) d'
          (directCoarsePanel (N + 1) s h i) u ∧
        HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d
          (directCoarsePanel (N + 1) s h i) u ∧
        ‖d' - d‖ ≤ Real.exp h * ε + lebesgueLog N * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L)))) :=
  dirApproxCoarsePicard_final_stability hJ s hh (by norm_num)
    (dirApproxCoarse_opBound_logfree hN hJ s hh) (directCoarse_interpolant_bound_log hN s hh)
    z m m' F F' hL hε hm K hest hLip hκ

include hN hh in
/-- **Simple final-candidate stability, coarse, `Λ = 4`**: for `h ≤ 1/2`, `4 h L ≤ 1/4`, the candidate
means differ by at most `(5/3) ε` and the within-panel derivatives by at most
`(2 + 5 (6 + 2 log N)) ε`. -/
theorem dirApproxCoarsePicard_final_stability_simple_logfree (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hh2 : h ≤ 1 / 2) (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L ≤ 1 / 4) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' (K + 1) u) -
        F u (directCoarsePicard hJ s h z m F (K + 1) u)‖ ≤ 5 / 3 * ε) ∧
    (∀ (i : Fin (N + 1)) {u : ℝ}, u ∈ directCoarsePanel (N + 1) s h i →
      ∃ d' d : E,
        HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) d'
          (directCoarsePanel (N + 1) s h i) u ∧
        HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d
          (directCoarsePanel (N + 1) s h i) u ∧
        ‖d' - d‖ ≤ (2 + 5 * lebesgueLog N) * ε) :=
  dirApproxCoarsePicard_final_stability_simple hJ s hh hh2 (by norm_num) (lebesgueLog_nonneg N)
    (dirApproxCoarse_opBound_logfree hN hJ s hh) (directCoarse_interpolant_bound_log hN s hh)
    z m m' F F' hL hε hm K hest hLip hκ

include hN hh in
/-- **Both one-sided derivatives at shared panel endpoints, coarse, `Λ = 4`**: they differ from the exact
ones by at most `ε + L D*`, `D* = ((e^h - 1) ε + 4 h (1 + e^h) ε)/(1 - 4 h L)`. -/
theorem dirApproxCoarsePicard_join_stability_logfree (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L < 1) (i j : Fin (N + 1)) (hij : (j : ℕ) = (i : ℕ) + 1) :
    let t := directCoarseEndpoint (N + 1) s h i.succ
    HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1))
      (F' K t (dirApproxCoarsePicard hJ s h z m' F' K t)) (Iic t) t ∧
    HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1))
      (F' K t (dirApproxCoarsePicard hJ s h z m' F' K t)) (Ici t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1))
      (F t (directCoarsePicard hJ s h z m F K t)) (Iic t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1))
      (F t (directCoarsePicard hJ s h z m F K t)) (Ici t) t ∧
    ‖F' K t (dirApproxCoarsePicard hJ s h z m' F' K t) - F t (directCoarsePicard hJ s h z m F K t)‖ ≤
      ε + L * (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L)) :=
  dirApproxCoarsePicard_join_stability hJ s hh (by norm_num)
    (dirApproxCoarse_opBound_logfree hN hJ s hh) z m m' F F' hL hε hm K hest hLip hκ i j hij

include hN hh in
/-- **The startup join, coarse, `Λ = 4`.** -/
theorem dirApproxCoarsePicard_startup_stability_logfree (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L < 1) :
    let t := s + directCoarseStartup (N + 1) h
    HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) (Real.exp (t - s) • m') (Iic t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) (Real.exp (t - s) • m) (Iic t) t ∧
    ‖Real.exp (t - s) • m' - Real.exp (t - s) • m‖ ≤ Real.exp h * ε ∧
    HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1))
      (F' K t (dirApproxCoarsePicard hJ s h z m' F' K t)) (Ici t) t ∧
    HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1))
      (F t (directCoarsePicard hJ s h z m F K t)) (Ici t) t ∧
    ‖F' K t (dirApproxCoarsePicard hJ s h z m' F' K t) - F t (directCoarsePicard hJ s h z m F K t)‖ ≤
      ε + L * (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L)) :=
  dirApproxCoarsePicard_startup_stability hJ s hh (by norm_num)
    (dirApproxCoarse_opBound_logfree hN hJ s hh) z m m' F F' hL hε hm K hest hLip hκ

include hN hh in
/-- **Covering statement for the final coarse candidate's derivative, `Λ = 4`,
`ΛI = 6 + 2 log N`.** -/
theorem dirApproxCoarsePicard_derivative_stability_cover_logfree (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L < 1) :
    ∀ u ∈ Icc s (s + h), ∃ S : Set ℝ, u ∈ S ∧
      (S = directCoarseStartupInterval (N + 1) s h ∨
        ∃ i : Fin (N + 1), S = directCoarsePanel (N + 1) s h i) ∧
      ∃ d' d : E,
        HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) d' S u ∧
        HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d S u ∧
        ‖d' - d‖ ≤ Real.exp h * ε + lebesgueLog N * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L))) :=
  dirApproxCoarsePicard_derivative_stability_cover hJ s hh (by norm_num) (lebesgueLog_nonneg N)
    (dirApproxCoarse_opBound_logfree hN hJ s hh) (directCoarse_interpolant_bound_log hN s hh)
    z m m' F F' hL hε hm K hest hLip hκ

end Coarse

/-! ### Single-panel fine step with `Λ = 2`, `ΛI = 6 + 2 log N` -/

section Fine

variable (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ} (hh : 0 < h)
  (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ}

include hN hh in
/-- **Iterate stability, fine, `Λ = 2`, `UpTo n`**: for `k ≤ n` and `2 h L < 1`,
`‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ ((e^h - 1) ε + 2 h (1 + e^h) ε)/(1 - 2 h L)`. -/
theorem dirApproxFinePicard_stability_logfree_upTo (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ j : Fin (N + 1),
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : 2 * h * L < 1) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖ ≤
        ((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) / (1 - 2 * h * L) :=
  dirApproxFinePicard_stability_upTo hJ s hh (by norm_num) (dirApproxFine_opBound_logfree hN hJ s hh)
    z m m' F F' hL hε hm n hest hLip hκ

include hN hh in
/-- **Simple form, fine, `Λ = 2`**: for `h ≤ 1/2` and `2 h L ≤ 1/4`,
`‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ (32/3) h ε` for `k ≤ n`. -/
theorem dirApproxFinePicard_stability_simple_logfree_upTo (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hh2 : h ≤ 1 / 2) (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ j : Fin (N + 1),
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : 2 * h * L ≤ 1 / 4) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖ ≤
        32 / 3 * h * ε := by
  intro k hk u hu
  refine (dirApproxFinePicard_stability_simple_upTo hJ s hh hh2 (by norm_num)
    (dirApproxFine_opBound_logfree hN hJ s hh) z m m' F F' hL hε hm n hest hLip hκ k hk u hu).trans
    (le_of_eq ?_)
  ring

include hN hh in
/-- **Nodal data difference, fine, `Λ = 2`** (simple regime): for the rounds `k < n` the estimated
nodal vector differs from the exact-score one by at most `5 ε` (hence `7 ε`) in the maximum norm. -/
theorem dirApproxFineSamples_vec_sub_le_five (hL : 0 ≤ L) (hε : 0 ≤ ε) (hh2 : h ≤ 1 / 2)
    (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ j : Fin (N + 1),
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : 2 * h * L ≤ 1 / 4) :
    ∀ k < n,
      ‖directFineSamples hJ s h m' (F' k) (dirApproxFinePicard hJ s h z m' F' k) -
        directFineSamples hJ s h m F (directFinePicard hJ s h z m F k)‖ ≤ 5 * ε := by
  intro k hk
  have hD := dirApproxFinePicard_stability_simple_logfree_upTo hN hJ s hh z m m' F F' hL hε hh2 hm n
    hest hLip hκ k hk.le
  refine (dirApproxFineSamples_vec_sub_le hJ s hh m m' F (F' k) hL hm _ _ (hest k hk)
    (hLip k hk) hD).trans ?_
  exact dirApprox_nodal_bound_simple (by norm_num) hh.le hh2 hL hε hκ (le_of_eq (by ring))

include hN hh in
/-- **Final-candidate stability, fine, `Λ = 2`, `ΛI = 6 + 2 log N`**: with `2 h L < 1`, the candidate means
differ by at most `L D*` and the derivatives by at most
`e^h ε + (6 + 2 log N)((1 + e^h) ε + L D*)`, `D* = ((e^h - 1) ε + 2 h (1 + e^h) ε)/(1 - 2 h L)`. -/
theorem dirApproxFinePicard_final_stability_logfree (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ j : Fin (N + 1),
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : 2 * h * L < 1) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' (K + 1) u) -
        F u (directFinePicard hJ s h z m F (K + 1) u)‖ ≤
        L * (((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) / (1 - 2 * h * L))) ∧
    (∀ u ∈ Icc s (s + h),
      ∃ d' d : E, HasDerivAt (dirApproxFinePicard hJ s h z m' F' (K + 1)) d' u ∧
        HasDerivAt (directFinePicard hJ s h z m F (K + 1)) d u ∧
        ‖d' - d‖ ≤ Real.exp h * ε + lebesgueLog N * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) / (1 - 2 * h * L)))) :=
  dirApproxFinePicard_final_stability hJ s hh (by norm_num)
    (dirApproxFine_opBound_logfree hN hJ s hh) (directFine_interpolant_bound_log hN s hh)
    z m m' F F' hL hε hm K hest hLip hκ

include hN hh in
/-- **Simple final-candidate stability, fine, `Λ = 2`**: for `h ≤ 1/2`, `2 h L ≤ 1/4`, the candidate means
differ by at most `(5/3) ε` and the derivatives by at most `(2 + 5 (6 + 2 log N)) ε`. -/
theorem dirApproxFinePicard_final_stability_simple_logfree (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hh2 : h ≤ 1 / 2) (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ j : Fin (N + 1),
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : 2 * h * L ≤ 1 / 4) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' (K + 1) u) -
        F u (directFinePicard hJ s h z m F (K + 1) u)‖ ≤ 5 / 3 * ε) ∧
    (∀ u ∈ Icc s (s + h),
      ∃ d' d : E, HasDerivAt (dirApproxFinePicard hJ s h z m' F' (K + 1)) d' u ∧
        HasDerivAt (directFinePicard hJ s h z m F (K + 1)) d u ∧
        ‖d' - d‖ ≤ (2 + 5 * lebesgueLog N) * ε) :=
  dirApproxFinePicard_final_stability_simple hJ s hh hh2 (by norm_num) (lebesgueLog_nonneg N)
    (dirApproxFine_opBound_logfree hN hJ s hh) (directFine_interpolant_bound_log hN s hh)
    z m m' F F' hL hε hm K hest hLip hκ

end Fine

end SqrtDiffusion.Algorithm.DirectApprox
