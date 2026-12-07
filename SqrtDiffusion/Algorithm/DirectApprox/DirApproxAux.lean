import SqrtDiffusion.Algorithm.DirectApprox.DirApproxLogFree
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryCoefficients

/-!
# Auxiliary-point displacement under nodal errors (`eq:approximate-auxiliary-points`)

On a coarse interval the `2 J²` auxiliary points of round `k` are
`x^aux_{ι,r,±} = Z^E(u₊) ± C_* h J² ρ_J^r c_{ι,r}^{[k]}` with `u₊ = s + 3h`, `ρ_J = 1 + c_ρ/J`, and
`c_{ι,r}^{[k]}` the Chebyshev coefficients of the interpolated nodal data `f^{[k]}` on the panel `ι`
(`lobattoChebyshevCoefficient`).  The estimated points use the computed cache `m̂` in `Z^E` and the
estimated nodal data; the exact-score points use `m_s(z)` and the exact nodal data.

* `dirApproxAuxPoint`: the auxiliary points for an arbitrary cache `m`, arbitrary coefficients `d` and
  arbitrary `ρ` (a generic normed space); `dirApproxAuxPoint_eq_hullAuxPoint` identifies it with
  `Posterior.hullAuxPoint` of the exact-score analysis at `m = m_s(z)`.
* `dirApproxAuxPoint_sub_le`: the displacement bound `(e^{3h} - 1) ε + 2 C_* e^{c_ρ} J² h B` for nodal
  data differing by `B` per panel (`ρ_J^r ‖c_r(v)‖ ≤ 2 e^{c_ρ} ‖v‖`, no further `J` factor).
* `dirApproxCoarse_auxPoint_stability_upTo` and the log-free simple form: with the hypotheses of
  `lem:picard-error-stability`, the auxiliary points of every round `k < n` differ by at most
  `(6 + 10 C_* e^{c_ρ} J²) h ε` (`O(J² h ε)`), including the Euler difference at `u₊`
  (`(e^{3h} - 1) ε ≤ 6 h ε`).
-/

noncomputable section
open Set

namespace SqrtDiffusion.Algorithm.DirectApprox

open SqrtDiffusion.Predictor
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Definitions -/

/-- The panel/mode array of Chebyshev coefficients `c_{ι,r}` of the interpolated nodal data `v ι` on
the `ι`-th panel (`J = N + 1` Lobatto nodes, degree `N`). -/
def dirApproxCoefficient {N : ℕ} (v : Fin (N + 1) → Fin (N + 1) → E) (i r : Fin (N + 1)) : E :=
  lobattoChebyshevCoefficient N (v i) r

/-- The auxiliary points `x^aux_{ι,r,±} = Z^E(u₊) ± C_* h J² ρ^r c_{ι,r}` at the Euler look-ahead time
`u₊ = s + 3h`, for the cache `m`, coefficient array `d` and Bernstein parameter `ρ`
(`eq:approximate-auxiliary-points` with `ρ = ρ_J`, `eq:auxiliary-points` with the fixed `ρ`).
The index `k = ((ι, r), ±)`. -/
def dirApproxAuxPoint (J : ℕ) (s h Cstar ρ : ℝ) (z m : E) (d : Fin J → Fin J → E)
    (k : Posterior.HullIndex J) : E :=
  directEulerCurve s z m (s + 3 * h) +
    (Posterior.hullAuxSign k.2 * (((J * J : ℕ) : ℝ) * (h * Cstar * ρ ^ (k.1.2 : ℕ)))) •
      d k.1.1 k.1.2

/-- The coefficients agree with the stored DCT-I coefficients of the exact-score analysis. -/
theorem dirApproxCoefficient_eq_coarseCoefficient {N : ℕ} (hJ : 2 ≤ N + 1) {ι : Type*} [Fintype ι]
    (values : Execution.CoarseArray (N + 1) ι) (i r : Fin (N + 1)) :
    dirApproxCoefficient values i r = Execution.coarseCoefficient hJ values i r := rfl

/-- At the exact cache `m = m_s(z)` the auxiliary points are `Posterior.hullAuxPoint` of the
exact-score analysis. -/
theorem dirApproxAuxPoint_eq_hullAuxPoint {ι : Type*} [Fintype ι]
    (prior : MeasureTheory.Measure (EuclideanSpace ℝ ι)) [MeasureTheory.IsProbabilityMeasure prior]
    (J : ℕ) (s h Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (k : Posterior.HullIndex J) :
    dirApproxAuxPoint J s h Cstar ρ z (Channel.posteriorMean prior s z) d k =
      Posterior.hullAuxPoint prior J s h Cstar ρ z d k := by
  unfold dirApproxAuxPoint Posterior.hullAuxPoint directEulerCurve
  simp only [add_sub_cancel_left]

/-! ### Displacement of the auxiliary points -/

theorem abs_hullAuxSign (b : Bool) : |Posterior.hullAuxSign b| = 1 := by
  cases b <;> simp [Posterior.hullAuxSign]

theorem dirApproxCoefficient_sub {N : ℕ} (v' v : Fin (N + 1) → Fin (N + 1) → E) (i r : Fin (N + 1)) :
    dirApproxCoefficient v' i r - dirApproxCoefficient v i r =
      lobattoChebyshevCoefficient N (v' i - v i) r := by
  unfold dirApproxCoefficient lobattoChebyshevCoefficient
  rw [← smul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply, smul_sub]

/-- The Euler look-ahead points of the computed and exact caches differ by `(e^{3h} - 1)(m̂ - m)`. -/
theorem dirApproxEulerLookahead_sub_eq (s h : ℝ) (z m m' : E) :
    directEulerCurve s z m' (s + 3 * h) - directEulerCurve s z m (s + 3 * h) =
      (Real.exp (3 * h) - 1) • (m' - m) := by
  have e : s + 3 * h - s = 3 * h := by ring
  simp only [directEulerCurve, e, smul_sub]
  abel

/-- **Euler look-ahead difference**: `‖Z^E_{m̂}(u₊) - Z^E_m(u₊)‖ ≤ (e^{3h} - 1) ‖m̂ - m‖`. -/
theorem norm_dirApproxEulerLookahead_sub_le (s : ℝ) {h : ℝ} (hh : 0 ≤ h) (z m m' : E) {ε : ℝ}
    (hm : ‖m' - m‖ ≤ ε) :
    ‖directEulerCurve s z m' (s + 3 * h) - directEulerCurve s z m (s + 3 * h)‖ ≤
      (Real.exp (3 * h) - 1) * ε := by
  have h0 : 0 ≤ Real.exp (s + 3 * h - s) - 1 := by
    linarith [Real.add_one_le_exp (s + 3 * h - s), show 0 ≤ s + 3 * h - s by linarith]
  refine (norm_directEulerCurve_sub_le s z m m' (by linarith)).trans ?_
  have e : s + 3 * h - s = 3 * h := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hm (by rw [← e]; exact h0)

/-- The Euler look-ahead difference is at most `6 h ε` for `h ≤ 1/6`. -/
theorem dirApproxEulerLookahead_sub_le_six {h ε : ℝ} (hh : 0 ≤ h) (hh6 : h ≤ 1 / 6) (hε : 0 ≤ ε) :
    (Real.exp (3 * h) - 1) * ε ≤ 6 * h * ε := by
  have := exp_le_one_add_two_mul (h := 3 * h) (by linarith) (by linarith)
  nlinarith

/-- **Auxiliary-point displacement for nodal data differing by `B` on every panel.**  With
`ρ = ρ_J = 1 + c_ρ/J`, `J = N + 1`:
`‖x'^aux - x^aux‖ ≤ (e^{3h} - 1) ε + 2 C_* e^{c_ρ} J² h B`
for every auxiliary index, where `‖m̂ - m‖ ≤ ε` and `‖v' ι - v ι‖ ≤ B` (maximum norm over the nodes of
panel `ι`).  The only property of the coefficient map used is `ρ_J^r ‖c_r(w)‖ ≤ 2 e^{c_ρ} ‖w‖`. -/
theorem dirApproxAuxPoint_sub_le {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 ≤ h) {Cstar cρ : ℝ}
    (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (z m m' : E) (v' v : Fin (N + 1) → Fin (N + 1) → E)
    {ε B : ℝ} (hm : ‖m' - m‖ ≤ ε) (hv : ∀ i, ‖v' i - v i‖ ≤ B) (k : Posterior.HullIndex (N + 1)) :
    ‖dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z m' (dirApproxCoefficient v') k -
        dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z m (dirApproxCoefficient v) k‖ ≤
      (Real.exp (3 * h) - 1) * ε +
        2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hv k.1.1)
  have hdiff : dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z m' (dirApproxCoefficient v') k -
      dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z m (dirApproxCoefficient v) k =
      (directEulerCurve s z m' (s + 3 * h) - directEulerCurve s z m (s + 3 * h)) +
      (Posterior.hullAuxSign k.2 * (((N + 1) * (N + 1) : ℕ) * (h * Cstar *
        rhoJ cρ (N + 1) ^ (k.1.2 : ℕ)) : ℝ)) •
        lobattoChebyshevCoefficient N (v' k.1.1 - v k.1.1) k.1.2 := by
    unfold dirApproxAuxPoint
    rw [← dirApproxCoefficient_sub, smul_sub]
    abel
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add (norm_dirApproxEulerLookahead_sub_le s hh z m m' hm) ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_hullAuxSign, one_mul]
  have hρ1 := one_le_rhoJ hc (N + 1)
  have hρ0 : 0 ≤ rhoJ cρ (N + 1) := zero_le_one.trans hρ1
  have hpow : rhoJ cρ (N + 1) ^ (k.1.2 : ℕ) ≤ Real.exp cρ :=
    rhoJ_pow_le_exp_of_le hc (Nat.succ_pos N) (by have := k.1.2.isLt; omega)
  have hcoef := norm_lobattoChebyshevCoefficient_le_two hN (v' k.1.1 - v k.1.1) k.1.2
  have hcoefB : ‖lobattoChebyshevCoefficient N (v' k.1.1 - v k.1.1) k.1.2‖ ≤ 2 * B :=
    hcoef.trans (by linarith [hv k.1.1])
  have hJJ : (((N + 1) * (N + 1) : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [abs_of_nonneg (by positivity)]
  rw [hJJ]
  have hJ0 : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hcoef0 : 0 ≤ ‖lobattoChebyshevCoefficient N (v' k.1.1 - v k.1.1) k.1.2‖ := norm_nonneg _
  calc ((N + 1 : ℕ) : ℝ) ^ 2 * (h * Cstar * rhoJ cρ (N + 1) ^ (k.1.2 : ℕ)) *
        ‖lobattoChebyshevCoefficient N (v' k.1.1 - v k.1.1) k.1.2‖
      ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (h * Cstar * Real.exp cρ) * (2 * B) := by
        gcongr
    _ = _ := by ring

/-! ### Picard-specific statements -/

section Coarse

variable {N : ℕ} (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ} (hh : 0 < h)
  {Cstar cρ : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ)
  (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ}

include hN hh hC hc in
/-- **Auxiliary-point displacement, coarse, `Λ = 4`, `UpTo n`.**  Let `ρ_J = 1 + c_ρ/J`, `J = N + 1`, and
let `x̂^aux,[k]` be the auxiliary points of round `k` formed from the estimated nodal data
`f̂^{[k]} = directCoarseSamples (F' k) Ẑ^{[k]}` and the cache `m̂`, and `x^aux,[k]` those formed from the
exact nodal data and the exact cache `m`.  Under the hypotheses of `lem:picard-error-stability` for the
rounds `< n` (`4 h L < 1`), for every `k < n` and every auxiliary index,
`‖x̂^aux - x^aux‖ ≤ (e^{3h} - 1) ε + 2 C_* e^{c_ρ} J² h ((1 + e^h) ε + L D*)`,
`D* = ((e^h - 1) ε + 4 h (1 + e^h) ε)/(1 - 4 h L)`. -/
theorem dirApproxCoarse_auxPoint_stability_logfree_upTo (hL : 0 ≤ L) (hε : 0 ≤ ε)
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
    ∀ k < n, ∀ a : Posterior.HullIndex (N + 1),
      ‖dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z m'
            (dirApproxCoefficient
              (directCoarseSamples hJ s h m' (F' k) (dirApproxCoarsePicard hJ s h z m' F' k))) a -
          dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z m
            (dirApproxCoefficient
              (directCoarseSamples hJ s h m F (directCoarsePicard hJ s h z m F k))) a‖ ≤
        (Real.exp (3 * h) - 1) * ε + 2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          ((1 + Real.exp h) * ε + L *
            (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L))) := by
  intro k hk a
  have hD := dirApproxCoarsePicard_stability_logfree_upTo hN hJ s hh z m m' F F' hL hε hm n hest hLip
    hκ k hk.le
  have hrow := fun i => dirApproxCoarseSamples_row_sub_le hJ s hh m m' F (F' k) hL hm _ _
    (hest k hk) (hLip k hk) hD i
  exact dirApproxAuxPoint_sub_le hN s hh.le hC hc z m m' _ _ hm hrow a

include hN hh hC hc in
/-- **Auxiliary-point displacement `O(J² h ε)`, coarse, simple regime.**  For `h ≤ 1/6` and `4 h L ≤ 1/4`,
every auxiliary point of every round `k < n` moves by at most `(6 + 10 C_* e^{c_ρ} J²) h ε`, `J = N + 1`
(the Euler difference at `u₊` contributes `6 h ε`, the coefficient difference `10 C_* e^{c_ρ} J² h ε`). -/
theorem dirApproxCoarse_auxPoint_stability_simple_logfree_upTo (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hh6 : h ≤ 1 / 6) (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L ≤ 1 / 4) :
    ∀ k < n, ∀ a : Posterior.HullIndex (N + 1),
      ‖dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z m'
            (dirApproxCoefficient
              (directCoarseSamples hJ s h m' (F' k) (dirApproxCoarsePicard hJ s h z m' F' k))) a -
          dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z m
            (dirApproxCoefficient
              (directCoarseSamples hJ s h m F (directCoarsePicard hJ s h z m F k))) a‖ ≤
        (6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε := by
  intro k hk a
  have hh2 : h ≤ 1 / 2 := by linarith
  have hD := dirApproxCoarsePicard_stability_simple_logfree_upTo hN hJ s hh z m m' F F' hL hε hh2 hm n
    hest hLip hκ k hk.le
  have hrow := fun i => dirApproxCoarseSamples_row_sub_le hJ s hh m m' F (F' k) hL hm _ _
    (hest k hk) (hLip k hk) hD i
  have hB5 : (1 + Real.exp h) * ε + L * (56 / 3 * h * ε) ≤ 5 * ε :=
    dirApprox_nodal_bound_simple (Λ := 4) (by norm_num) hh.le hh2 hL hε hκ (le_of_eq (by ring))
  have hv : ∀ i, ‖directCoarseSamples hJ s h m' (F' k) (dirApproxCoarsePicard hJ s h z m' F' k) i -
      directCoarseSamples hJ s h m F (directCoarsePicard hJ s h z m F k) i‖ ≤ 5 * ε :=
    fun i => (hrow i).trans hB5
  refine (dirApproxAuxPoint_sub_le hN s hh.le hC hc z m m' _ _ hm hv a).trans ?_
  have h6 := dirApproxEulerLookahead_sub_le_six hh.le hh6 hε
  have hJ2 : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hCe : 0 ≤ Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith [mul_nonneg hCe (mul_nonneg hh.le hε)]

end Coarse

/-- **The auxiliary points of the exact-score comparison are those of the exact-score analysis.**  For
the canonical exact-score iterates (`m = m_s(z)`, `F = m_u`), the auxiliary points built from the exact
nodal data of round `k` are `Posterior.hullAuxPoint` of the stored coefficients
`coarsePicardCoefficient prior hJ s h z k`. -/
theorem dirApproxAuxPoint_exact_eq_hullAuxPoint {ι : Type*} [Fintype ι]
    (prior : MeasureTheory.Measure (EuclideanSpace ℝ ι)) [MeasureTheory.IsProbabilityMeasure prior]
    {N : ℕ} (hJ : 2 ≤ N + 1) (s h Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι) (k : ℕ)
    (a : Posterior.HullIndex (N + 1)) :
    dirApproxAuxPoint (N + 1) s h Cstar ρ z (Channel.posteriorMean prior s z)
        (dirApproxCoefficient (directCoarseSamples hJ s h (Channel.posteriorMean prior s z)
          (Channel.posteriorMean prior)
          (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k))) a =
      Posterior.hullAuxPoint prior (N + 1) s h Cstar ρ z
        (Execution.coarsePicardCoefficient prior hJ s h z k) a := by
  rw [dirApproxAuxPoint_eq_hullAuxPoint]
  rfl

end SqrtDiffusion.Algorithm.DirectApprox
