import SqrtDiffusion.Algorithm.DirectApprox.DirApproxRounds

/-!
# Estimated nodal-error stability for the direct coarse and single-panel fine steps

`lem:picard-error-stability` (`predictor_approximate_scores.tex`, manuscript commit `4d72817`) for
the per-round recursions `dirApproxCoarsePicard`, `dirApproxFinePicard` of `DirApproxRounds.lean`
against the exact-score recursions `directCoarsePicard`, `directFinePicard` (exact cache `m`, exact
field `F`).  Hypotheses, exactly as in the manuscript:

* `hm`: the cache error `‖m̂ - m‖ ≤ ε`;
* `hest`: the nodal estimate errors `‖F'_k(u_j, Ẑ^{[k]}(u_j)) - F(u_j, Ẑ^{[k]}(u_j))‖ ≤ ε`, at every node
  of the computed iterate, for the rounds `k < n` (`UpTo n`) or for every round;
* `hLip`: `F = m_u` is `L`-Lipschitz between corresponding iterates `Ẑ^{[k]}`, `Z^{[k]}` (the consequence
  of `|Dm_u|_op ≤ L` on the real segments between them, `norm_sub_le_of_hasFDerivAt_segment`);
* `κ = Λ h L < 1` (`≤ 1/4` for the simple forms), with `Λ` the real log-free operator constant.

The operator hypothesis `hΛ` is the `h`-form `‖𝒰 v (u)‖ ≤ Λ B h` of the log-free partial-integration
estimate; it is *proved* with `Λ = 4` for the coarse integral
(`norm_directCoarseNodalIntegral_le_four_mul`) and `Λ = 2` for the single-panel fine integral
(`norm_integratedLobatto_le_two_mul`), see the `_logfree` statements.  Derivatives use the Lebesgue
constant `ΛI = 6 + 2 log N` of the interpolant (`directCoarse_interpolant_bound_log`), as in the
manuscript (`≲_log`, with the logarithm explicit).
-/

noncomputable section
open Set

namespace SqrtDiffusion.Algorithm.DirectApprox

open SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ}

/-! ### Elementary constants -/

/-- Under `Λ ≥ 1`, `Λ h L ≤ 1/4`: `L (4/3)(2 + 3Λ) h ε ≤ (5/3) ε`. -/
theorem dirApprox_mul_le_five_thirds {Λ h L ε : ℝ} (hΛ1 : 1 ≤ Λ) (hε : 0 ≤ ε) (hκ : Λ * h * L ≤ 1 / 4) :
    L * (4 / 3 * (2 + 3 * Λ) * h * ε) ≤ 5 / 3 * ε := by
  have h1 : h * L ≤ 1 / (4 * Λ) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have h2 : (2 + 3 * Λ) * (h * L) ≤ 5 / 4 := by
    have : (2 + 3 * Λ) * (h * L) ≤ (2 + 3 * Λ) * (1 / (4 * Λ)) := by gcongr
    refine this.trans ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
  nlinarith [mul_nonneg hε (show (0 : ℝ) ≤ 5 / 4 - (2 + 3 * Λ) * (h * L) by linarith)]

/-- The simple-form nodal-data bound: `(1 + e^h) ε + L D ≤ 5 ε` when `D ≤ (4/3)(2 + 3Λ) h ε`,
`h ≤ 1/2`, `Λ ≥ 1`, `Λ h L ≤ 1/4`.  (In particular the nodal data differ by at most `7 ε`.) -/
theorem dirApprox_nodal_bound_simple {Λ h L ε D : ℝ} (hΛ1 : 1 ≤ Λ) (hh : 0 ≤ h) (hh2 : h ≤ 1 / 2)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hκ : Λ * h * L ≤ 1 / 4) (hD : D ≤ 4 / 3 * (2 + 3 * Λ) * h * ε) :
    (1 + Real.exp h) * ε + L * D ≤ 5 * ε := by
  have he := exp_le_one_add_two_mul hh hh2
  have h1 := dirApprox_mul_le_five_thirds hΛ1 hε hκ
  have h2 : L * D ≤ L * (4 / 3 * (2 + 3 * Λ) * h * ε) := mul_le_mul_of_nonneg_left hD hL
  nlinarith

/-! ### The coarse step -/

section Coarse

/-- The nodal-operator bundle of the coarse step with the `h`-form operator bound. -/
def dirApproxCoarseScheme (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * h) :
    DirApproxNodalScheme (Fin J × Fin J) E s h Λ where
  node := directCoarseNode hJ s h
  op := directCoarseOp hJ s h
  node_mem := directCoarseNode_mem hJ s hh
  op_sub := fun _ _ u => directCoarseNodalIntegral_sub hJ s h _ _ u
  lam_nonneg := hΛ0
  op_bound := fun _ B hB hv u hu => hΛ _ B hB (fun i j => hv (i, j)) u hu

/-- The per-round coarse recursion is the generic per-round nodal recursion. -/
theorem dirApproxCoarsePicard_eq_nodal (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E)
    (k : ℕ) :
    dirApproxCoarsePicard hJ s h z m F' k =
      dirApproxNodalPicard (directCoarseNode hJ s h) (directCoarseOp hJ s h) s z m F' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext u
    rw [dirApproxCoarsePicard, dirApproxNodalPicard, ih]
    rfl

variable (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
  (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
    ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
  (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ}

include hh hΛ0 hΛ in
/-- **Stability under nodal errors, coarse, per-round fields, `UpTo n`** (`eq:picard-error-recurrence`):
for `k ≤ n`, `‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ ((e^h - 1) ε + Λ h (1 + e^h) ε)/(1 - Λ h L)` when the
hypotheses hold for the rounds `< n`. -/
theorem dirApproxCoarsePicard_stability_upTo (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε)
    (n : ℕ)
    (hest : ∀ k < n, ∀ i j : Fin J,
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖ ≤
        ((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L) := by
  have e1 := dirApproxCoarsePicard_eq_nodal hJ s h z m' F'
  have e2 := directCoarsePicard_eq_nodalPicard hJ s h z m F
  have key := (dirApproxCoarseScheme hJ s hh hΛ0 hΛ).rounds_stability_upTo z m m' F F' hL hε hh.le hm
    n (fun k hk p => by
      have := hest k hk p.1 p.2
      rw [e1 k] at this
      exact this)
    (fun k hk u hu => by
      have := hLip k hk u hu
      rw [e1 k, e2 k] at this
      exact this) hκ
  intro k hk u hu
  rw [e1 k, e2 k]
  exact key k hk u hu

include hh hΛ0 hΛ in
/-- Simplified form (`h ≤ 1/2`, `Λ h L ≤ 1/4`): `‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ (4/3)(2 + 3Λ) h ε`
for `k ≤ n`. -/
theorem dirApproxCoarsePicard_stability_simple_upTo (hL : 0 ≤ L) (hε : 0 ≤ ε) (hh2 : h ≤ 1 / 2)
    (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ i j : Fin J,
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖ ≤
        4 / 3 * (2 + 3 * Λ) * h * ε := by
  have e1 := dirApproxCoarsePicard_eq_nodal hJ s h z m' F'
  have e2 := directCoarsePicard_eq_nodalPicard hJ s h z m F
  have key := (dirApproxCoarseScheme hJ s hh hΛ0 hΛ).rounds_stability_simple_upTo z m m' F F' hL hε
    hh.le hh2 hm n (fun k hk p => by
      have := hest k hk p.1 p.2
      rw [e1 k] at this
      exact this)
    (fun k hk u hu => by
      have := hLip k hk u hu
      rw [e1 k, e2 k] at this
      exact this) hκ
  intro k hk u hu
  rw [e1 k, e2 k]
  exact key k hk u hu

end Coarse

section CoarseFinal

/-- **Nodal data difference, coarse** (any two curves): cache error `ε`, estimate error `ε` at the
nodes, exact field `L`-Lipschitz and `‖Y' - Y‖ ≤ D` give
`‖f̂(u_{i,j}) - f(u_{i,j})‖ ≤ (1 + e^h) ε + L D` for the stored coarse samples. -/
theorem dirApproxCoarseSamples_sub_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (m m' : E)
    (F F'' : ℝ → E → E) {L ε D : ℝ} (hL : 0 ≤ L) (hm : ‖m' - m‖ ≤ ε) (Y' Y : ℝ → E)
    (hest : ∀ i j : Fin J, ‖F'' (directCoarseNode hJ s h (i, j))
        (Y' (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j)) (Y' (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h), ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖)
    (hD : ∀ u ∈ Icc s (s + h), ‖Y' u - Y u‖ ≤ D) (i j : Fin J) :
    ‖directCoarseSamples hJ s h m' F'' Y' i j - directCoarseSamples hJ s h m F Y i j‖ ≤
      (1 + Real.exp h) * ε + L * D := by
  have hp := directCoarseNode_mem hJ s hh (i, j)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hm
  refine (norm_directCenteredField_sub_le s m m' F F'' Y' Y hp.1 hm (hest i j)
    (hLip _ hp) hL (hD _ hp)).trans ?_
  have : Real.exp (directCoarseNode hJ s h (i, j) - s) ≤ Real.exp h :=
    Real.exp_le_exp.mpr (by linarith [hp.2])
  have : (1 + Real.exp (directCoarseNode hJ s h (i, j) - s)) * ε ≤ (1 + Real.exp h) * ε := by
    gcongr
  linarith

/-- The same bound for the whole nodal row of a panel, in the Pi (maximum) norm. -/
theorem dirApproxCoarseSamples_row_sub_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (m m' : E)
    (F F'' : ℝ → E → E) {L ε D : ℝ} (hL : 0 ≤ L) (hm : ‖m' - m‖ ≤ ε) (Y' Y : ℝ → E)
    (hest : ∀ i j : Fin J, ‖F'' (directCoarseNode hJ s h (i, j))
        (Y' (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j)) (Y' (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h), ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖)
    (hD : ∀ u ∈ Icc s (s + h), ‖Y' u - Y u‖ ≤ D) (i : Fin J) :
    ‖directCoarseSamples hJ s h m' F'' Y' i - directCoarseSamples hJ s h m F Y i‖ ≤
      (1 + Real.exp h) * ε + L * D := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hm
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, by linarith⟩)
  have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * D := by
    have := Real.exp_pos h
    positivity
  refine (pi_norm_le_iff_of_nonneg hB0).mpr fun j => ?_
  simpa using dirApproxCoarseSamples_sub_le hJ s hh m m' F F'' hL hm Y' Y hest hLip hD i j

/-- **Derivative stability of the next candidate, coarse, from round `K` only.** The candidate
`Ẑ^{[K+1]}` is the stored update with the round-`K` field; on every closed panel both within-panel
derivatives exist and differ by at most `e^h ε + ΛI ((1 + e^h) ε + L D)`. -/
theorem dirApproxCoarsePicard_derivative_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε D ΛI : ℝ} (hL : 0 ≤ L)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ i j : Fin J, ‖F' K (directCoarseNode hJ s h (i, j))
        (dirApproxCoarsePicard hJ s h z m' F' K (directCoarseNode hJ s h (i, j))) -
      F (directCoarseNode hJ s h (i, j))
        (dirApproxCoarsePicard hJ s h z m' F' K (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' K u) - F u (directCoarsePicard hJ s h z m F K u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' K u - directCoarsePicard hJ s h z m F K u‖)
    (hD : ∀ u ∈ Icc s (s + h),
      ‖dirApproxCoarsePicard hJ s h z m' F' K u - directCoarsePicard hJ s h z m F K u‖ ≤ D)
    (hI : ∀ (i : Fin J) (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ directCoarsePanel J s h i, ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) w x‖ ≤ ΛI * B)
    (i : Fin J) {u : ℝ} (hu : u ∈ directCoarsePanel J s h i) :
    ∃ d' d : E,
      HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) d' (directCoarsePanel J s h i) u ∧
      HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d (directCoarsePanel J s h i) u ∧
      ‖d' - d‖ ≤ Real.exp h * ε + ΛI * ((1 + Real.exp h) * ε + L * D) :=
  directCoarseUpdate_derivative_stability hJ s hh z m m' F (F' K)
    (dirApproxCoarsePicard hJ s h z m' F' K) (directCoarsePicard hJ s h z m F K) hL hm hest hLip hD hI
    i hu

/-- **Final-candidate stability, coarse, per-round fields** (`eq:picard-error-stability`).  For the
candidate after `K + 1` updates, with cache error `ε`, estimate errors `ε` at the nodes of the rounds
`k ≤ K`, `F` `L`-Lipschitz between the corresponding iterates `k ≤ K + 1`, `κ = Λ h L < 1` and the
interpolant bound `ΛI`:

* the candidate means differ by at most `L D*`, `D* = ((e^h - 1) ε + Λ h (1 + e^h) ε)/(1 - Λ h L)`;
* on every closed panel the within-panel derivatives of the two candidates differ by at most
  `e^h ε + ΛI ((1 + e^h) ε + L D*)` (this covers both one-sided derivatives at shared endpoints). -/
theorem dirApproxCoarsePicard_final_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Λ ΛI : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
    (hI : ∀ (i : Fin J) (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ directCoarsePanel J s h i, ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) w x‖ ≤ ΛI * B)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin J,
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' (K + 1) u) -
        F u (directCoarsePicard hJ s h z m F (K + 1) u)‖ ≤
        L * (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L))) ∧
    (∀ (i : Fin J) {u : ℝ}, u ∈ directCoarsePanel J s h i →
      ∃ d' d : E,
        HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) d'
          (directCoarsePanel J s h i) u ∧
        HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d (directCoarsePanel J s h i) u ∧
        ‖d' - d‖ ≤ Real.exp h * ε + ΛI * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L)))) := by
  have hst := dirApproxCoarsePicard_stability_upTo hJ s hh hΛ0 hΛ z m m' F F' hL hε hm (K + 1)
    (fun k hk => hest k (by omega)) (fun k hk => hLip k (by omega)) hκ
  refine ⟨fun u hu => ?_, fun i u hu => ?_⟩
  · exact (hLip (K + 1) le_rfl u hu).trans
      (mul_le_mul_of_nonneg_left (hst (K + 1) le_rfl u hu) hL)
  · exact dirApproxCoarsePicard_derivative_stability hJ s hh z m m' F F' hL hm K (hest K le_rfl)
      (hLip K (by omega)) (hst K (by omega)) hI i hu

/-- **Simplified final-candidate stability, coarse** (`h ≤ 1/2`, `Λ ≥ 1`, `Λ h L ≤ 1/4`): the candidate
means differ by at most `(5/3) ε` and the within-panel derivatives by at most `(2 + 5ΛI) ε`. -/
theorem dirApproxCoarsePicard_final_stability_simple (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) {Λ ΛI : ℝ} (hΛ1 : 1 ≤ Λ) (hΛI : 0 ≤ ΛI)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
    (hI : ∀ (i : Fin J) (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ directCoarsePanel J s h i, ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) w x‖ ≤ ΛI * B)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin J,
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' (K + 1) u) -
        F u (directCoarsePicard hJ s h z m F (K + 1) u)‖ ≤ 5 / 3 * ε) ∧
    (∀ (i : Fin J) {u : ℝ}, u ∈ directCoarsePanel J s h i →
      ∃ d' d : E,
        HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) d'
          (directCoarsePanel J s h i) u ∧
        HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d (directCoarsePanel J s h i) u ∧
        ‖d' - d‖ ≤ (2 + 5 * ΛI) * ε) := by
  have hst := dirApproxCoarsePicard_stability_simple_upTo hJ s hh (by linarith) hΛ z m m' F F' hL hε hh2 hm
    (K + 1) (fun k hk => hest k (by omega)) (fun k hk => hLip k (by omega)) hκ
  have hLD := dirApprox_mul_le_five_thirds hΛ1 hε hκ
  refine ⟨fun u hu => ?_, fun i u hu => ?_⟩
  · exact ((hLip (K + 1) le_rfl u hu).trans
      (mul_le_mul_of_nonneg_left (hst (K + 1) le_rfl u hu) hL)).trans hLD
  · obtain ⟨d', d, h1, h2, h3⟩ := dirApproxCoarsePicard_derivative_stability hJ s hh z m m' F F' hL
      hm K (hest K le_rfl) (hLip K (by omega)) (hst K (by omega)) hI i hu
    refine ⟨d', d, h1, h2, h3.trans ?_⟩
    have he := exp_le_one_add_two_mul hh.le hh2
    have hB : (1 + Real.exp h) * ε + L * (4 / 3 * (2 + 3 * Λ) * h * ε) ≤ 5 * ε := by
      nlinarith
    have : ΛI * ((1 + Real.exp h) * ε + L * (4 / 3 * (2 + 3 * Λ) * h * ε)) ≤ ΛI * (5 * ε) :=
      mul_le_mul_of_nonneg_left hB hΛI
    nlinarith

end CoarseFinal

end SqrtDiffusion.Algorithm.DirectApprox
