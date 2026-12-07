import SqrtDiffusion.Algorithm.DirectApprox.DirApproxStability

/-!
# Estimated nodal-error stability for the single-panel fine step

The fine analog of `DirApproxStability.lean`: the per-round recursion `dirApproxFinePicard`
(`directFineUpdate` with the round-`k` field) against `directFinePicard`.  A fine interval is a single
interpolation panel `[s, s+h]` with no startup interval, so the derivative of the candidate is
two-sided everywhere.  Hypotheses and conclusions are those of `lem:picard-error-stability`, as in the
coarse file.  `hΛ` is the `h`-form real operator bound `‖𝒰 v (u)‖ ≤ Λ B h`, proved with `Λ = 2` in
`DirApproxLogFree.lean` (`norm_integratedLobatto_le_two_mul`).

On fine intervals the starting node reuses the cache: `F'_k(s, z) = m̂`.  Then the hypothesis `hest` at the
starting node is implied by the cache error (`dirApproxFine_first_node_estimate`).
-/

noncomputable section
open Set

namespace SqrtDiffusion.Algorithm.DirectApprox

open SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ}

/-- The nodal-operator bundle of the fine step with the `h`-form operator bound. -/
def dirApproxFineScheme (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * h) :
    DirApproxNodalScheme (Fin J) E s h Λ where
  node := directFineNode hJ s h
  op := directFineOp hJ s h
  node_mem := directFineNode_mem hJ s hh
  op_sub := fun v w u => directFineNodalIntegral_sub hJ s h v w u
  lam_nonneg := hΛ0
  op_bound := fun v B hB hv u hu => hΛ v B hB hv u hu

/-- The per-round fine recursion is the generic per-round nodal recursion. -/
theorem dirApproxFinePicard_eq_nodal (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E)
    (k : ℕ) :
    dirApproxFinePicard hJ s h z m F' k =
      dirApproxNodalPicard (directFineNode hJ s h) (directFineOp hJ s h) s z m F' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext u
    rw [dirApproxFinePicard, dirApproxNodalPicard, ih]
    rfl

/-- **Stability under nodal errors, single-panel fine step, per-round fields, `UpTo n`**
(`eq:picard-error-recurrence`): for `k ≤ n`,
`‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ ((e^h - 1) ε + Λ h (1 + e^h) ε)/(1 - Λ h L)`. -/
theorem dirApproxFinePicard_stability_upTo (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ j : Fin J,
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖ ≤
        ((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L) := by
  have e1 := dirApproxFinePicard_eq_nodal hJ s h z m' F'
  have e2 := directFinePicard_eq_nodalPicard hJ s h z m F
  have key := (dirApproxFineScheme hJ s hh hΛ0 hΛ).rounds_stability_upTo z m m' F F' hL hε hh.le hm
    n (fun k hk p => by
      have := hest k hk p
      rw [e1 k] at this
      exact this)
    (fun k hk u hu => by
      have := hLip k hk u hu
      rw [e1 k, e2 k] at this
      exact this) hκ
  intro k hk u hu
  rw [e1 k, e2 k]
  exact key k hk u hu

/-- Simplified form (`h ≤ 1/2`, `Λ h L ≤ 1/4`): `‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ (4/3)(2 + 3Λ) h ε`
for `k ≤ n` (single-panel fine step). -/
theorem dirApproxFinePicard_stability_simple_upTo (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ j : Fin J,
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖ ≤
        4 / 3 * (2 + 3 * Λ) * h * ε := by
  have e1 := dirApproxFinePicard_eq_nodal hJ s h z m' F'
  have e2 := directFinePicard_eq_nodalPicard hJ s h z m F
  have key := (dirApproxFineScheme hJ s hh hΛ0 hΛ).rounds_stability_simple_upTo z m m' F F' hL hε
    hh.le hh2 hm n (fun k hk p => by
      have := hest k hk p
      rw [e1 k] at this
      exact this)
    (fun k hk u hu => by
      have := hLip k hk u hu
      rw [e1 k, e2 k] at this
      exact this) hκ
  intro k hk u hu
  rw [e1 k, e2 k]
  exact key k hk u hu

/-- **Nodal data difference, fine** (any two curves): `‖f̂(u_j) - f(u_j)‖ ≤ (1 + e^h) ε + L D`. -/
theorem dirApproxFineSamples_sub_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (m m' : E)
    (F F'' : ℝ → E → E) {L ε D : ℝ} (hL : 0 ≤ L) (hm : ‖m' - m‖ ≤ ε) (Y' Y : ℝ → E)
    (hest : ∀ j : Fin J, ‖F'' (directFineNode hJ s h j) (Y' (directFineNode hJ s h j)) -
      F (directFineNode hJ s h j) (Y' (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h), ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖)
    (hD : ∀ u ∈ Icc s (s + h), ‖Y' u - Y u‖ ≤ D) (j : Fin J) :
    ‖directFineSamples hJ s h m' F'' Y' j - directFineSamples hJ s h m F Y j‖ ≤
      (1 + Real.exp h) * ε + L * D := by
  have hp := directFineNode_mem hJ s hh j
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hm
  refine (norm_directCenteredField_sub_le s m m' F F'' Y' Y hp.1 hm (hest j)
    (hLip _ hp) hL (hD _ hp)).trans ?_
  have : Real.exp (directFineNode hJ s h j - s) ≤ Real.exp h :=
    Real.exp_le_exp.mpr (by linarith [hp.2])
  have : (1 + Real.exp (directFineNode hJ s h j - s)) * ε ≤ (1 + Real.exp h) * ε := by
    gcongr
  linarith

/-- The same bound for the whole nodal vector of the fine interval, in the Pi (maximum) norm. -/
theorem dirApproxFineSamples_vec_sub_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (m m' : E)
    (F F'' : ℝ → E → E) {L ε D : ℝ} (hL : 0 ≤ L) (hm : ‖m' - m‖ ≤ ε) (Y' Y : ℝ → E)
    (hest : ∀ j : Fin J, ‖F'' (directFineNode hJ s h j) (Y' (directFineNode hJ s h j)) -
      F (directFineNode hJ s h j) (Y' (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h), ‖F u (Y' u) - F u (Y u)‖ ≤ L * ‖Y' u - Y u‖)
    (hD : ∀ u ∈ Icc s (s + h), ‖Y' u - Y u‖ ≤ D) :
    ‖directFineSamples hJ s h m' F'' Y' - directFineSamples hJ s h m F Y‖ ≤
      (1 + Real.exp h) * ε + L * D := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hm
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, by linarith⟩)
  have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * D := by
    have := Real.exp_pos h
    positivity
  refine (pi_norm_le_iff_of_nonneg hB0).mpr fun j => ?_
  simpa using dirApproxFineSamples_sub_le hJ s hh m m' F F'' hL hm Y' Y hest hLip hD j

/-- **The starting node of a fine interval.**  If the round-`k` field returns the cache at the starting
node, `F'_k(s, z) = m̂`, and the exact field is the exact cache there, `F(s, z) = m` (the exact-score
comparison), then the estimate error at the starting node of the computed iterate is the cache error. -/
theorem dirApproxFine_first_node_estimate (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (z m m' : E)
    (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {ε : ℝ} (hm : ‖m' - m‖ ≤ ε) (k : ℕ)
    (hk : F' k s z = m') (hF : F s z = m) :
    ‖F' k (directFineNode hJ s h ⟨0, by omega⟩)
        (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h ⟨0, by omega⟩)) -
      F (directFineNode hJ s h ⟨0, by omega⟩)
        (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h ⟨0, by omega⟩))‖ ≤ ε := by
  have h0 : directFineNode hJ s h ⟨0, by omega⟩ = s := lobattoNode_first hJ s (s + h)
  rw [h0, dirApproxFinePicard_self hJ s h z m' F' k, hk, hF]
  exact hm

/-- **Derivative stability of the next fine candidate, from round `K` only** (two-sided derivatives):
the derivatives of `Ẑ^{[K+1]}` and `Z^{[K+1]}` at every `u ∈ [s, s+h]` differ by at most
`e^h ε + ΛI ((1 + e^h) ε + L D)`. -/
theorem dirApproxFinePicard_derivative_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε D ΛI : ℝ} (hL : 0 ≤ L)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ j : Fin J, ‖F' K (directFineNode hJ s h j)
        (dirApproxFinePicard hJ s h z m' F' K (directFineNode hJ s h j)) -
      F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' K (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' K u) - F u (directFinePicard hJ s h z m F K u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' K u - directFinePicard hJ s h z m F K u‖)
    (hD : ∀ u ∈ Icc s (s + h),
      ‖dirApproxFinePicard hJ s h z m' F' K u - directFinePicard hJ s h z m F K u‖ ≤ D)
    (hI : ∀ (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ Icc s (s + h), ‖lobattoInterpolate hJ s (s + h) w x‖ ≤ ΛI * B)
    {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    ∃ d' d : E, HasDerivAt (dirApproxFinePicard hJ s h z m' F' (K + 1)) d' u ∧
      HasDerivAt (directFinePicard hJ s h z m F (K + 1)) d u ∧
      ‖d' - d‖ ≤ Real.exp h * ε + ΛI * ((1 + Real.exp h) * ε + L * D) :=
  directFineUpdate_derivative_stability hJ s hh z m m' F (F' K)
    (dirApproxFinePicard hJ s h z m' F' K) (directFinePicard hJ s h z m F K) hL hm hest hLip hD hI hu

/-- **Final-candidate stability, single-panel fine step** (`eq:picard-error-stability`): with cache
error `ε`, estimate errors `ε` at the nodes of the rounds `k ≤ K`, `F` `L`-Lipschitz between the
corresponding iterates `k ≤ K + 1`, and `κ = Λ h L < 1`, the candidate means differ by at most `L D*`
and the (two-sided) derivatives by at most `e^h ε + ΛI ((1 + e^h) ε + L D*)`, with
`D* = ((e^h - 1) ε + Λ h (1 + e^h) ε)/(1 - Λ h L)`. -/
theorem dirApproxFinePicard_final_stability (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ ΛI : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
    (hI : ∀ (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ Icc s (s + h), ‖lobattoInterpolate hJ s (s + h) w x‖ ≤ ΛI * B)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ j : Fin J,
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L < 1) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' (K + 1) u) -
        F u (directFinePicard hJ s h z m F (K + 1) u)‖ ≤
        L * (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L))) ∧
    (∀ u ∈ Icc s (s + h),
      ∃ d' d : E, HasDerivAt (dirApproxFinePicard hJ s h z m' F' (K + 1)) d' u ∧
        HasDerivAt (directFinePicard hJ s h z m F (K + 1)) d u ∧
        ‖d' - d‖ ≤ Real.exp h * ε + ΛI * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L)))) := by
  have hst := dirApproxFinePicard_stability_upTo hJ s hh hΛ0 hΛ z m m' F F' hL hε hm (K + 1)
    (fun k hk => hest k (by omega)) (fun k hk => hLip k (by omega)) hκ
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · exact (hLip (K + 1) le_rfl u hu).trans
      (mul_le_mul_of_nonneg_left (hst (K + 1) le_rfl u hu) hL)
  · exact dirApproxFinePicard_derivative_stability hJ s hh z m m' F F' hL hm K (hest K le_rfl)
      (hLip K (by omega)) (hst K (by omega)) hI hu

/-- **Simplified final-candidate stability, fine** (`h ≤ 1/2`, `Λ ≥ 1`, `Λ h L ≤ 1/4`): the candidate means
differ by at most `(5/3) ε`, the derivatives by at most `(2 + 5ΛI) ε`. -/
theorem dirApproxFinePicard_final_stability_simple (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (hh2 : h ≤ 1 / 2) {Λ ΛI : ℝ} (hΛ1 : 1 ≤ Λ) (hΛI : 0 ≤ ΛI)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * h)
    (hI : ∀ (w : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖w j‖ ≤ B) →
      ∀ x ∈ Icc s (s + h), ‖lobattoInterpolate hJ s (s + h) w x‖ ≤ ΛI * B)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ j : Fin J,
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) :
    (∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' (K + 1) u) -
        F u (directFinePicard hJ s h z m F (K + 1) u)‖ ≤ 5 / 3 * ε) ∧
    (∀ u ∈ Icc s (s + h),
      ∃ d' d : E, HasDerivAt (dirApproxFinePicard hJ s h z m' F' (K + 1)) d' u ∧
        HasDerivAt (directFinePicard hJ s h z m F (K + 1)) d u ∧
        ‖d' - d‖ ≤ (2 + 5 * ΛI) * ε) := by
  have hst := dirApproxFinePicard_stability_simple_upTo hJ s hh hh2 (by linarith) hΛ z m m' F F' hL hε
    hm (K + 1) (fun k hk => hest k (by omega)) (fun k hk => hLip k (by omega)) hκ
  have hLD := dirApprox_mul_le_five_thirds hΛ1 hε hκ
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · exact ((hLip (K + 1) le_rfl u hu).trans
      (mul_le_mul_of_nonneg_left (hst (K + 1) le_rfl u hu) hL)).trans hLD
  · obtain ⟨d', d, h1, h2, h3⟩ := dirApproxFinePicard_derivative_stability hJ s hh z m m' F F' hL hm K
      (hest K le_rfl) (hLip K (by omega)) (hst K (by omega)) hI hu
    refine ⟨d', d, h1, h2, h3.trans ?_⟩
    have he := exp_le_one_add_two_mul hh.le hh2
    have hB : (1 + Real.exp h) * ε + L * (4 / 3 * (2 + 3 * Λ) * h * ε) ≤ 5 * ε := by
      nlinarith
    have : ΛI * ((1 + Real.exp h) * ε + L * (4 / 3 * (2 + 3 * Λ) * h * ε)) ≤ ΛI * (5 * ε) :=
      mul_le_mul_of_nonneg_left hB hΛI
    nlinarith

end SqrtDiffusion.Algorithm.DirectApprox
