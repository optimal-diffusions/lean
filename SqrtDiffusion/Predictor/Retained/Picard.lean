import SqrtDiffusion.Predictor.Retained.Bounds
import SqrtDiffusion.Predictor.NodalErrorStability

/-!
# The retained Picard iteration and its nodal-error stability

The stored iteration of `eq:picard-update` / `eq:approximate-picard-update`:
`Z^{[0]} = Z^E`, `Z^{[k+1]} = Z^E + 𝒰 f^{[k]}`, with the Euler trajectory
`Z^E(u) = z + (e^{u-s} - 1) m̂_s^cache` and the centered nodal data
`f^{[k]}(u_j) = m̂^est(Z^{[k]}_{u_j}) - m̂_{u_j}^cache`, `m̂_u^cache = e^{u-s} m̂_s^cache`.

It is an instance of the generic nodal Picard scheme `nodalPicard` of
`DirectPicardContraction.lean`, with nodes the Lobatto nodes of the subintervals `I_ι` and
operator the nested operator `retainedCorrection`.  The exact-score recurrence
(`eq:picard-update`) is the case `F = m`, cache `m_s(z)`; the estimated recurrence is the case
`F = m̂^est`, cache `m̂_s^cache`.  The estimate field `F u x = m̂^est(x)` at the nominal point
`(u, x)` is a fixed (deterministic) function: the randomness of the estimates is frozen.
-/

noncomputable section

open Set

namespace SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N M : ℕ}

/-- The cached mean rescaled to time `u`: `m̂_u^cache = e^{u-s} m̂_s^cache`
(no additional score evaluation). -/
def retainedCachedMean (s : ℝ) (m : E) (u : ℝ) : E := Real.exp (u - s) • m

/-- The nodal index set and nodes of the retained scheme: node `j` of the subinterval `I_ι`. -/
def retainedPicardNode (hN : 0 < N) (x : Fin (M + 1) → ℝ) (p : Fin M × Fin (N + 1)) : ℝ :=
  retainedNode hN x p.1 p.2

/-- The nested operator acting on nodal data indexed by `(ι, j)`. -/
def retainedPicardOp (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)
    (w : Fin M × Fin (N + 1) → E) : ℝ → E :=
  retainedCorrection hN s x (fun i j => w (i, j))

/-- The retained Picard iterates `Z^{[k]}` for a cache `m` (the cached estimate `m̂_s^cache`) and a
field `F u x` (the estimate `m̂^est` at the nominal point `(u, x)`; the exact posterior mean for the
exact-score recurrence). -/
def retainedPicard (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z m : E) (F : ℝ → E → E) :
    ℕ → ℝ → E :=
  nodalPicard (retainedPicardNode hN x) (retainedPicardOp hN s x) s z m F

/-- The centered nodal data of a curve: `f(u_{ι,j}) = F(u_{ι,j}, Y(u_{ι,j})) - e^{u-s} m`. -/
def retainedNodalData (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (m : E) (F : ℝ → E → E)
    (Y : ℝ → E) : Fin M → Fin (N + 1) → E :=
  fun i j => F (retainedNode hN x i j) (Y (retainedNode hN x i j)) -
    retainedCachedMean s m (retainedNode hN x i j)

theorem retainedPicard_zero (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z m : E)
    (F : ℝ → E → E) : retainedPicard hN s x z m F 0 = directEulerCurve s z m := rfl

/-- **`eq:approximate-picard-update`** (and `eq:picard-update` for `F = m`, cache `m_s(z)`):
`Z^{[k+1]}(u) = Z^E(u) + (𝒰 f^{[k]})(u)` with `f^{[k]}(u_j) = F(u_j, Z^{[k]}_{u_j}) - m̂^cache_{u_j}`. -/
theorem retainedPicard_succ (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z m : E)
    (F : ℝ → E → E) (k : ℕ) (u : ℝ) :
    retainedPicard hN s x z m F (k + 1) u = directEulerCurve s z m u +
      retainedCorrection hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) u := rfl

/-- **The estimated and the exact-score recurrences apply the same operator to different nodal
data** (item (4)): the difference of the iterates is the difference of the Euler trajectories plus
`𝒰` applied to the difference of the centered nodal data. -/
theorem retainedPicard_succ_sub (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ) (z m m' : E)
    (F F' : ℝ → E → E) (k : ℕ) (u : ℝ) :
    retainedPicard hN s x z m' F' (k + 1) u - retainedPicard hN s x z m F (k + 1) u =
      (directEulerCurve s z m' u - directEulerCurve s z m u) +
        retainedCorrection hN s x
          (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
            retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) u := by
  rw [retainedPicard_succ, retainedPicard_succ, retainedCorrection_sub]
  abel

section Instance

variable (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)

include hm

theorem retainedPicardNode_mem (p : Fin M × Fin (N + 1)) :
    retainedPicardNode hN x p ∈ Icc s (s + h) := by
  unfold retainedPicardNode
  have hp := retainedNode_mem (hN := hN) hm p.1 p.2
  refine ⟨(retainedMesh_s_le hm hp), ?_⟩
  have := retainedMesh_sub_le hm hp
  linarith

/-- The retained scheme as a generic nodal Picard scheme with `Λ = Λ_N² e^h`. -/
def retainedNodalOperator : NodalOperator (Fin M × Fin (N + 1)) E s h (retainedOperatorConstant N h)
    where
  node := retainedPicardNode hN x
  op := retainedPicardOp hN s x
  node_mem := retainedPicardNode_mem hN hm
  op_sub v w u := retainedCorrection_sub hN s x (fun i j => v (i, j)) (fun i j => w (i, j)) u
  op_continuous _ := continuous_retainedCorrection (hN := hN) _
  lam_nonneg := retainedOperatorConstant_nonneg N h
  op_bound v _ hB hv _ hu :=
    norm_retainedCorrection_le hN hm (fun i j => v (i, j)) (fun k =>
      (pi_norm_le_iff_of_nonneg hB).mpr fun j => hv (k, j)) hu

theorem retainedNodalOperator_picard (z m : E) (F : ℝ → E → E) :
    (retainedNodalOperator hN hm).picard z m F = retainedPicard hN s x z m F := rfl

end Instance

/-! ### Stability under nodal errors (`lem:picard-error-stability`, deterministic layer) -/

section Stability

variable (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ}

include hm

/-- Difference of the centered nodal data at one node: estimate error `ε`, rescaled cache error
`e^{u-s}ε`, and the change of the exact field between the two curves, `≤ L D`. -/
theorem norm_retainedNodalData_sub_le (Y' Y : ℝ → E) (i : Fin M) (j : Fin (N + 1)) {D : ℝ}
    (hL : 0 ≤ L) (hcache : ‖m' - m‖ ≤ ε)
    (hest : ‖F' (retainedNode hN x i j) (Y' (retainedNode hN x i j)) -
      F (retainedNode hN x i j) (Y' (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ‖F (retainedNode hN x i j) (Y' (retainedNode hN x i j)) -
      F (retainedNode hN x i j) (Y (retainedNode hN x i j))‖ ≤
        L * ‖Y' (retainedNode hN x i j) - Y (retainedNode hN x i j)‖)
    (hD : ‖Y' (retainedNode hN x i j) - Y (retainedNode hN x i j)‖ ≤ D) :
    ‖(retainedNodalData hN s x m' F' Y' - retainedNodalData hN s x m F Y) i j‖ ≤
      (1 + Real.exp h) * ε + L * D := by
  have hp := retainedPicardNode_mem hN hm (i, j)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have h1 : ‖directCenteredField F' s m' Y' (retainedNode hN x i j) -
      directCenteredField F s m Y (retainedNode hN x i j)‖ ≤
      (1 + Real.exp (retainedNode hN x i j - s)) * ε + L * D :=
    norm_directCenteredField_sub_le s m m' F F' Y' Y hp.1 hcache hest hLip hL hD
  have h2 : Real.exp (retainedNode hN x i j - s) ≤ Real.exp h :=
    Real.exp_le_exp.mpr (by have := hp.2; simp only [retainedPicardNode] at this; linarith)
  have h3 : (1 + Real.exp (retainedNode hN x i j - s)) * ε ≤ (1 + Real.exp h) * ε := by gcongr
  simp only [Pi.sub_apply, retainedNodalData, retainedCachedMean]
  have : F' (retainedNode hN x i j) (Y' (retainedNode hN x i j)) -
      Real.exp (retainedNode hN x i j - s) • m' -
      (F (retainedNode hN x i j) (Y (retainedNode hN x i j)) -
        Real.exp (retainedNode hN x i j - s) • m) =
      directCenteredField F' s m' Y' (retainedNode hN x i j) -
        directCenteredField F s m Y (retainedNode hN x i j) := rfl
  rw [this]
  linarith

/-- **One step of the recurrence** `Δ_{k+1} ≤ A h ε + B h L Δ_k` of `eq:picard-error-recurrence`,
with the explicit constants `A = (e^h - 1)/h + Λ_op (1 + e^h)` and `B = Λ_op = Λ_N² e^h`:
if all `Δ_k(u) ≤ D` on `[s, s+h]`, then
`Δ_{k+1}(u) ≤ ((e^h - 1) + Λ_op h (1 + e^h)) ε + Λ_op h L D`. -/
theorem retainedPicard_error_step (hL : 0 ≤ L) (hcache : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    (k : ℕ) {D : ℝ}
    (hD : ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖ ≤ D) :
    ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' (k + 1) u - retainedPicard hN s x z m F (k + 1) u‖ ≤
        ((Real.exp h - 1) * ε + retainedOperatorConstant N h * h * (1 + Real.exp h) * ε) +
          retainedOperatorConstant N h * h * L * D := by
  intro u hu
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hh := retainedMesh_h_pos hm
  have hΛ := retainedOperatorConstant_nonneg N h
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, by linarith⟩)
  have hdata : ∀ (i : Fin M) (j : Fin (N + 1)),
      ‖(retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
        retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i j‖ ≤
        (1 + Real.exp h) * ε + L * D := fun i j =>
    norm_retainedNodalData_sub_le hN hm m m' F F' _ _ i j hL hcache (hest k i j)
      (hLip k _ (retainedPicardNode_mem hN hm (i, j)))
      (hD _ (retainedPicardNode_mem hN hm (i, j)))
  have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * D := by
    have := Real.exp_pos h; positivity
  have hcorr := norm_retainedCorrection_le hN hm _ (B := (1 + Real.exp h) * ε + L * D)
    (fun i => (pi_norm_le_iff_of_nonneg hB0).mpr (hdata i)) hu
  have hE := norm_directEulerCurve_sub_le s z m m' hu.1
  have hexp : Real.exp (u - s) - 1 ≤ Real.exp h - 1 := by
    have := Real.exp_le_exp.mpr (show u - s ≤ h by linarith [hu.2])
    linarith
  have hE' : ‖directEulerCurve s z m' u - directEulerCurve s z m u‖ ≤ (Real.exp h - 1) * ε := by
    refine hE.trans ?_
    have : 0 ≤ Real.exp (u - s) - 1 := by
      linarith [Real.add_one_le_exp (u - s), show 0 ≤ u - s by linarith [hu.1]]
    exact mul_le_mul hexp hcache (norm_nonneg _) (by linarith)
  rw [retainedPicard_succ_sub]
  refine (norm_add_le _ _).trans ((add_le_add hE' hcorr).trans ?_)
  have hus : u - s ≤ h := by linarith [hu.2]
  have hBΛ : 0 ≤ retainedOperatorConstant N h * ((1 + Real.exp h) * ε + L * D) :=
    mul_nonneg hΛ hB0
  have : retainedOperatorConstant N h * ((1 + Real.exp h) * ε + L * D) * (u - s) ≤
      retainedOperatorConstant N h * ((1 + Real.exp h) * ε + L * D) * h :=
    mul_le_mul_of_nonneg_left hus hBΛ
  nlinarith

/-- **Stability under nodal errors**, closed form (`eq:picard-error-recurrence`, first part): for
`κ = Λ_op h L < 1`, every iterate satisfies
`‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ ((e^h-1) + Λ_op h (1+e^h)) ε / (1 - κ)`,
`Λ_op = Λ_N² e^h`.  Here `F, F'` are the exact and estimated fields, `m, m'` the exact and cached
means, and `ε` bounds the cache error and the estimate error at every node of every iterate. -/
theorem retainedPicard_stability (hL : 0 ≤ L) (hcache : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    (hκ : retainedOperatorConstant N h * h * L < 1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖ ≤
        ((Real.exp h - 1) * ε + retainedOperatorConstant N h * h * (1 + Real.exp h) * ε) /
          (1 - retainedOperatorConstant N h * h * L) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hh := retainedMesh_h_pos hm
  exact (retainedNodalOperator hN hm).picard_stability z m m' F F' hL hε0 hh.le hcache
    (fun k p => hest k p.1 p.2) hLip hκ k

/-- **Stability under nodal errors, simple form** (the `≲_log hε` statement of
`eq:picard-error-recurrence` with explicit constants): for `h ≤ 1/2` and
`κ = Λ_op h L ≤ 1/2`, `‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ 2 (2 + 3Λ_op) h ε` for every `k`. -/
theorem retainedPicard_stability_simple (hL : 0 ≤ L) (hh2 : h ≤ 1 / 2) (hcache : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    (hκ : retainedOperatorConstant N h * h * L ≤ 1 / 2) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖ ≤
        2 * (2 + 3 * retainedOperatorConstant N h) * h * ε := by
  intro u hu
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hh := retainedMesh_h_pos hm
  have hΛ := retainedOperatorConstant_nonneg N h
  have hκ0 : 0 ≤ retainedOperatorConstant N h * h * L := by positivity
  have h1 := retainedPicard_stability hN hm z m m' F F' hL hcache hest hLip (by linarith) k u hu
  refine h1.trans ?_
  have hpos : 0 < 1 - retainedOperatorConstant N h * h * L := by linarith
  rw [div_le_iff₀ hpos]
  have he := exp_le_one_add_two_mul hh.le hh2
  have hc : (Real.exp h - 1) * ε + retainedOperatorConstant N h * h * (1 + Real.exp h) * ε ≤
      (2 + 3 * retainedOperatorConstant N h) * h * ε := by
    have : (Real.exp h - 1) * ε ≤ 2 * h * ε := by gcongr; linarith
    have : retainedOperatorConstant N h * h * (1 + Real.exp h) * ε ≤
        retainedOperatorConstant N h * h * 3 * ε := by gcongr; linarith
    nlinarith
  have hA : 0 ≤ (2 + 3 * retainedOperatorConstant N h) * h * ε := by positivity
  nlinarith

/-- **The difference of centered nodal data is `O(ε)` uniformly in `k`**
(proof of `lem:picard-error-stability`): under `h ≤ 1/2` and `Λ_op h L ≤ 1/2`, at every node of
every iterate the centered nodal data of the estimated and exact-score iterations differ by at most
`7 ε`. -/
theorem retainedPicard_nodalData_sub_le (hL : 0 ≤ L) (hh2 : h ≤ 1 / 2) (hcache : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    (hκ : retainedOperatorConstant N h * h * L ≤ 1 / 2) (k : ℕ) (i : Fin M) (j : Fin (N + 1)) :
    ‖(retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
      retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i j‖ ≤ 7 * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hh := retainedMesh_h_pos hm
  have hΛ16 := sixteen_le_retainedOperatorConstant N hh.le
  set Λ := retainedOperatorConstant N h with hΛdef
  have hD := retainedPicard_stability_simple hN hm z m m' F F' hL hh2 hcache hest hLip hκ k
  have hp := retainedPicardNode_mem hN hm (i, j)
  have h1 := norm_retainedNodalData_sub_le hN hm m m' F F' (retainedPicard hN s x z m' F' k)
    (retainedPicard hN s x z m F k) i j hL hcache (hest k i j) (hLip k _ hp) (hD _ hp)
  refine h1.trans ?_
  have he := exp_le_one_add_two_mul hh.le hh2
  have hhL : 0 ≤ h * L := by positivity
  have hhL2 : h * L ≤ 1 / 32 := by nlinarith
  have : L * (2 * (2 + 3 * Λ) * h * ε) ≤ 4 * ε := by
    have : L * (2 * (2 + 3 * Λ) * h * ε) = (4 * (h * L) + 6 * (Λ * h * L)) * ε := by ring
    rw [this]
    have : 4 * (h * L) + 6 * (Λ * h * L) ≤ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hε0 |>.trans (by linarith)
  nlinarith

end Stability

/-! ### Derivatives of the candidate and their stability -/

section Derivative

variable (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)
  (z m m' : E) (F F' : ℝ → E → E) {L ε : ℝ}

include hm

/-- Derivative of the candidate `Z^{[k+1]}` from within a closed subinterval `I_ι` (including both
endpoints): `e^{u-s} m̂^cache + (ω ℐ_{J,I_ι}g)'(u)`. -/
theorem hasDerivWithinAt_retainedPicard_succ (k : ℕ) (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    HasDerivWithinAt (retainedPicard hN s x z m F (k + 1))
      (Real.exp (u - s) • m + retainedPieceDeriv hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i u)
      (Icc (x i.castSucc) (x i.succ)) u :=
  (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt.add
    (hasDerivWithinAt_retainedCorrection hm _ i hu)

/-- Genuine right derivative of `Z^{[k+1]}` at the left breakpoint of `I_ι`. -/
theorem hasDerivWithinAt_retainedPicard_succ_right (k : ℕ) (i : Fin M) :
    HasDerivWithinAt (retainedPicard hN s x z m F (k + 1))
      (Real.exp (x i.castSucc - s) • m + retainedPieceDeriv hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i (x i.castSucc))
      (Ici (x i.castSucc)) (x i.castSucc) :=
  (hasDerivAt_directEulerCurve s z m _).hasDerivWithinAt.add
    (hasDerivWithinAt_retainedCorrection_right hm _ i)

/-- Genuine left derivative of `Z^{[k+1]}` at the right breakpoint of `I_ι`. -/
theorem hasDerivWithinAt_retainedPicard_succ_left (k : ℕ) (i : Fin M) :
    HasDerivWithinAt (retainedPicard hN s x z m F (k + 1))
      (Real.exp (x i.succ - s) • m + retainedPieceDeriv hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i (x i.succ))
      (Iic (x i.succ)) (x i.succ) :=
  (hasDerivAt_directEulerCurve s z m _).hasDerivWithinAt.add
    (hasDerivWithinAt_retainedCorrection_left hm _ i)

/-- On the startup interval the iterates keep the Euler trajectory. -/
theorem retainedPicard_succ_of_le_startup (k : ℕ) {u : ℝ} (hu : u ≤ x 0) :
    retainedPicard hN s x z m F (k + 1) u = directEulerCurve s z m u := by
  rw [retainedPicard_succ, retainedCorrection_of_le_startup hm _ hu, add_zero]

/-- Derivative of the candidate on the startup interval (from within `(-∞, x_0]`): the Euler
derivative `e^{u-s} m̂^cache`. -/
theorem hasDerivWithinAt_retainedPicard_succ_startup (k : ℕ) {u : ℝ} (hu : u ≤ x 0) :
    HasDerivWithinAt (retainedPicard hN s x z m F (k + 1)) (Real.exp (u - s) • m)
      (Iic (x 0)) u :=
  (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt.congr_of_mem
    (fun _ hw => retainedPicard_succ_of_le_startup hN hm z m F k hw)
    (show u ∈ Iic (x 0) from hu)

/-- Difference of the derivative values of two updates on `I_ι` (estimated and exact-score), with
`D` bounding `‖Ẑ^{[k]} - Z^{[k]}‖` on `[s, s+h]`:
`≤ e^h ε + Λ'_op ((1+e^h)ε + L D)`, `Λ'_op = retainedDerivConstant N h`. -/
theorem norm_retainedUpdate_derivative_sub_le (hL : 0 ≤ L) (hcache : ‖m' - m‖ ≤ ε)
    (k : ℕ)
    (hest : ∀ (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    {D : ℝ}
    (hD : ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖ ≤ D)
    (i : Fin M) {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ‖(Real.exp (u - s) • m' + retainedPieceDeriv hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k)) i u) -
      (Real.exp (u - s) • m + retainedPieceDeriv hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i u)‖ ≤
      Real.exp h * ε + retainedDerivConstant N h * ((1 + Real.exp h) * ε + L * D) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hh := retainedMesh_h_pos hm
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, by linarith⟩)
  have hdata : ∀ (i : Fin M) (j : Fin (N + 1)),
      ‖(retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
        retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i j‖ ≤
        (1 + Real.exp h) * ε + L * D := fun i j =>
    norm_retainedNodalData_sub_le hN hm m m' F F' _ _ i j hL hcache (hest i j)
      (hLip _ (retainedPicardNode_mem hN hm (i, j)))
      (hD _ (retainedPicardNode_mem hN hm (i, j)))
  have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * D := by
    have := Real.exp_pos h; positivity
  have hder := norm_retainedPieceDeriv_le hN hm
    (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
      retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i
    (B := (1 + Real.exp h) * ε + L * D)
    (fun k' _ => (pi_norm_le_iff_of_nonneg hB0).mpr (hdata k')) hu
  rw [retainedPieceDeriv_sub] at hder
  have heq : (Real.exp (u - s) • m' + retainedPieceDeriv hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k)) i u) -
      (Real.exp (u - s) • m + retainedPieceDeriv hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i u) =
      Real.exp (u - s) • (m' - m) + (retainedPieceDeriv hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k)) i u -
        retainedPieceDeriv hN s x
          (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i u) := by
    rw [smul_sub]; abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ hder)
  refine (norm_exp_smul_sub_le s u m m' hcache).trans ?_
  have : Real.exp (u - s) ≤ Real.exp h :=
    Real.exp_le_exp.mpr (retainedMesh_sub_le hm hu)
  exact mul_le_mul_of_nonneg_right this hε0

/-- **Derivative stability of the candidate on `I_ι`** (`eq:picard-error-stability`, first term):
the within-`I_ι` derivatives of the estimated and exact-score updates `Z^{[k+1]}` exist at every
`u ∈ I_ι` (both endpoints included) and differ by at most
`e^h ε + Λ'_op ((1+e^h)ε + L D)`. -/
theorem retainedPicard_derivative_stability (hL : 0 ≤ L) (hcache : ‖m' - m‖ ≤ ε) (k : ℕ)
    (hest : ∀ (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    {D : ℝ}
    (hD : ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖ ≤ D)
    (i : Fin M) {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ∃ d' d : E,
      HasDerivWithinAt (retainedPicard hN s x z m' F' (k + 1)) d' (Icc (x i.castSucc) (x i.succ)) u ∧
      HasDerivWithinAt (retainedPicard hN s x z m F (k + 1)) d (Icc (x i.castSucc) (x i.succ)) u ∧
      ‖d' - d‖ ≤ Real.exp h * ε + retainedDerivConstant N h * ((1 + Real.exp h) * ε + L * D) :=
  ⟨_, _, hasDerivWithinAt_retainedPicard_succ hN hm z m' F' k i hu,
    hasDerivWithinAt_retainedPicard_succ hN hm z m F k i hu,
    norm_retainedUpdate_derivative_sub_le hN hm z m m' F F' hL hcache k hest hLip hD i hu⟩

/-- **One-sided derivatives at a shared breakpoint, from the left** (the subinterval `I_ι` ends at
`t = x_{ι+1}`): the left derivatives of the estimated and exact-score updates differ by at most
the same bound. -/
theorem retainedPicard_derivative_stability_left (hL : 0 ≤ L) (hcache : ‖m' - m‖ ≤ ε) (k : ℕ)
    (hest : ∀ (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    {D : ℝ}
    (hD : ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖ ≤ D)
    (i : Fin M) :
    ∃ d' d : E,
      HasDerivWithinAt (retainedPicard hN s x z m' F' (k + 1)) d' (Iic (x i.succ)) (x i.succ) ∧
      HasDerivWithinAt (retainedPicard hN s x z m F (k + 1)) d (Iic (x i.succ)) (x i.succ) ∧
      ‖d' - d‖ ≤ Real.exp h * ε + retainedDerivConstant N h * ((1 + Real.exp h) * ε + L * D) :=
  ⟨_, _, hasDerivWithinAt_retainedPicard_succ_left hN hm z m' F' k i,
    hasDerivWithinAt_retainedPicard_succ_left hN hm z m F k i,
    norm_retainedUpdate_derivative_sub_le hN hm z m m' F F' hL hcache k hest hLip hD i
      ⟨(retainedMesh_lt hm i).le, le_rfl⟩⟩

/-- **One-sided derivatives at a shared breakpoint, from the right** (the subinterval `I_ι` starts
at `t = x_ι`). -/
theorem retainedPicard_derivative_stability_right (hL : 0 ≤ L) (hcache : ‖m' - m‖ ≤ ε) (k : ℕ)
    (hest : ∀ (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    {D : ℝ}
    (hD : ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖ ≤ D)
    (i : Fin M) :
    ∃ d' d : E,
      HasDerivWithinAt (retainedPicard hN s x z m' F' (k + 1)) d' (Ici (x i.castSucc))
        (x i.castSucc) ∧
      HasDerivWithinAt (retainedPicard hN s x z m F (k + 1)) d (Ici (x i.castSucc))
        (x i.castSucc) ∧
      ‖d' - d‖ ≤ Real.exp h * ε + retainedDerivConstant N h * ((1 + Real.exp h) * ε + L * D) :=
  ⟨_, _, hasDerivWithinAt_retainedPicard_succ_right hN hm z m' F' k i,
    hasDerivWithinAt_retainedPicard_succ_right hN hm z m F k i,
    norm_retainedUpdate_derivative_sub_le hN hm z m m' F F' hL hcache k hest hLip hD i
      ⟨le_rfl, (retainedMesh_lt hm i).le⟩⟩

/-- **Startup interval** (the Euler estimates also cover it): for `u ≤ x_0`, the derivatives of
the estimated and exact-score updates from within `(-∞, x_0]` are the Euler derivatives and differ by
at most `e^h ε`. -/
theorem retainedPicard_startup_derivative_stability (hcache : ‖m' - m‖ ≤ ε) (k : ℕ)
    {u : ℝ} (hu : u ∈ Icc s (x 0)) :
    ∃ d' d : E,
      HasDerivWithinAt (retainedPicard hN s x z m' F' (k + 1)) d' (Iic (x 0)) u ∧
      HasDerivWithinAt (retainedPicard hN s x z m F (k + 1)) d (Iic (x 0)) u ∧
      ‖d' - d‖ ≤ Real.exp h * ε := by
  refine ⟨_, _, hasDerivWithinAt_retainedPicard_succ_startup hN hm z m' F' k hu.2,
    hasDerivWithinAt_retainedPicard_succ_startup hN hm z m F k hu.2, ?_⟩
  rw [← smul_sub]
  refine (norm_exp_smul_sub_le s u m m' hcache).trans ?_
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have h1 : Real.exp (u - s) ≤ Real.exp h := by
    refine Real.exp_le_exp.mpr ?_
    have h2 : x 0 ≤ x (Fin.last M) := hm.strictMono.monotone (Fin.zero_le _)
    linarith [hu.2, hm.last_eq]
  exact mul_le_mul_of_nonneg_right h1 hε0

omit hm in
/-- **Stability of the mean along the candidate**: if the exact field is `L`-Lipschitz between
corresponding iterates (the hypothesis `|Dm_u| ≤ L` along the real segments between them, in the
form `hLip`) and `D` bounds the iterates' difference, then
`‖m_u(Ẑ^{[k]}_u) - m_u(Z^{[k]}_u)‖ ≤ L D` on `[s, s+h]`. -/
theorem retainedPicard_mean_stability (k : ℕ)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    (hL : 0 ≤ L) {D : ℝ}
    (hD : ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖ ≤ D) :
    ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤ L * D :=
  fun u hu => (hLip u hu).trans (mul_le_mul_of_nonneg_left (hD u hu) hL)

/-- **Displacement at the auxiliary points** (`eq:picard-error-recurrence`, last claim): at the
corresponding auxiliary points `x^{aux,[k]}_{ι,r,±} = Z^E(u_+) ± C_* ω_{u_+} J ρ_J^r ĝ_{ι,r}^{[k]}`
of the estimated and exact-score iterations,
`‖x̂^{aux} - x^{aux}‖ ≤ (e^{u_+-s} - 1) ε + |ω_{u_+}| · 2 C_* e^{c_ρ} J Λ ((1+e^h) ε + L D)`,
where `D` bounds `‖Ẑ^{[k]} - Z^{[k]}‖` on `[s,s+h]`.  `σ = ±1` is the sign, `uPlus = u_+ ≥ s`. -/
theorem retainedAuxPoint_stability (hL : 0 ≤ L) (hcache : ‖m' - m‖ ≤ ε) (k : ℕ)
    (hest : ∀ (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    {D : ℝ}
    (hD : ∀ u ∈ Icc s (s + h),
      ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖ ≤ D)
    {Cstar cρ ωp σ uPlus : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (huPlus : s ≤ uPlus)
    (i : Fin M) (r : Fin (N + 1)) :
    ‖retainedAuxPoint hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k))
        Cstar (rhoJ cρ (N + 1)) ωp σ (directEulerCurve s z m' uPlus) i r -
      retainedAuxPoint hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k))
        Cstar (rhoJ cρ (N + 1)) ωp σ (directEulerCurve s z m uPlus) i r‖ ≤
      (Real.exp (uPlus - s) - 1) * ε +
        |σ * ωp| * (2 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) *
          (retainedLebesgue N * ((1 + Real.exp h) * ε + L * D))) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hh := retainedMesh_h_pos hm
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, by linarith⟩)
  have hdata : ∀ (i : Fin M) (j : Fin (N + 1)),
      ‖(retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
        retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i j‖ ≤
        (1 + Real.exp h) * ε + L * D := fun i j =>
    norm_retainedNodalData_sub_le hN hm m m' F F' _ _ i j hL hcache (hest i j)
      (hLip _ (retainedPicardNode_mem hN hm (i, j)))
      (hD _ (retainedPicardNode_mem hN hm (i, j)))
  have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * D := by
    have := Real.exp_pos h; positivity
  have hV := norm_retainedScaledCoefficient_rhoJ_le hN hm
    (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
      retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i r hC hc
    (B := (1 + Real.exp h) * ε + L * D)
    (fun k' _ => (pi_norm_le_iff_of_nonneg hB0).mpr (hdata k'))
  have heq : retainedAuxPoint hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k))
        Cstar (rhoJ cρ (N + 1)) ωp σ (directEulerCurve s z m' uPlus) i r -
      retainedAuxPoint hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k))
        Cstar (rhoJ cρ (N + 1)) ωp σ (directEulerCurve s z m uPlus) i r =
      (directEulerCurve s z m' uPlus - directEulerCurve s z m uPlus) +
        (σ * ωp) • retainedScaledCoefficient hN s x
          (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
            retainedNodalData hN s x m F (retainedPicard hN s x z m F k))
          Cstar (rhoJ cρ (N + 1)) i r := by
    simp only [retainedAuxPoint, retainedScaledCoefficient_sub, smul_sub]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_directEulerCurve_sub_le s z m m' huPlus).trans
    (mul_le_mul_of_nonneg_left hcache (by
      linarith [Real.add_one_le_exp (uPlus - s), show 0 ≤ uPlus - s by linarith]))) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)

/-- **Displacement at the auxiliary points, simple form**: under `h ≤ 1/2` and `Λ_op h L ≤ 1/2`,
the corresponding auxiliary points of the estimated and exact-score iterations `k` differ by at most
`(e^{u_+-s} - 1) ε + 14 |σ ω_{u_+}| C_* e^{c_ρ} J Λ ε`, uniformly in `k`. -/
theorem retainedAuxPoint_stability_simple (hL : 0 ≤ L) (hh2 : h ≤ 1 / 2) (hcache : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    (hκ : retainedOperatorConstant N h * h * L ≤ 1 / 2) (k : ℕ)
    {Cstar cρ ωp σ uPlus : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (huPlus : s ≤ uPlus)
    (i : Fin M) (r : Fin (N + 1)) :
    ‖retainedAuxPoint hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k))
        Cstar (rhoJ cρ (N + 1)) ωp σ (directEulerCurve s z m' uPlus) i r -
      retainedAuxPoint hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k))
        Cstar (rhoJ cρ (N + 1)) ωp σ (directEulerCurve s z m uPlus) i r‖ ≤
      (Real.exp (uPlus - s) - 1) * ε +
        |σ * ωp| * (14 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * retainedLebesgue N * ε) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hdata := retainedPicard_nodalData_sub_le hN hm z m m' F F' hL hh2 hcache hest hLip hκ k
  have hB0 : 0 ≤ 7 * ε := by positivity
  have hV := norm_retainedScaledCoefficient_rhoJ_le hN hm
    (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
      retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i r hC hc (B := 7 * ε)
    (fun k' _ => (pi_norm_le_iff_of_nonneg hB0).mpr (fun j => hdata k' j))
  have heq : retainedAuxPoint hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k))
        Cstar (rhoJ cρ (N + 1)) ωp σ (directEulerCurve s z m' uPlus) i r -
      retainedAuxPoint hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k))
        Cstar (rhoJ cρ (N + 1)) ωp σ (directEulerCurve s z m uPlus) i r =
      (directEulerCurve s z m' uPlus - directEulerCurve s z m uPlus) +
        (σ * ωp) • retainedScaledCoefficient hN s x
          (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
            retainedNodalData hN s x m F (retainedPicard hN s x z m F k))
          Cstar (rhoJ cρ (N + 1)) i r := by
    simp only [retainedAuxPoint, retainedScaledCoefficient_sub, smul_sub]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_directEulerCurve_sub_le s z m m' huPlus).trans
    (mul_le_mul_of_nonneg_left hcache (by
      linarith [Real.add_one_le_exp (uPlus - s), show 0 ≤ uPlus - s by linarith]))) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hV (abs_nonneg _)).trans (le_of_eq ?_)
  ring

/-- **The look-ahead auxiliary points** (`u_+ = s + 3h`, `ω_{u_+} = sinh 3h`, `σ = ±1`): for
`h ≤ 1/6` the corresponding auxiliary points differ by at most
`6 h ε (1 + 14 C_* e^{c_ρ} J Λ)`, i.e. `≲_log h ε`, uniformly in the iteration index. -/
theorem retainedAuxPoint_stability_lookahead (hL : 0 ≤ L) (hh6 : h ≤ 1 / 6)
    (hcache : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    (hκ : retainedOperatorConstant N h * h * L ≤ 1 / 2) (k : ℕ)
    {Cstar cρ σ : ℝ} (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ) (hσ : |σ| = 1)
    (i : Fin M) (r : Fin (N + 1)) :
    ‖retainedAuxPoint hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k))
        Cstar (rhoJ cρ (N + 1)) (Real.sinh (3 * h)) σ (directEulerCurve s z m' (s + 3 * h)) i r -
      retainedAuxPoint hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k))
        Cstar (rhoJ cρ (N + 1)) (Real.sinh (3 * h)) σ (directEulerCurve s z m (s + 3 * h)) i r‖ ≤
      6 * h * ε * (1 + 14 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * retainedLebesgue N) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hh := retainedMesh_h_pos hm
  have hΛ := retainedLebesgue_pos N
  have h1 := retainedAuxPoint_stability_simple hN hm z m m' F F' hL (by linarith) hcache hest hLip
    hκ k hC hc (uPlus := s + 3 * h) (σ := σ) (ωp := Real.sinh (3 * h)) (by linarith) i r
  refine h1.trans ?_
  rw [show s + 3 * h - s = 3 * h by ring]
  have he1 : Real.exp (3 * h) - 1 ≤ 6 * h := by
    have := exp_sub_one_le_two_mul (by positivity : 0 ≤ 3 * h) (by linarith)
    linarith
  have he2 : Real.exp (3 * h) ≤ 2 := by
    have := exp_le_one_add_two_mul (by positivity : 0 ≤ 3 * h) (by linarith)
    linarith
  have hs : |σ * Real.sinh (3 * h)| ≤ 6 * h := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
    have := retained_sinh_le_mul_exp (by positivity : 0 ≤ 3 * h)
    nlinarith
  have hK : 0 ≤ 14 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * retainedLebesgue N * ε := by
    have := Real.exp_pos cρ
    positivity
  calc (Real.exp (3 * h) - 1) * ε +
        |σ * Real.sinh (3 * h)| * (14 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) *
          retainedLebesgue N * ε)
      ≤ (6 * h) * ε + (6 * h) * (14 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) *
          retainedLebesgue N * ε) := by
        gcongr
    _ = _ := by ring

omit hm in
/-- `L D ≤ 4 ε` for `D = 2(2 + 3Λ_op) h ε`, under `Λ_op h L ≤ 1/2`. -/
theorem retained_mul_stability_le (hL : 0 ≤ L) (hε0 : 0 ≤ ε) (hh : 0 < h)
    (hκ : retainedOperatorConstant N h * h * L ≤ 1 / 2) :
    L * (2 * (2 + 3 * retainedOperatorConstant N h) * h * ε) ≤ 4 * ε := by
  have hΛ16 := sixteen_le_retainedOperatorConstant N hh.le
  set Λ := retainedOperatorConstant N h
  have hhL : 0 ≤ h * L := by positivity
  have hhL2 : h * L ≤ 1 / 32 := by nlinarith
  have : L * (2 * (2 + 3 * Λ) * h * ε) = (4 * (h * L) + 6 * (Λ * h * L)) * ε := by ring
  rw [this]
  have : 4 * (h * L) + 6 * (Λ * h * L) ≤ 4 := by nlinarith
  exact mul_le_mul_of_nonneg_right this hε0

/-- **Final-candidate derivative stability, simple form** (`eq:picard-error-stability`, first
term): under `h ≤ 1/2` and `Λ_op h L ≤ 1/2`, the within-`I_ι` derivatives of the estimated and
exact-score updates `Z^{[k+1]}` (the final candidates for `k + 1 = K_Pic`) differ by at most
`(e^h + 7 Λ'_op) ε`, at every `u ∈ I_ι`, both endpoints included. -/
theorem retainedPicard_derivative_stability_simple (hL : 0 ≤ L) (hh2 : h ≤ 1 / 2)
    (hcache : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    (hκ : retainedOperatorConstant N h * h * L ≤ 1 / 2) (k : ℕ)
    (i : Fin M) {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    ∃ d' d : E,
      HasDerivWithinAt (retainedPicard hN s x z m' F' (k + 1)) d' (Icc (x i.castSucc) (x i.succ)) u ∧
      HasDerivWithinAt (retainedPicard hN s x z m F (k + 1)) d (Icc (x i.castSucc) (x i.succ)) u ∧
      ‖d' - d‖ ≤ (Real.exp h + 7 * retainedDerivConstant N h) * ε := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hh := retainedMesh_h_pos hm
  have hdata := retainedPicard_nodalData_sub_le hN hm z m m' F F' hL hh2 hcache hest hLip hκ k
  have hB0 : 0 ≤ 7 * ε := by positivity
  have hder := norm_retainedPieceDeriv_le hN hm
    (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k) -
      retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i (B := 7 * ε)
    (fun k' _ => (pi_norm_le_iff_of_nonneg hB0).mpr (fun j => hdata k' j)) hu
  refine ⟨_, _, hasDerivWithinAt_retainedPicard_succ hN hm z m' F' k i hu,
    hasDerivWithinAt_retainedPicard_succ hN hm z m F k i hu, ?_⟩
  rw [retainedPieceDeriv_sub] at hder
  have heq : (Real.exp (u - s) • m' + retainedPieceDeriv hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k)) i u) -
      (Real.exp (u - s) • m + retainedPieceDeriv hN s x
        (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i u) =
      Real.exp (u - s) • (m' - m) + (retainedPieceDeriv hN s x
        (retainedNodalData hN s x m' F' (retainedPicard hN s x z m' F' k)) i u -
        retainedPieceDeriv hN s x
          (retainedNodalData hN s x m F (retainedPicard hN s x z m F k)) i u) := by
    rw [smul_sub]; abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖Real.exp (u - s) • (m' - m)‖ ≤ Real.exp h * ε := by
    refine (norm_exp_smul_sub_le s u m m' hcache).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (retainedMesh_sub_le hm hu)) hε0
  nlinarith

/-- **Stability of the mean along the candidate, simple form**: under `h ≤ 1/2`,
`Λ_op h L ≤ 1/2`: `‖m_u(Ẑ^{[k]}_u) - m_u(Z^{[k]}_u)‖ ≤ L Δ_k ≤ 4 ε` on `[s, s+h]`
(`‖m(ZP) - m(ZPs)‖ ≲ ε` of `eq:picard-error-stability`). -/
theorem retainedPicard_mean_stability_simple (hL : 0 ≤ L) (hh2 : h ≤ 1 / 2)
    (hcache : ‖m' - m‖ ≤ ε)
    (hest : ∀ k (i : Fin M) (j : Fin (N + 1)),
      ‖F' (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j)) -
        F (retainedNode hN x i j) (retainedPicard hN s x z m' F' k (retainedNode hN x i j))‖ ≤ ε)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤
        L * ‖retainedPicard hN s x z m' F' k u - retainedPicard hN s x z m F k u‖)
    (hκ : retainedOperatorConstant N h * h * L ≤ 1 / 2) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖F u (retainedPicard hN s x z m' F' k u) - F u (retainedPicard hN s x z m F k u)‖ ≤ 4 * ε := by
  intro u hu
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hcache
  have hh := retainedMesh_h_pos hm
  have hD := retainedPicard_stability_simple hN hm z m m' F F' hL hh2 hcache hest hLip hκ k
  exact (retainedPicard_mean_stability hN z m m' F F' k (hLip k) hL hD u hu).trans
    (retained_mul_stability_le hL hε0 hh hκ)

end Derivative

end SqrtDiffusion.Predictor
