import SqrtDiffusion.Predictor.NodalErrorStability
import SqrtDiffusion.Predictor.PartialIntegrationDirect
import SqrtDiffusion.Predictor.PicardContractionLog

/-!
# Direct Picard recursions with per-round estimate fields: definitions and iterate stability

`lem:picard-error-stability` of the manuscript (`predictor_approximate_scores.tex`, commit `4d72817`)
compares the computed iterates `Z^{[k]}` of `eq:approximate-picard-update` with the exact-score
iterates `Z^{[k],⋆}`.  In the computed construction every Picard round `k` evaluates the nodal
estimates `m̂^est(Z^{[k]}_{u_j})` with fresh estimate noise, so the nodal datum of round `k` is
`f_k(u_j) = F'_k(u_j, Ẑ^{[k]}(u_j)) - e^{u_j - s} m̂` for a *round-indexed* family of fields
`F'_k : ℝ → E → E`.  A single field `F'` for all rounds (`NodalErrorStability`) cannot realize this.

* `dirApproxCoarsePicard hJ s h z m F' k`: the `k`-th computed coarse iterate.  Round `k + 1` is the
  stored update `directCoarseUpdate hJ s h z m (F' k) (round k)`; no new update object is introduced.
* `dirApproxFinePicard`: the single-panel fine analog (`directFineUpdate`).
* `dirApproxCoarsePicard_const`, `dirApproxFinePicard_const`: for the constant family `fun _ => F`
  the recursion is exactly `directCoarsePicard`, `directFinePicard` (unconditional).
* `DirApproxNodalScheme`: the generic nodal scheme (nodes in `[s,s+h]`, additive operator, and the
  real operator bound `‖op v u‖ ≤ Λ B h` for data bounded by `B`, the form of the log-free
  partial-integration estimate `‖𝒰f‖_{[s,s+h]} ≤ C h ‖f‖_nodes`).  The `h`-form is what the
  single-panel fine step supports log-free (`norm_integratedLobatto_le_two_mul`:
  `2 (b - a) ‖v‖`, not `2 (u - s) ‖v‖`); for the coarse step the stronger `4 B (u - s)` bound implies it.
* Generic stability (`DirApproxNodalScheme.rounds_*`) and its instances for the coarse and fine steps
  with the explicit log-free constants `Λ = 4` (coarse, `norm_directCoarseNodalIntegral_le_four_mul`)
  and `Λ = 2` (fine, `norm_integratedLobatto_le_two_mul`).

The `UpTo n` variants require the estimate-error and Lipschitz hypotheses only for the rounds
`k < n` and conclude for the iterates `k ≤ n`, which is what the ordered induction over a
local step can provide (the estimates of later rounds are not yet computed).
-/

noncomputable section
open Set

namespace SqrtDiffusion.Algorithm.DirectApprox

open SqrtDiffusion.Predictor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The per-round recursions -/

section Defs

variable {J : ℕ}

/-- The computed coarse Picard iterates with a round-indexed family `F' k` of nodal estimate fields:
round `0` is the Euler curve `z + (e^{u-s} - 1) m` for the (computed) cache `m`, and round `k + 1` is
the stored coarse update whose nodal data are `F' k (u_j, Ẑ^{[k]}(u_j)) - e^{u_j - s} m`. -/
def dirApproxCoarsePicard (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E) :
    ℕ → ℝ → E
  | 0 => directEulerCurve s z m
  | k + 1 => directCoarseUpdate hJ s h z m (F' k) (dirApproxCoarsePicard hJ s h z m F' k)

/-- The computed fine Picard iterates (a single panel, no startup) with per-round fields. -/
def dirApproxFinePicard (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E) :
    ℕ → ℝ → E
  | 0 => directEulerCurve s z m
  | k + 1 => directFineUpdate hJ s h z m (F' k) (dirApproxFinePicard hJ s h z m F' k)

theorem dirApproxCoarsePicard_zero (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E) :
    dirApproxCoarsePicard hJ s h z m F' 0 = directEulerCurve s z m := rfl

theorem dirApproxCoarsePicard_succ (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E)
    (k : ℕ) :
    dirApproxCoarsePicard hJ s h z m F' (k + 1) =
      directCoarseUpdate hJ s h z m (F' k) (dirApproxCoarsePicard hJ s h z m F' k) := rfl

theorem dirApproxFinePicard_zero (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E) :
    dirApproxFinePicard hJ s h z m F' 0 = directEulerCurve s z m := rfl

theorem dirApproxFinePicard_succ (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E)
    (k : ℕ) :
    dirApproxFinePicard hJ s h z m F' (k + 1) =
      directFineUpdate hJ s h z m (F' k) (dirApproxFinePicard hJ s h z m F' k) := rfl

/-- The constant family `F' k = F` recovers the stored coarse recursion `directCoarsePicard`. -/
theorem dirApproxCoarsePicard_const (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F : ℝ → E → E)
    (k : ℕ) :
    dirApproxCoarsePicard hJ s h z m (fun _ => F) k = directCoarsePicard hJ s h z m F k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dirApproxCoarsePicard, directCoarsePicard, ih]

/-- The constant family `F' k = F` recovers the stored fine recursion `directFinePicard`. -/
theorem dirApproxFinePicard_const (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F : ℝ → E → E)
    (k : ℕ) :
    dirApproxFinePicard hJ s h z m (fun _ => F) k = directFinePicard hJ s h z m F k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dirApproxFinePicard, directFinePicard, ih]

/-- Two field families that agree in the rounds `k < n` give the same iterates `k ≤ n`. -/
theorem dirApproxCoarsePicard_congr_upTo (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F' F'' : ℕ → ℝ → E → E) (n : ℕ) (h' : ∀ k < n, F' k = F'' k) :
    ∀ k ≤ n, dirApproxCoarsePicard hJ s h z m F' k = dirApproxCoarsePicard hJ s h z m F'' k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [dirApproxCoarsePicard, ih (by omega), h' k (by omega)]

/-- Two field families that agree in the rounds `k < n` give the same fine iterates `k ≤ n`. -/
theorem dirApproxFinePicard_congr_upTo (hJ : 2 ≤ J) (s h : ℝ) (z m : E)
    (F' F'' : ℕ → ℝ → E → E) (n : ℕ) (h' : ∀ k < n, F' k = F'' k) :
    ∀ k ≤ n, dirApproxFinePicard hJ s h z m F' k = dirApproxFinePicard hJ s h z m F'' k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [dirApproxFinePicard, ih (by omega), h' k (by omega)]

/-- The nodal datum of round `k` at the node `(i, j)`: `F'_k(u, Ẑ^{[k]}(u)) - e^{u-s} m̂` at the
Lobatto node `u` of panel `i` (definitional unfolding of the stored samples). -/
theorem dirApproxCoarseSamples_apply (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E)
    (k : ℕ) (i j : Fin J) :
    directCoarseSamples hJ s h m (F' k) (dirApproxCoarsePicard hJ s h z m F' k) i j =
      F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m F' k (directCoarseNode hJ s h (i, j))) -
        Real.exp (directCoarseNode hJ s h (i, j) - s) • m := rfl

/-- The nodal datum of round `k` of the fine step at the node `j`. -/
theorem dirApproxFineSamples_apply (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E)
    (k : ℕ) (j : Fin J) :
    directFineSamples hJ s h m (F' k) (dirApproxFinePicard hJ s h z m F' k) j =
      F' k (directFineNode hJ s h j)
          (dirApproxFinePicard hJ s h z m F' k (directFineNode hJ s h j)) -
        Real.exp (directFineNode hJ s h j - s) • m := rfl

/-- Every computed coarse iterate starts at `z`. -/
theorem dirApproxCoarsePicard_self (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (z m : E)
    (F' : ℕ → ℝ → E → E) (k : ℕ) : dirApproxCoarsePicard hJ s h z m F' k s = z := by
  cases k with
  | zero => exact directEulerCurve_self s z m
  | succ k =>
    show directCoarseUpdate hJ s h z m (F' k) _ s = z
    rw [directCoarseUpdate_on_startup hJ s hh z m (F' k) _
      ⟨le_rfl, le_add_of_nonneg_right (directCoarseStartup_pos J hh).le⟩,
      directEulerCurve_self]

/-- Every computed fine iterate starts at `z`. -/
theorem dirApproxFinePicard_self (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E)
    (k : ℕ) : dirApproxFinePicard hJ s h z m F' k s = z := by
  cases k with
  | zero => exact directEulerCurve_self s z m
  | succ k => exact directFineUpdate_self hJ s h z m (F' k) _

/-- **Cache reuse on fine intervals, per round.** If the round-`k` field returns the cache at the
starting node, `F'_k(s, z) = m̂`, then the centered nodal datum at the first node is zero (the
manuscript's `f^{[k]}(s) = 0`, no new score evaluation at the starting node). -/
theorem dirApproxFineSamples_first (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F' : ℕ → ℝ → E → E)
    (k : ℕ) (hk : F' k s z = m) :
    directFineSamples hJ s h m (F' k) (dirApproxFinePicard hJ s h z m F' k) ⟨0, by omega⟩ = 0 := by
  subst hk
  exact directFineSamples_first hJ s h z (F' k) _ (dirApproxFinePicard_self hJ s h z _ F' k)

end Defs

/-! ### The generic nodal scheme with per-round fields -/

/-- A generic nodal scheme on `[s, s+h]` for the stability argument: nodes in the step, an additive
operator, and the real nodal operator bound `‖op v u‖ ≤ Λ B h` for data bounded by `B`. -/
structure DirApproxNodalScheme (ι : Type*) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s h Λ : ℝ) where
  node : ι → ℝ
  op : (ι → E) → ℝ → E
  node_mem : ∀ p, node p ∈ Icc s (s + h)
  op_sub : ∀ v w u, op (v - w) u = op v u - op w u
  lam_nonneg : 0 ≤ Λ
  op_bound : ∀ (v : ι → E) (B : ℝ), 0 ≤ B → (∀ p, ‖v p‖ ≤ B) → ∀ u ∈ Icc s (s + h),
    ‖op v u‖ ≤ Λ * B * h

/-- The per-round Picard recursion of a generic nodal scheme: round `k + 1` is the stored update
`nodalUpdate` with the field `F' k`. -/
def dirApproxNodalPicard {ι : Type*} (node : ι → ℝ) (op : (ι → E) → ℝ → E) (s : ℝ) (z m : E)
    (F' : ℕ → ℝ → E → E) : ℕ → ℝ → E
  | 0 => directEulerCurve s z m
  | k + 1 => nodalUpdate node op s z m (F' k) (dirApproxNodalPicard node op s z m F' k)

section Generic

variable {ι : Type*} {s h Λ : ℝ} (N : DirApproxNodalScheme ι E s h Λ)

namespace DirApproxNodalScheme

/-- **One step `k → k + 1`, with the hypotheses of round `k` only**: the estimate error at the nodes of
round `k`, the Lipschitz bound of `F` between the round-`k` iterates, and a bound `D` for their
difference give `Δ_{k+1} ≤ (e^h - 1) ε + Λ h (1+e^h) ε + Λ h L D`. -/
theorem rounds_step_at (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ}
    (hL : 0 ≤ L) (hm : ‖m' - m‖ ≤ ε) (k : ℕ)
    (hest : ∀ p, ‖F' k (N.node p) (dirApproxNodalPicard N.node N.op s z m' F' k (N.node p)) -
      F (N.node p) (dirApproxNodalPicard N.node N.op s z m' F' k (N.node p))‖ ≤ ε)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxNodalPicard N.node N.op s z m' F' k u) -
        F u (nodalPicard N.node N.op s z m F k u)‖ ≤
        L * ‖dirApproxNodalPicard N.node N.op s z m' F' k u - nodalPicard N.node N.op s z m F k u‖)
    {D : ℝ}
    (hD : ∀ u ∈ Icc s (s + h),
      ‖dirApproxNodalPicard N.node N.op s z m' F' k u - nodalPicard N.node N.op s z m F k u‖ ≤ D) :
    ∀ u ∈ Icc s (s + h),
      ‖dirApproxNodalPicard N.node N.op s z m' F' (k + 1) u -
          nodalPicard N.node N.op s z m F (k + 1) u‖ ≤
        ((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) + Λ * h * L * D := by
  intro u hu
  have hh : 0 ≤ h := by linarith [hu.1, hu.2]
  have hε : 0 ≤ ε := (norm_nonneg _).trans hm
  have hexp : 0 < Real.exp h := Real.exp_pos h
  have hexp1 : 0 ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, by linarith⟩)
  have hdiff : dirApproxNodalPicard N.node N.op s z m' F' (k + 1) u -
      nodalPicard N.node N.op s z m F (k + 1) u =
      (directEulerCurve s z m' u - directEulerCurve s z m u) +
      N.op (fun p => directCenteredField (F' k) s m' (dirApproxNodalPicard N.node N.op s z m' F' k)
          (N.node p) -
        directCenteredField F s m (nodalPicard N.node N.op s z m F k) (N.node p)) u := by
    have h' : N.op (fun p => directCenteredField (F' k) s m'
          (dirApproxNodalPicard N.node N.op s z m' F' k) (N.node p) -
        directCenteredField F s m (nodalPicard N.node N.op s z m F k) (N.node p)) u =
        N.op (fun p => directCenteredField (F' k) s m'
          (dirApproxNodalPicard N.node N.op s z m' F' k) (N.node p)) u -
        N.op (fun p => directCenteredField F s m (nodalPicard N.node N.op s z m F k) (N.node p)) u :=
      N.op_sub _ _ u
    rw [h']
    show (directEulerCurve s z m' u + N.op (fun p => directCenteredField (F' k) s m'
          (dirApproxNodalPicard N.node N.op s z m' F' k) (N.node p)) u) -
        (directEulerCurve s z m u + N.op (fun p => directCenteredField F s m
          (nodalPicard N.node N.op s z m F k) (N.node p)) u) = _
    abel
  rw [hdiff]
  have hnodeB : ∀ p, ‖directCenteredField (F' k) s m'
        (dirApproxNodalPicard N.node N.op s z m' F' k) (N.node p) -
      directCenteredField F s m (nodalPicard N.node N.op s z m F k) (N.node p)‖ ≤
      (1 + Real.exp h) * ε + L * D := by
    intro p
    have hp := N.node_mem p
    refine (norm_directCenteredField_sub_le s m m' F (F' k) _ _ hp.1 hm (hest p)
      (hLip _ hp) hL (hD _ hp)).trans ?_
    have : Real.exp (N.node p - s) ≤ Real.exp h := Real.exp_le_exp.mpr (by linarith [hp.2])
    have : (1 + Real.exp (N.node p - s)) * ε ≤ (1 + Real.exp h) * ε := by gcongr
    linarith
  have hB0 : 0 ≤ (1 + Real.exp h) * ε + L * D := by positivity
  have hop := N.op_bound _ _ hB0 hnodeB u hu
  have hE := norm_directEulerCurve_sub_le s z m m' hu.1
  have hE' : ‖directEulerCurve s z m' u - directEulerCurve s z m u‖ ≤ (Real.exp h - 1) * ε := by
    refine hE.trans ?_
    have h1 : Real.exp (u - s) - 1 ≤ Real.exp h - 1 := by
      have := Real.exp_le_exp.mpr (show u - s ≤ h by linarith [hu.2])
      linarith
    exact mul_le_mul h1 hm (norm_nonneg _) hexp1
  refine (norm_add_le _ _).trans ((add_le_add hE' hop).trans (le_of_eq ?_))
  ring

/-- **Stability under nodal errors with per-round estimate fields, `UpTo n`**
(`eq:picard-error-recurrence`).  If the cache error is at most `ε`, the estimates of the rounds `k < n`
are within `ε` of `F` at every node of the computed iterate, `F` is `L`-Lipschitz between the
corresponding iterates of the rounds `k < n`, and `κ = Λ h L < 1`, then every iterate `k ≤ n` satisfies
`‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ ((e^h - 1) ε + Λ h (1 + e^h) ε) / (1 - Λ h L)`. -/
theorem rounds_stability_upTo (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hh : 0 ≤ h) (hm : ‖m' - m‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ p,
      ‖F' k (N.node p) (dirApproxNodalPicard N.node N.op s z m' F' k (N.node p)) -
        F (N.node p) (dirApproxNodalPicard N.node N.op s z m' F' k (N.node p))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxNodalPicard N.node N.op s z m' F' k u) -
        F u (nodalPicard N.node N.op s z m F k u)‖ ≤
        L * ‖dirApproxNodalPicard N.node N.op s z m' F' k u - nodalPicard N.node N.op s z m F k u‖)
    (hκ : Λ * h * L < 1) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxNodalPicard N.node N.op s z m' F' k u - nodalPicard N.node N.op s z m F k u‖ ≤
        ((Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε) / (1 - Λ * h * L) := by
  have hΛ := N.lam_nonneg
  set κ := Λ * h * L with hκdef
  set c := (Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε with hc
  have hκ0 : 0 ≤ κ := mul_nonneg (mul_nonneg hΛ hh) hL
  have hpos : 0 < 1 - κ := by linarith
  have hexp1 : 0 ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
  have hc0 : 0 ≤ c := by
    have := Real.exp_pos h
    have : 0 ≤ Λ * h * (1 + Real.exp h) * ε := by positivity
    have : 0 ≤ (Real.exp h - 1) * ε := mul_nonneg hexp1 hε
    linarith
  set D := c / (1 - κ) with hD
  have hcD : c ≤ D := by
    rw [hD, le_div_iff₀ hpos]; nlinarith [mul_nonneg hc0 hκ0]
  intro k
  induction k with
  | zero =>
    intro _ u hu
    refine (norm_directEulerCurve_sub_le s z m m' hu.1).trans ?_
    have h1 : Real.exp (u - s) - 1 ≤ Real.exp h - 1 := by
      have := Real.exp_le_exp.mpr (show u - s ≤ h by linarith [hu.2])
      linarith
    calc (Real.exp (u - s) - 1) * ‖m' - m‖ ≤ (Real.exp h - 1) * ε :=
          mul_le_mul h1 hm (norm_nonneg _) hexp1
      _ ≤ c := by
          have : 0 ≤ Λ * h * (1 + Real.exp h) * ε := by
            have := Real.exp_pos h
            positivity
          linarith
      _ ≤ D := hcD
  | succ k ih =>
    intro hk u hu
    have hstep := N.rounds_step_at z m m' F F' hL hm k (hest k (by omega))
      (hLip k (by omega)) (D := D) (ih (by omega)) u hu
    refine hstep.trans (le_of_eq ?_)
    rw [hD]
    field_simp
    ring

/-- The simplified `≲ h ε` form, `UpTo n`: for `h ≤ 1/2` and `κ = Λ h L ≤ 1/4`,
`‖Ẑ^{[k]} - Z^{[k]}‖_{[s,s+h]} ≤ (4/3)(2 + 3Λ) h ε` for every `k ≤ n`. -/
theorem rounds_stability_simple_upTo (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hh : 0 ≤ h) (hh2 : h ≤ 1 / 2) (hm : ‖m' - m‖ ≤ ε)
    (n : ℕ)
    (hest : ∀ k < n, ∀ p,
      ‖F' k (N.node p) (dirApproxNodalPicard N.node N.op s z m' F' k (N.node p)) -
        F (N.node p) (dirApproxNodalPicard N.node N.op s z m' F' k (N.node p))‖ ≤ ε)
    (hLip : ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxNodalPicard N.node N.op s z m' F' k u) -
        F u (nodalPicard N.node N.op s z m F k u)‖ ≤
        L * ‖dirApproxNodalPicard N.node N.op s z m' F' k u - nodalPicard N.node N.op s z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) :
    ∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxNodalPicard N.node N.op s z m' F' k u - nodalPicard N.node N.op s z m F k u‖ ≤
        4 / 3 * (2 + 3 * Λ) * h * ε := by
  intro k hk u hu
  have h1 := N.rounds_stability_upTo z m m' F F' hL hε hh hm n hest hLip (by linarith) k hk u hu
  refine h1.trans ?_
  have hκ0 : 0 ≤ Λ * h * L := mul_nonneg (mul_nonneg N.lam_nonneg hh) hL
  have hpos : 0 < 1 - Λ * h * L := by linarith
  rw [div_le_iff₀ hpos]
  have he := exp_le_one_add_two_mul hh hh2
  have hΛ := N.lam_nonneg
  have hc : (Real.exp h - 1) * ε + Λ * h * (1 + Real.exp h) * ε ≤ (2 + 3 * Λ) * h * ε := by
    have : (Real.exp h - 1) * ε ≤ 2 * h * ε := by gcongr; linarith
    have : Λ * h * (1 + Real.exp h) * ε ≤ Λ * h * 3 * ε := by gcongr; linarith
    nlinarith
  have hA : 0 ≤ (2 + 3 * Λ) * h * ε := by positivity
  nlinarith

/-- **Nodal data difference at round `k`**: with a bound `D` for the round-`k` iterate difference,
`‖f̂_k(u_p) - f_k^⋆(u_p)‖ ≤ (1 + e^h) ε + L D` at every node. -/
theorem rounds_nodal_sub_le_at (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε : ℝ}
    (hL : 0 ≤ L) (hm : ‖m' - m‖ ≤ ε) (k : ℕ) (p : ι)
    (hest : ‖F' k (N.node p) (dirApproxNodalPicard N.node N.op s z m' F' k (N.node p)) -
        F (N.node p) (dirApproxNodalPicard N.node N.op s z m' F' k (N.node p))‖ ≤ ε)
    (hLip : ‖F (N.node p) (dirApproxNodalPicard N.node N.op s z m' F' k (N.node p)) -
        F (N.node p) (nodalPicard N.node N.op s z m F k (N.node p))‖ ≤
        L * ‖dirApproxNodalPicard N.node N.op s z m' F' k (N.node p) -
          nodalPicard N.node N.op s z m F k (N.node p)‖)
    {D : ℝ}
    (hD : ‖dirApproxNodalPicard N.node N.op s z m' F' k (N.node p) -
        nodalPicard N.node N.op s z m F k (N.node p)‖ ≤ D) :
    ‖directCenteredField (F' k) s m' (dirApproxNodalPicard N.node N.op s z m' F' k) (N.node p) -
        directCenteredField F s m (nodalPicard N.node N.op s z m F k) (N.node p)‖ ≤
      (1 + Real.exp h) * ε + L * D := by
  have hp := N.node_mem p
  have hε : 0 ≤ ε := (norm_nonneg _).trans hm
  refine (norm_directCenteredField_sub_le s m m' F (F' k) _ _ hp.1 hm hest hLip hL hD).trans ?_
  have : Real.exp (N.node p - s) ≤ Real.exp h := Real.exp_le_exp.mpr (by linarith [hp.2])
  have : (1 + Real.exp (N.node p - s)) * ε ≤ (1 + Real.exp h) * ε := by gcongr
  linarith

end DirApproxNodalScheme

end Generic

end SqrtDiffusion.Algorithm.DirectApprox
