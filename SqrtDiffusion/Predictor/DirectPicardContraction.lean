import SqrtDiffusion.Predictor.PicardContractionAbstract
import SqrtDiffusion.Predictor.DirectUpdate
import SqrtDiffusion.Predictor.InterpolationError

/-!
# Contraction of the stored direct Picard iterates

The deterministic (posterior-free) contraction for the actual stored recursions
`directCoarsePicard` and `directFinePicard` of `DirectUpdate.lean`, in the real variable.
Both are instances of one generic *nodal Picard scheme*: an Euler curve plus an additive nodal
operator applied to the centered field sampled at finitely many nodes of `[s, s + h]`.

Hypotheses (and nothing else):

* the real nodal operator bound `‖𝒰 v (u)‖ ≤ Λ B (u - s)` for nodal data bounded by `B`
  (`NodalOperator.op_bound`; `Λ = 6 + 2 log N` is proved in `DirectOperatorBounds` and
  `PicardContractionLog`);
* a Lipschitz bound `L` of the exact field along consecutive iterates, i.e. the consequence of the
  covariance bound `|C_u| ≤ L` on the connecting segments (see
  `norm_sub_le_of_hasFDerivAt_segment`).

The contraction factor is `κ = Λ h L`, the manuscript's `κ_Pic` with explicit constants.
-/

noncomputable section
open Set

namespace SqrtDiffusion.Predictor

/-! ### Supremum norm on `[s, s + h]` -/

section SegSup

variable {E : Type*} [NormedAddCommGroup E]

/-- Supremum of `‖f‖` on `[s, s + h]` (the manuscript's `‖f‖_{[s,s+h]}`), meaningful for
continuous `f`. -/
def segSup (s h : ℝ) (f : ℝ → E) : ℝ := sSup ((fun u => ‖f u‖) '' Icc s (s + h))

theorem norm_le_segSup {s h : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc s (s + h))) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) : ‖f u‖ ≤ segSup s h f :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove ⟨u, hu, rfl⟩

theorem segSup_le {s h : ℝ} (hh : 0 ≤ h) {f : ℝ → E} {C : ℝ}
    (hC : ∀ u ∈ Icc s (s + h), ‖f u‖ ≤ C) : segSup s h f ≤ C := by
  refine csSup_le ⟨_, s, ⟨le_rfl, by linarith⟩, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hC u hu

theorem segSup_nonneg {s h : ℝ} (hh : 0 ≤ h) {f : ℝ → E} (hf : ContinuousOn f (Icc s (s + h))) :
    0 ≤ segSup s h f :=
  (norm_nonneg _).trans (norm_le_segSup hf ⟨le_rfl, by linarith⟩)

end SegSup

/-! ### The generic nodal Picard scheme -/

section General

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One stored Picard update: Euler curve plus the nodal operator applied to the centered field of
the previous curve at the nodes. -/
def nodalUpdate (node : ι → ℝ) (op : (ι → E) → ℝ → E) (s : ℝ) (z m : E) (F : ℝ → E → E)
    (previous : ℝ → E) (u : ℝ) : E :=
  directEulerCurve s z m u + op (fun p => directCenteredField F s m previous (node p)) u

/-- The Picard recursion started from the Euler curve. -/
def nodalPicard (node : ι → ℝ) (op : (ι → E) → ℝ → E) (s : ℝ) (z m : E) (F : ℝ → E → E) :
    ℕ → ℝ → E
  | 0 => directEulerCurve s z m
  | k + 1 => nodalUpdate node op s z m F (nodalPicard node op s z m F k)

variable (ι E) in
/-- The real analytic-operator hypotheses of a nodal scheme on `[s, s + h]`: nodes in the step,
an additive operator, continuity of its output, and the real nodal bound
`‖op v u‖ ≤ Λ B (u - s)` for data bounded by `B` (`eq:picard-real-operator`,
`eq:integrated-picard-nodal-bounds`). -/
structure NodalOperator (s h Λ : ℝ) where
  node : ι → ℝ
  op : (ι → E) → ℝ → E
  node_mem : ∀ p, node p ∈ Icc s (s + h)
  op_sub : ∀ v w u, op (v - w) u = op v u - op w u
  op_continuous : ∀ v, Continuous (op v)
  lam_nonneg : 0 ≤ Λ
  op_bound : ∀ (v : ι → E) (B : ℝ), 0 ≤ B → (∀ p, ‖v p‖ ≤ B) → ∀ u ∈ Icc s (s + h),
    ‖op v u‖ ≤ Λ * B * (u - s)

namespace NodalOperator

variable {s h Λ : ℝ} (N : NodalOperator ι E s h Λ)

/-- The Picard iterates of the scheme. -/
def picard (z m : E) (F : ℝ → E → E) (k : ℕ) : ℝ → E :=
  nodalPicard N.node N.op s z m F k

theorem picard_zero (z m : E) (F : ℝ → E → E) : N.picard z m F 0 = directEulerCurve s z m := rfl

theorem picard_succ (z m : E) (F : ℝ → E → E) (k : ℕ) (u : ℝ) :
    N.picard z m F (k + 1) u = directEulerCurve s z m u +
      N.op (fun p => directCenteredField F s m (N.picard z m F k) (N.node p)) u := rfl

theorem continuous_picard (z m : E) (F : ℝ → E → E) (k : ℕ) : Continuous (N.picard z m F k) := by
  induction k with
  | zero => exact continuous_directEulerCurve s z m
  | succ k _ =>
    exact (continuous_directEulerCurve s z m).add (N.op_continuous _)

/-- Consecutive differences: the Euler term and the cache cancel. -/
theorem picard_succ_succ_sub (z m : E) (F : ℝ → E → E) (k : ℕ) (u : ℝ) :
    N.picard z m F (k + 2) u - N.picard z m F (k + 1) u =
      N.op (fun p => F (N.node p) (N.picard z m F (k + 1) (N.node p)) -
        F (N.node p) (N.picard z m F k (N.node p))) u := by
  rw [picard_succ, picard_succ N z m F k u, add_sub_add_left_eq_sub, ← N.op_sub]
  congr 1
  funext p
  simp only [directCenteredField, Pi.sub_apply]
  abel

/-- The first difference is the operator applied to the centered field of the Euler curve. -/
theorem picard_one_sub_zero (z m : E) (F : ℝ → E → E) (u : ℝ) :
    N.picard z m F 1 u - N.picard z m F 0 u =
      N.op (fun p => directCenteredField F s m (directEulerCurve s z m) (N.node p)) u := by
  rw [picard_succ, picard_zero]; abel

/-- Real-variable one-step bound: if the consecutive iterates differ by at most `D` on `[s,s+h]` and
`F` is `L`-Lipschitz along them, the next difference is at most `Λ L D (u - s) ≤ (Λ h L) D`. -/
theorem picard_diff_step (z m : E) (F : ℝ → E → E) {L D : ℝ} (hL : 0 ≤ L) (k : ℕ)
    (hLip : ∀ u ∈ Icc s (s + h), ‖F u (N.picard z m F (k + 1) u) - F u (N.picard z m F k u)‖ ≤
      L * ‖N.picard z m F (k + 1) u - N.picard z m F k u‖)
    (hD : ∀ u ∈ Icc s (s + h), ‖N.picard z m F (k + 1) u - N.picard z m F k u‖ ≤ D) :
    ∀ u ∈ Icc s (s + h), ‖N.picard z m F (k + 2) u - N.picard z m F (k + 1) u‖ ≤
      Λ * h * L * D := by
  intro u hu
  rw [picard_succ_succ_sub]
  have hnode : ∀ p, ‖F (N.node p) (N.picard z m F (k + 1) (N.node p)) -
      F (N.node p) (N.picard z m F k (N.node p))‖ ≤ L * D := fun p =>
    (hLip _ (N.node_mem p)).trans (mul_le_mul_of_nonneg_left (hD _ (N.node_mem p)) hL)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD s ⟨le_rfl, by linarith [hu.1, hu.2]⟩)
  refine (N.op_bound _ (L * D) (mul_nonneg hL hD0) hnode u hu).trans ?_
  have hus : u - s ≤ h := by linarith [hu.2]
  have h0 : 0 ≤ Λ * (L * D) := mul_nonneg N.lam_nonneg (mul_nonneg hL hD0)
  calc Λ * (L * D) * (u - s) ≤ Λ * (L * D) * h := mul_le_mul_of_nonneg_left hus h0
    _ = Λ * h * L * D := by ring

/-- The first difference is bounded by `Λ B₀ h` when the centered Euler data are bounded by `B₀`. -/
theorem picard_first_diff_le (z m : E) (F : ℝ → E → E) {B₀ : ℝ} (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ p, ‖directCenteredField F s m (directEulerCurve s z m) (N.node p)‖ ≤ B₀) :
    ∀ u ∈ Icc s (s + h), ‖N.picard z m F 1 u - N.picard z m F 0 u‖ ≤ Λ * B₀ * h := by
  intro u hu
  rw [picard_one_sub_zero]
  refine (N.op_bound _ B₀ hB₀0 hB₀ u hu).trans ?_
  have hus : u - s ≤ h := by linarith [hu.2]
  exact mul_le_mul_of_nonneg_left hus (mul_nonneg N.lam_nonneg hB₀0)

/-- **Geometric decay** of the Picard differences with the explicit factor `κ = Λ h L`
(`eq:picard-contraction-factor`): every `k`, every `u ∈ [s, s+h]`. Only the Lipschitz bounds for the
indices `j < k` are used. -/
theorem picard_diff_le (z m : E) (F : ℝ → E → E) {L B₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ p, ‖directCenteredField F s m (directEulerCurve s z m) (N.node p)‖ ≤ B₀)
    (k : ℕ)
    (hLip : ∀ j, j < k → ∀ u ∈ Icc s (s + h),
      ‖F u (N.picard z m F (j + 1) u) - F u (N.picard z m F j u)‖ ≤
        L * ‖N.picard z m F (j + 1) u - N.picard z m F j u‖) :
    ∀ u ∈ Icc s (s + h), ‖N.picard z m F (k + 1) u - N.picard z m F k u‖ ≤
      (Λ * h * L) ^ k * (Λ * B₀ * h) := by
  induction k with
  | zero => simpa using N.picard_first_diff_le z m F hB₀0 hB₀
  | succ k ih =>
    intro u hu
    have := N.picard_diff_step z m F hL k (hLip k (Nat.lt_succ_self k))
      (ih (fun j hj => hLip j (by omega))) u hu
    calc _ ≤ Λ * h * L * ((Λ * h * L) ^ k * (Λ * B₀ * h)) := this
      _ = _ := by ring

/-- Uniform-in-`n` geometric-sum consequence: `‖Z^{[n]} - Z^{[m]}‖ ≤ κ^m (Λ B₀ h)/(1-κ)` for
`m ≤ n`, and `‖Z^{[n]} - Z^{[0]}‖ ≤ (4/3) Λ B₀ h` when `κ ≤ 1/4`. -/
theorem picard_sub_le (z m : E) (F : ℝ → E → E) {L B₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hh : 0 ≤ h)
    (hB₀ : ∀ p, ‖directCenteredField F s m (directEulerCurve s z m) (N.node p)‖ ≤ B₀)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (N.picard z m F (k + 1) u) - F u (N.picard z m F k u)‖ ≤
        L * ‖N.picard z m F (k + 1) u - N.picard z m F k u‖) :
    (∀ u ∈ Icc s (s + h), ∀ n k, k ≤ n → Λ * h * L < 1 →
      ‖N.picard z m F n u - N.picard z m F k u‖ ≤
        (Λ * h * L) ^ k * (Λ * B₀ * h) / (1 - Λ * h * L)) ∧
    (Λ * h * L ≤ 1 / 4 → ∀ u ∈ Icc s (s + h), ∀ n,
      ‖N.picard z m F n u - N.picard z m F 0 u‖ ≤ 4 / 3 * (Λ * B₀ * h)) := by
  have hκ : 0 ≤ Λ * h * L := mul_nonneg (mul_nonneg N.lam_nonneg hh) hL
  have hA : 0 ≤ Λ * B₀ * h := mul_nonneg (mul_nonneg N.lam_nonneg hB₀0) hh
  refine ⟨fun u hu n k hkn hlt => ?_, fun hq u hu n => ?_⟩
  · exact norm_sub_le_of_geometric_differences (z := fun n => N.picard z m F n u) hκ hlt hA
      (fun k => N.picard_diff_le z m F hL hB₀0 hB₀ k (fun j _ => hLip j) u hu) hkn
  · exact norm_sub_le_four_thirds_of_geometric_differences (z := fun n => N.picard z m F n u)
      hκ hq hA (fun k => N.picard_diff_le z m F hL hB₀0 hB₀ k (fun j _ => hLip j) u hu) n

/-- **The manuscript's contraction in the supremum norm on `[s, s+h]`**:
`‖Z^{[k+1]} - Z^{[k]}‖ ≤ κ ‖Z^{[k]} - Z^{[k-1]}‖` with `κ = Λ h L`. -/
theorem picard_contraction_segSup (z m : E) (F : ℝ → E → E) {L : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (k : ℕ)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (N.picard z m F (k + 1) u) - F u (N.picard z m F k u)‖ ≤
        L * ‖N.picard z m F (k + 1) u - N.picard z m F k u‖) :
    segSup s h (fun u => N.picard z m F (k + 2) u - N.picard z m F (k + 1) u) ≤
      Λ * h * L * segSup s h (fun u => N.picard z m F (k + 1) u - N.picard z m F k u) := by
  have hc : ContinuousOn (fun u => N.picard z m F (k + 1) u - N.picard z m F k u)
      (Icc s (s + h)) :=
    ((N.continuous_picard z m F (k + 1)).sub (N.continuous_picard z m F k)).continuousOn
  have := N.picard_diff_step z m F hL k hLip (fun u hu => norm_le_segSup hc hu)
  exact segSup_le hh this

end NodalOperator

end General

/-! ### The direct coarse and fine schemes -/

section Direct

variable {J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integratedLobatto_sub (hJ : 2 ≤ J) (a b : ℝ) (v w : Fin J → E) (u : ℝ) :
    integratedLobatto hJ a b (v - w) u =
      integratedLobatto hJ a b v u - integratedLobatto hJ a b w u := by
  simp [integratedLobatto, smul_sub, Finset.sum_sub_distrib]

theorem directCoarseNodalIntegral_sub (hJ : 2 ≤ J) (s h : ℝ) (v w : Fin J → Fin J → E)
    (u : ℝ) :
    directCoarseNodalIntegral hJ s h (v - w) u =
      directCoarseNodalIntegral hJ s h v u - directCoarseNodalIntegral hJ s h w u := by
  unfold directCoarseNodalIntegral piecewisePrimitive directCoarsePanelPrimitive
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, integratedLobatto_sub]
  abel

theorem directFineNodalIntegral_sub (hJ : 2 ≤ J) (s h : ℝ) (v w : Fin J → E) (u : ℝ) :
    directFineNodalIntegral hJ s h (v - w) u =
      directFineNodalIntegral hJ s h v u - directFineNodalIntegral hJ s h w u :=
  integratedLobatto_sub hJ s (s + h) v w u

/-- The nodes of the coarse scheme: the Lobatto nodes of every dyadic panel. -/
def directCoarseNode (hJ : 2 ≤ J) (s h : ℝ) (p : Fin J × Fin J) : ℝ :=
  lobattoNode J hJ (directCoarseEndpoint J s h p.1.castSucc) (directCoarseEndpoint J s h p.1.succ)
    p.2

/-- The coarse correction as an operator on data indexed by all `J × J` nodes. -/
def directCoarseOp (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J × Fin J → E) (u : ℝ) : E :=
  directCoarseNodalIntegral hJ s h (fun i j => v (i, j)) u

/-- The nodes of the fine scheme. -/
def directFineNode (hJ : 2 ≤ J) (s h : ℝ) (j : Fin J) : ℝ := lobattoNode J hJ s (s + h) j

/-- The fine correction. -/
def directFineOp (hJ : 2 ≤ J) (s h : ℝ) (v : Fin J → E) (u : ℝ) : E :=
  directFineNodalIntegral hJ s h v u

/-- The stored coarse recursion is the generic nodal Picard scheme. -/
theorem directCoarsePicard_eq_nodalPicard (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F : ℝ → E → E)
    (k : ℕ) :
    directCoarsePicard hJ s h z m F k =
      nodalPicard (directCoarseNode hJ s h) (directCoarseOp hJ s h) s z m F k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext u
    rw [directCoarsePicard, ih]
    rfl

/-- The stored fine recursion is the generic nodal Picard scheme. -/
theorem directFinePicard_eq_nodalPicard (hJ : 2 ≤ J) (s h : ℝ) (z m : E) (F : ℝ → E → E)
    (k : ℕ) :
    directFinePicard hJ s h z m F k =
      nodalPicard (directFineNode hJ s h) (directFineOp hJ s h) s z m F k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext u
    rw [directFinePicard, ih]
    rfl

theorem directCoarseNode_mem (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (p : Fin J × Fin J) :
    directCoarseNode hJ s h p ∈ Icc s (s + h) := by
  have hpanel : directCoarseNode hJ s h p ∈ directCoarsePanel J s h p.1 :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s hh p.1)).le p.2
  have hU : directCoarseNode hJ s h p ∈ ⋃ i : Fin J, directCoarsePanel J s h i :=
    mem_iUnion.mpr ⟨p.1, hpanel⟩
  rw [iUnion_directCoarsePanel hJ s hh] at hU
  have := directCoarseStartup_pos J hh
  exact ⟨by linarith [hU.1], hU.2⟩

theorem directFineNode_mem (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (j : Fin J) :
    directFineNode hJ s h j ∈ Icc s (s + h) :=
  lobattoNode_mem hJ s (s + h) (by linarith) j

variable (E) in
/-- The nodal-operator hypotheses of the coarse scheme. The operator bound `hΛ` is exactly the
real nodal bound `eq:integrated-picard-nodal-bounds` for the direct operator (with `Λ = 6 + 2 log N`
proved in `DirectOperatorBounds.norm_directCoarseNodalIntegral_le_log`). -/
def directCoarseNodalOperator (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s)) :
    NodalOperator (Fin J × Fin J) E s h Λ where
  node := directCoarseNode hJ s h
  op := directCoarseOp hJ s h
  node_mem := directCoarseNode_mem hJ s hh
  op_sub := fun _ _ u => directCoarseNodalIntegral_sub hJ s h _ _ u
  op_continuous := fun _ => continuous_directCoarseNodalIntegral hJ s h _
  lam_nonneg := hΛ0
  op_bound := fun _ B hB hv u hu => hΛ _ B hB (fun i j => hv (i, j)) u hu

variable (E) in
/-- The nodal-operator hypotheses of the fine scheme (single panel `[s, s + h]`). -/
def directFineNodalOperator (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s)) :
    NodalOperator (Fin J) E s h Λ where
  node := directFineNode hJ s h
  op := directFineOp hJ s h
  node_mem := directFineNode_mem hJ s hh
  op_sub := fun v w u => directFineNodalIntegral_sub hJ s h v w u
  op_continuous := fun v => continuous_directFineNodalIntegral hJ s h v
  lam_nonneg := hΛ0
  op_bound := fun v B hB hv u hu => hΛ v B hB hv u hu

theorem directCoarseNodalOperator_picard (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m : E) (F : ℝ → E → E) :
    (directCoarseNodalOperator E hJ s hh Λ hΛ0 hΛ).picard z m F = directCoarsePicard hJ s h z m F := by
  funext k
  exact (directCoarsePicard_eq_nodalPicard hJ s h z m F k).symm

theorem directFineNodalOperator_picard (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m : E) (F : ℝ → E → E) :
    (directFineNodalOperator E hJ s hh Λ hΛ0 hΛ).picard z m F = directFinePicard hJ s h z m F := by
  funext k
  exact (directFinePicard_eq_nodalPicard hJ s h z m F k).symm

/-! ### Contraction for `directCoarsePicard` and `directFinePicard` -/

section DirectContraction

/-- **Contraction for the stored coarse recursion** (`lem:picard-contraction`(b), real variable,
direct integration). With the real nodal operator bound `hΛ`, the field `F` being `L`-Lipschitz along
consecutive iterates and the centered Euler samples bounded by `B₀`, the differences decay
geometrically with factor `κ = Λ h L`, for every iteration index and every `u ∈ [s, s+h]`. -/
theorem directCoarsePicard_diff_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m : E) (F : ℝ → E → E) {L B₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ i j, ‖directCoarseSamples hJ s h m F (directEulerCurve s z m) i j‖ ≤ B₀)
    (k : ℕ)
    (hLip : ∀ j, j < k → ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m F (j + 1) u) - F u (directCoarsePicard hJ s h z m F j u)‖ ≤
        L * ‖directCoarsePicard hJ s h z m F (j + 1) u - directCoarsePicard hJ s h z m F j u‖) :
    ∀ u ∈ Icc s (s + h),
      ‖directCoarsePicard hJ s h z m F (k + 1) u - directCoarsePicard hJ s h z m F k u‖ ≤
        (Λ * h * L) ^ k * (Λ * B₀ * h) := by
  have := (directCoarseNodalOperator E hJ s hh Λ hΛ0 hΛ).picard_diff_le z m F hL hB₀0
    (fun p => hB₀ p.1 p.2) k (by simpa only [directCoarseNodalOperator_picard hJ s hh hΛ0 hΛ z m F] using hLip)
  simpa only [directCoarseNodalOperator_picard hJ s hh hΛ0 hΛ] using this

/-- Uniform-in-`n` geometric-sum consequence for the stored coarse recursion: when
`κ = Λ h L ≤ 1/4`, `‖Z^{[n]} - Z^{[0]}‖ ≤ (4/3) Λ B₀ h` on `[s, s+h]` for every `n`. -/
theorem directCoarsePicard_sub_le_four_thirds (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m : E) (F : ℝ → E → E) {L B₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ i j, ‖directCoarseSamples hJ s h m F (directEulerCurve s z m) i j‖ ≤ B₀)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m F (k + 1) u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖directCoarsePicard hJ s h z m F (k + 1) u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) (n : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖directCoarsePicard hJ s h z m F n u - directEulerCurve s z m u‖ ≤ 4 / 3 * (Λ * B₀ * h) := by
  intro u hu
  have := ((directCoarseNodalOperator E hJ s hh Λ hΛ0 hΛ).picard_sub_le z m F hL hB₀0 hh.le
    (fun p => hB₀ p.1 p.2) (by simpa only [directCoarseNodalOperator_picard hJ s hh hΛ0 hΛ z m F] using hLip)).2 hκ
    u hu n
  have e0 : directCoarsePicard hJ s h z m F 0 u = directEulerCurve s z m u := rfl
  rw [← e0]
  simpa only [directCoarseNodalOperator_picard hJ s hh hΛ0 hΛ z m F] using this

/-- **The contraction in the supremum norm** for the stored coarse recursion:
`‖Z^{[k+1]} - Z^{[k]}‖_{[s,s+h]} ≤ κ ‖Z^{[k]} - Z^{[k-1]}‖_{[s,s+h]}` with `κ = Λ h L`. -/
theorem directCoarsePicard_contraction (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → Fin J → E) (B : ℝ), 0 ≤ B → (∀ i j, ‖v i j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directCoarseNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m : E) (F : ℝ → E → E) {L : ℝ} (hL : 0 ≤ L) (k : ℕ)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (directCoarsePicard hJ s h z m F (k + 1) u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖directCoarsePicard hJ s h z m F (k + 1) u - directCoarsePicard hJ s h z m F k u‖) :
    segSup s h (fun u => directCoarsePicard hJ s h z m F (k + 2) u -
        directCoarsePicard hJ s h z m F (k + 1) u) ≤
      Λ * h * L * segSup s h (fun u => directCoarsePicard hJ s h z m F (k + 1) u -
        directCoarsePicard hJ s h z m F k u) := by
  have := (directCoarseNodalOperator E hJ s hh Λ hΛ0 hΛ).picard_contraction_segSup z m F hL hh.le
    k (by simpa only [directCoarseNodalOperator_picard hJ s hh hΛ0 hΛ z m F] using hLip)
  simpa only [directCoarseNodalOperator_picard hJ s hh hΛ0 hΛ] using this

/-- Geometric decay for the stored fine recursion (a single panel, no startup). -/
theorem directFinePicard_diff_le (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m : E) (F : ℝ → E → E) {L B₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ j, ‖directFineSamples hJ s h m F (directEulerCurve s z m) j‖ ≤ B₀)
    (k : ℕ)
    (hLip : ∀ j, j < k → ∀ u ∈ Icc s (s + h),
      ‖F u (directFinePicard hJ s h z m F (j + 1) u) - F u (directFinePicard hJ s h z m F j u)‖ ≤
        L * ‖directFinePicard hJ s h z m F (j + 1) u - directFinePicard hJ s h z m F j u‖) :
    ∀ u ∈ Icc s (s + h),
      ‖directFinePicard hJ s h z m F (k + 1) u - directFinePicard hJ s h z m F k u‖ ≤
        (Λ * h * L) ^ k * (Λ * B₀ * h) := by
  have := (directFineNodalOperator E hJ s hh Λ hΛ0 hΛ).picard_diff_le z m F hL hB₀0
    hB₀ k (by simpa only [directFineNodalOperator_picard hJ s hh hΛ0 hΛ z m F] using hLip)
  simpa only [directFineNodalOperator_picard hJ s hh hΛ0 hΛ] using this

/-- Uniform geometric-sum bound for the stored fine recursion when `κ ≤ 1/4`. -/
theorem directFinePicard_sub_le_four_thirds (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m : E) (F : ℝ → E → E) {L B₀ : ℝ} (hL : 0 ≤ L) (hB₀0 : 0 ≤ B₀)
    (hB₀ : ∀ j, ‖directFineSamples hJ s h m F (directEulerCurve s z m) j‖ ≤ B₀)
    (hLip : ∀ k, ∀ u ∈ Icc s (s + h),
      ‖F u (directFinePicard hJ s h z m F (k + 1) u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖directFinePicard hJ s h z m F (k + 1) u - directFinePicard hJ s h z m F k u‖)
    (hκ : Λ * h * L ≤ 1 / 4) (n : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖directFinePicard hJ s h z m F n u - directEulerCurve s z m u‖ ≤ 4 / 3 * (Λ * B₀ * h) := by
  intro u hu
  have := ((directFineNodalOperator E hJ s hh Λ hΛ0 hΛ).picard_sub_le z m F hL hB₀0 hh.le
    hB₀ (by simpa only [directFineNodalOperator_picard hJ s hh hΛ0 hΛ] using hLip)).2 hκ u hu n
  have e0 : directFinePicard hJ s h z m F 0 u = directEulerCurve s z m u := rfl
  rw [← e0]
  simpa only [directFineNodalOperator_picard hJ s hh hΛ0 hΛ z m F] using this

/-- The contraction in the supremum norm for the stored fine recursion. -/
theorem directFinePicard_contraction (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ (v : Fin J → E) (B : ℝ), 0 ≤ B → (∀ j, ‖v j‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖directFineNodalIntegral hJ s h v u‖ ≤ Λ * B * (u - s))
    (z m : E) (F : ℝ → E → E) {L : ℝ} (hL : 0 ≤ L) (k : ℕ)
    (hLip : ∀ u ∈ Icc s (s + h),
      ‖F u (directFinePicard hJ s h z m F (k + 1) u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖directFinePicard hJ s h z m F (k + 1) u - directFinePicard hJ s h z m F k u‖) :
    segSup s h (fun u => directFinePicard hJ s h z m F (k + 2) u -
        directFinePicard hJ s h z m F (k + 1) u) ≤
      Λ * h * L * segSup s h (fun u => directFinePicard hJ s h z m F (k + 1) u -
        directFinePicard hJ s h z m F k u) := by
  have := (directFineNodalOperator E hJ s hh Λ hΛ0 hΛ).picard_contraction_segSup z m F hL hh.le
    k (by simpa only [directFineNodalOperator_picard hJ s hh hΛ0 hΛ] using hLip)
  simpa only [directFineNodalOperator_picard hJ s hh hΛ0 hΛ] using this

end DirectContraction

end Direct

end SqrtDiffusion.Predictor
