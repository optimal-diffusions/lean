import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The deterministic nested grid of the v3 sampler (`top_down_proof.tex`, Section 3.1, `eq:grid`)

`docs/implementation/V3-grid.md`.

For the time range `[u_min, u_max]` and the two step sizes `h_c`, `h_f` the document fixes the following
*unshifted* grid (no random shift, no fine strips, margin `3h_c`):

* the **root intervals** are `[u_min + j h_c, u_min + (j+1) h_c] ⊆ [u_min, u_max - 3h_c]`, `j = 0, 1, …`
  (`V3Grid.IsRoot`, `V3Grid.lt_rootCount_iff`); there are none unless `h_f < h_c`;
* the **terminal region** after the last root has length `< 4h_c` (`termLength_lt`; with no root at all it is the
  whole range, of length `< 4h_c` when `h_f < h_c`), and is partitioned into consecutive **boundary intervals** of
  length `≤ h_f` (`boundaryPiece`); if `h_c ≤ h_f` the whole range is the terminal region;
* the **coarse intervals** are the dyadic descendants of the roots of length `> h_f`: depth `i`, length
  `h_c / 2^i`; together with the boundary intervals they are the **potential intervals**.

A coarse potential interval is `⟨i, n⟩ : Σ _ : ℕ, ℕ`, the interval `[u_min + n h_i, u_min + (n+1) h_i]`,
`h_i = h_c/2^i`, with `n < rootCount · 2^i` (the index in the global lattice `u_min + h_i ℕ`; the root of the
interval is `n / 2^i`, its children are `⟨i+1, 2n⟩`, `⟨i+1, 2n+1⟩`).  Only the grid is formalized here; the
adaptive loop, the budget rule and the count are in `V3GridAdaptive`.
-/

noncomputable section
open Finset

namespace SqrtDiffusion.Algorithm

/-- A time interval. -/
structure V3Piece where
  left : ℝ
  right : ℝ

namespace V3Piece
def length (I : V3Piece) : ℝ := I.right - I.left
end V3Piece

/-- The parameters of the deterministic grid: the time range `[u_min, u_max]` and the step sizes `h_c`, `h_f`. -/
structure V3Grid where
  uMin : ℝ
  uMax : ℝ
  hC : ℝ
  hF : ℝ
  uMin_lt_uMax : uMin < uMax
  hC_pos : 0 < hC
  hF_pos : 0 < hF

namespace V3Grid

variable (G : V3Grid)

/-- The length `L_u = u_max - u_min` of the time range. -/
def span : ℝ := G.uMax - G.uMin

theorem span_pos : 0 < G.span := sub_pos.2 G.uMin_lt_uMax

/-! ### Root intervals -/

/-- `eq:grid`: the root interval `[u_min + j h_c, u_min + (j+1) h_c]` lies in `[u_min, u_max - 3h_c]`
(and `h_f < h_c`; otherwise the whole range consists of boundary intervals). -/
def IsRoot (j : ℕ) : Prop :=
  G.hF < G.hC ∧ G.uMin + ((j : ℝ) + 1) * G.hC ≤ G.uMax - 3 * G.hC

/-- The number of root intervals. -/
def rootCount : ℕ := if G.hF < G.hC then ⌊G.span / G.hC⌋₊ - 3 else 0

theorem lt_rootCount_iff (j : ℕ) : j < G.rootCount ↔ G.IsRoot j := by
  unfold rootCount IsRoot
  by_cases hlt : G.hF < G.hC
  · simp only [hlt, ite_true, true_and]
    have hx : 0 ≤ G.span / G.hC := div_nonneg G.span_pos.le G.hC_pos.le
    have h1 : j < ⌊G.span / G.hC⌋₊ - 3 ↔ j + 4 ≤ ⌊G.span / G.hC⌋₊ := by omega
    rw [h1, Nat.le_floor_iff hx, le_div_iff₀ G.hC_pos]
    unfold span
    push_cast
    constructor <;> intro h <;> nlinarith
  · simp [hlt]

theorem rootCount_eq_zero_of_not (h : ¬ G.hF < G.hC) : G.rootCount = 0 := by
  simp [rootCount, h]

theorem rootCount_mul_le : (G.rootCount : ℝ) * G.hC ≤ G.span := by
  unfold rootCount
  by_cases hlt : G.hF < G.hC
  · simp only [hlt, ite_true]
    have hx : 0 ≤ G.span / G.hC := div_nonneg G.span_pos.le G.hC_pos.le
    have h1 : ((⌊G.span / G.hC⌋₊ - 3 : ℕ) : ℝ) ≤ G.span / G.hC := by
      have : (⌊G.span / G.hC⌋₊ - 3 : ℕ) ≤ ⌊G.span / G.hC⌋₊ := Nat.sub_le _ _
      exact (Nat.cast_le.2 this).trans (Nat.floor_le hx)
    calc ((⌊G.span / G.hC⌋₊ - 3 : ℕ) : ℝ) * G.hC ≤ G.span / G.hC * G.hC :=
          mul_le_mul_of_nonneg_right h1 G.hC_pos.le
      _ = G.span := div_mul_cancel₀ _ G.hC_pos.ne'
  · simp [hlt, G.span_pos.le]

/-- `rootCount ≤ L_u / h_c`. -/
theorem rootCount_le : (G.rootCount : ℝ) ≤ G.span / G.hC := by
  rw [le_div_iff₀ G.hC_pos]; exact G.rootCount_mul_le

/-- The last root ends at or before `u_max - 3h_c`. -/
theorem rootCount_add_three_le (h : 1 ≤ G.rootCount) :
    ((G.rootCount : ℝ) + 3) * G.hC ≤ G.span := by
  have hr := (G.lt_rootCount_iff (G.rootCount - 1)).1 (by omega)
  have : ((G.rootCount - 1 : ℕ) : ℝ) = (G.rootCount : ℝ) - 1 := by
    rw [Nat.cast_sub h]; simp
  have h2 := hr.2
  rw [this] at h2
  unfold span
  nlinarith

/-- No further root fits: the next candidate `j = rootCount` is not a root, when `h_f < h_c`. -/
theorem not_isRoot_rootCount : ¬ G.IsRoot G.rootCount :=
  fun h => lt_irrefl _ ((G.lt_rootCount_iff _).2 h)

theorem span_lt_of_lt (h : G.hF < G.hC) : G.span < ((G.rootCount : ℝ) + 4) * G.hC := by
  have hx : 0 ≤ G.span / G.hC := div_nonneg G.span_pos.le G.hC_pos.le
  have h1 := Nat.lt_floor_add_one (G.span / G.hC)
  have h2 : ⌊G.span / G.hC⌋₊ + 1 ≤ G.rootCount + 4 := by
    unfold rootCount; simp only [h, ite_true]; omega
  have h3 : ((⌊G.span / G.hC⌋₊ : ℝ)) + 1 ≤ (G.rootCount : ℝ) + 4 := by exact_mod_cast h2
  have h4 : G.span / G.hC < (G.rootCount : ℝ) + 4 := by linarith
  rwa [div_lt_iff₀ G.hC_pos] at h4

/-! ### The terminal region and the boundary intervals -/

/-- The start of the terminal region, after the last root interval. -/
def termStart : ℝ := G.uMin + G.rootCount * G.hC

/-- The length of the terminal region. -/
def termLength : ℝ := G.uMax - G.termStart

theorem termLength_eq_span_sub : G.termLength = G.span - G.rootCount * G.hC := by
  unfold termLength termStart span; ring

theorem termLength_eq_of_not (h : ¬ G.hF < G.hC) : G.termLength = G.span := by
  rw [termLength_eq_span_sub, G.rootCount_eq_zero_of_not h]; simp

/-- The terminal region has length `< 4h_c` (when `h_f < h_c`). -/
theorem termLength_lt (h : G.hF < G.hC) : G.termLength < 4 * G.hC := by
  have := G.span_lt_of_lt h
  rw [termLength_eq_span_sub]; nlinarith

/-- The terminal region is not shorter than `3h_c` when roots exist (the margin of `eq:grid`). -/
theorem three_hC_le_termLength (h : 1 ≤ G.rootCount) : 3 * G.hC ≤ G.termLength := by
  have := G.rootCount_add_three_le h
  rw [termLength_eq_span_sub]; nlinarith

theorem termLength_pos : 0 < G.termLength := by
  by_cases h : G.rootCount = 0
  · rw [termLength_eq_span_sub, h]; simpa using G.span_pos
  · have := G.three_hC_le_termLength (by omega)
    linarith [G.hC_pos]

theorem termStart_lt_uMax : G.termStart < G.uMax := by
  have := G.termLength_pos; unfold termLength at this; linarith

theorem uMin_le_termStart : G.uMin ≤ G.termStart := by
  unfold termStart
  have := G.hC_pos
  have : (0 : ℝ) ≤ G.rootCount * G.hC := by positivity
  linarith

/-- The number of boundary intervals: the terminal region cut at the step size `h_f`, the last one shortened. -/
def boundaryCount : ℕ := ⌈G.termLength / G.hF⌉₊

theorem boundaryCount_pos : 0 < G.boundaryCount :=
  Nat.ceil_pos.2 (div_pos G.termLength_pos G.hF_pos)

theorem boundaryCount_lt : (G.boundaryCount : ℝ) < G.termLength / G.hF + 1 :=
  Nat.ceil_lt_add_one (div_nonneg G.termLength_pos.le G.hF_pos.le)

/-- `boundaryCount < 1 + 4h_c/h_f` when `h_f < h_c`. -/
theorem boundaryCount_lt_of_lt (h : G.hF < G.hC) :
    (G.boundaryCount : ℝ) < 4 * G.hC / G.hF + 1 := by
  have h1 := G.boundaryCount_lt
  have h2 := div_lt_div_of_pos_right (G.termLength_lt h) G.hF_pos
  linarith

/-- `boundaryCount < 1 + L_u/h_f` when `h_c ≤ h_f` (the case `h_f < h_c` with no root fitting is not proved by this lemma). -/
theorem boundaryCount_lt_of_not (h : ¬ G.hF < G.hC) :
    (G.boundaryCount : ℝ) < G.span / G.hF + 1 := by
  have h1 := G.boundaryCount_lt
  rwa [G.termLength_eq_of_not h] at h1

/-! ### The initial partition: root intervals, then boundary intervals -/

/-- The nodes of the initial partition: `u_min + k h_c` for `k ≤ rootCount`, then the terminal region cut at
`h_f` and capped at `u_max`. -/
def node (k : ℕ) : ℝ :=
  if k ≤ G.rootCount then G.uMin + k * G.hC
  else min (G.termStart + ((k - G.rootCount : ℕ) : ℝ) * G.hF) G.uMax

/-- The number of intervals of the initial partition. -/
def initialCount : ℕ := G.rootCount + G.boundaryCount

theorem node_root {k : ℕ} (hk : k ≤ G.rootCount) : G.node k = G.uMin + k * G.hC := by
  simp [node, hk]

theorem node_boundary (b : ℕ) :
    G.node (G.rootCount + b) = min (G.termStart + (b : ℝ) * G.hF) G.uMax := by
  unfold node
  by_cases hb : b = 0
  · subst hb
    simp only [add_zero, le_refl, ite_true, Nat.cast_zero, zero_mul]
    rw [min_eq_left G.termStart_lt_uMax.le]
    rfl
  · have : ¬ G.rootCount + b ≤ G.rootCount := by omega
    simp only [this, ite_false]
    rw [Nat.add_sub_cancel_left]

theorem node_zero : G.node 0 = G.uMin := by
  rw [G.node_root (Nat.zero_le _)]; simp

theorem node_initialCount : G.node G.initialCount = G.uMax := by
  unfold initialCount
  rw [node_boundary]
  apply min_eq_right
  have h := (div_le_iff₀ G.hF_pos).1 (Nat.le_ceil (G.termLength / G.hF))
  unfold boundaryCount termLength at *
  linarith

/-- The `k`-th interval of the initial partition. -/
def initialPiece (k : ℕ) : V3Piece := ⟨G.node k, G.node (k + 1)⟩

/-- The `j`-th root interval is `[u_min + j h_c, u_min + (j+1) h_c]`. -/
theorem initialPiece_root {k : ℕ} (hk : k < G.rootCount) :
    G.initialPiece k = ⟨G.uMin + k * G.hC, G.uMin + ((k : ℝ) + 1) * G.hC⟩ := by
  unfold initialPiece
  rw [G.node_root hk.le, G.node_root (Nat.succ_le_of_lt hk)]
  push_cast; rfl

/-- The `b`-th boundary interval `[u_term + b h_f, min(u_term + (b+1)h_f, u_max)]`. -/
def boundaryPiece (b : ℕ) : V3Piece :=
  ⟨G.termStart + (b : ℝ) * G.hF, min (G.termStart + ((b : ℝ) + 1) * G.hF) G.uMax⟩

theorem initialPiece_boundary (b : ℕ) (hb : b < G.boundaryCount) :
    G.initialPiece (G.rootCount + b) = G.boundaryPiece b := by
  have hlt : G.termStart + (b : ℝ) * G.hF < G.uMax := by
    have h1 : (b : ℝ) < G.termLength / G.hF := Nat.lt_ceil.1 hb
    have h2 := (lt_div_iff₀ G.hF_pos).1 h1
    unfold termLength at h2; linarith
  unfold initialPiece boundaryPiece
  rw [node_boundary, show G.rootCount + b + 1 = G.rootCount + (b + 1) by omega, node_boundary,
    min_eq_left hlt.le]
  push_cast; rfl

/-- The initial partition is a partition of `[u_min, u_max]` into consecutive non-degenerate intervals. -/
theorem initialPiece_left_lt_right {k : ℕ} (hk : k < G.initialCount) :
    (G.initialPiece k).left < (G.initialPiece k).right := by
  by_cases hr : k < G.rootCount
  · rw [G.initialPiece_root hr]
    have := G.hC_pos
    show G.uMin + k * G.hC < G.uMin + ((k : ℝ) + 1) * G.hC
    nlinarith
  · obtain ⟨b, rfl⟩ : ∃ b, k = G.rootCount + b := ⟨k - G.rootCount, by omega⟩
    have hb : b < G.boundaryCount := by unfold initialCount at hk; omega
    rw [G.initialPiece_boundary b hb]
    have hlt : G.termStart + (b : ℝ) * G.hF < G.uMax := by
      have h1 : (b : ℝ) < G.termLength / G.hF := Nat.lt_ceil.1 hb
      have h2 := (lt_div_iff₀ G.hF_pos).1 h1
      unfold termLength at h2; linarith
    show G.termStart + (b : ℝ) * G.hF < min (G.termStart + ((b : ℝ) + 1) * G.hF) G.uMax
    have := G.hF_pos
    exact lt_min (by nlinarith) hlt

/-- Consecutive intervals share endpoints. -/
theorem initialPiece_right_eq_left (k : ℕ) :
    (G.initialPiece k).right = (G.initialPiece (k + 1)).left := rfl

/-- A root interval has length `h_c`. -/
theorem initialPiece_length_root {k : ℕ} (hk : k < G.rootCount) :
    (G.initialPiece k).length = G.hC := by
  rw [G.initialPiece_root hk]; unfold V3Piece.length; ring

/-- A boundary interval has length `≤ h_f`. -/
theorem boundaryPiece_length_le (b : ℕ) :
    (G.boundaryPiece b).length ≤ G.hF := by
  unfold V3Piece.length boundaryPiece
  have : min (G.termStart + ((b : ℝ) + 1) * G.hF) G.uMax ≤ G.termStart + ((b : ℝ) + 1) * G.hF :=
    min_le_left _ _
  simp only
  nlinarith

theorem boundaryPiece_left_ge (b : ℕ) : G.termStart ≤ (G.boundaryPiece b).left := by
  unfold boundaryPiece
  have := G.hF_pos
  have : (0 : ℝ) ≤ b * G.hF := by positivity
  simp only; linarith

theorem boundaryPiece_right_le (b : ℕ) : (G.boundaryPiece b).right ≤ G.uMax := min_le_right _ _

/-- The first boundary interval starts where the last root ends. -/
theorem boundaryPiece_zero_left : (G.boundaryPiece 0).left = G.termStart := by
  simp [boundaryPiece]

/-- The last boundary interval ends at `u_max`. -/
theorem boundaryPiece_last_right :
    (G.boundaryPiece (G.boundaryCount - 1)).right = G.uMax := by
  have hb := G.boundaryCount_pos
  have h := (div_le_iff₀ G.hF_pos).1 (Nat.le_ceil (G.termLength / G.hF))
  unfold boundaryPiece
  simp only
  apply min_eq_right
  have : (((G.boundaryCount - 1 : ℕ) : ℝ) + 1) = (G.boundaryCount : ℝ) := by
    rw [Nat.cast_sub hb]; simp
  rw [this]
  unfold boundaryCount termLength at *
  linarith

/-! ### Dyadic scales and coarse potential intervals -/

/-- The dyadic step sizes `h_i = h_c / 2^i`. -/
def mesh (i : ℕ) : ℝ := G.hC / 2 ^ i

theorem mesh_pos (i : ℕ) : 0 < G.mesh i := div_pos G.hC_pos (by positivity)

theorem mesh_zero : G.mesh 0 = G.hC := by simp [mesh]

theorem mesh_succ (i : ℕ) : G.mesh (i + 1) = G.mesh i / 2 := by
  unfold mesh; rw [pow_succ]; field_simp

theorem pow_mul_mesh (i : ℕ) : (2 : ℝ) ^ i * G.mesh i = G.hC := by
  unfold mesh; field_simp

theorem mesh_le_hC (i : ℕ) : G.mesh i ≤ G.hC := by
  unfold mesh
  have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  exact div_le_self G.hC_pos.le this

theorem mesh_antitone {i j : ℕ} (h : i ≤ j) : G.mesh j ≤ G.mesh i := by
  unfold mesh
  exact div_le_div_of_nonneg_left G.hC_pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem exists_mesh_le : ∃ i, G.mesh i ≤ G.hF := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (G.hC / G.hF) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  unfold mesh
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ G.hF_pos] at hn
  linarith

/-- The smallest depth `i` with `h_c / 2^i ≤ h_f` (so that depths `i < fineDepth` are the coarse ones). -/
def fineDepth : ℕ := Nat.find G.exists_mesh_le

/-- Depth `i` is coarse iff `h_c / 2^i > h_f`. -/
theorem lt_fineDepth_iff (i : ℕ) : i < G.fineDepth ↔ G.hF < G.mesh i := by
  constructor
  · intro h
    have := Nat.find_min G.exists_mesh_le h
    exact not_le.1 this
  · intro h
    by_contra hc
    have hle : G.fineDepth ≤ i := not_lt.1 hc
    have h1 : G.mesh G.fineDepth ≤ G.hF := Nat.find_spec G.exists_mesh_le
    have h2 := G.mesh_antitone hle
    linarith

theorem fineDepth_eq_zero_of_not (h : ¬ G.hF < G.hC) : G.fineDepth = 0 := by
  by_contra hne
  have := (G.lt_fineDepth_iff 0).1 (Nat.pos_of_ne_zero hne)
  rw [G.mesh_zero] at this
  exact h this

/-- The coarse potential intervals: `⟨i, n⟩` with `h_c/2^i > h_f` and `n < rootCount · 2^i`. -/
def coarse : Finset (Σ _ : ℕ, ℕ) :=
  (range G.fineDepth).sigma fun i => range (G.rootCount * 2 ^ i)

theorem mem_coarse {p : Σ _ : ℕ, ℕ} :
    p ∈ G.coarse ↔ p.1 < G.fineDepth ∧ p.2 < G.rootCount * 2 ^ p.1 := by
  simp [coarse, Finset.mem_sigma]

/-- The starting time of the coarse interval `⟨i, n⟩`: a point of the lattice `u_min + h_i ℕ`. -/
def start (p : Σ _ : ℕ, ℕ) : ℝ := G.uMin + p.2 * G.mesh p.1

/-- The end of the coarse interval `⟨i, n⟩`. -/
def stop (p : Σ _ : ℕ, ℕ) : ℝ := G.uMin + ((p.2 : ℝ) + 1) * G.mesh p.1

/-- The coarse interval `⟨i, n⟩`. -/
def coarsePiece (p : Σ _ : ℕ, ℕ) : V3Piece := ⟨G.start p, G.stop p⟩

theorem coarsePiece_length (p : Σ _ : ℕ, ℕ) : (G.coarsePiece p).length = G.mesh p.1 := by
  unfold coarsePiece V3Piece.length start stop; ring

theorem stop_eq_start_add (p : Σ _ : ℕ, ℕ) : G.stop p = G.start p + G.mesh p.1 := by
  unfold start stop; ring

/-- A coarse potential interval is longer than `h_f` and at most `h_c`. -/
theorem hF_lt_mesh {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) : G.hF < G.mesh p.1 :=
  (G.lt_fineDepth_iff _).1 (G.mem_coarse.1 hp).1

theorem hF_lt_hC_of_mem {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) : G.hF < G.hC :=
  (G.hF_lt_mesh hp).trans_le (G.mesh_le_hC _)

theorem one_le_rootCount_of_mem {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) : 1 ≤ G.rootCount := by
  have h := (G.mem_coarse.1 hp).2
  by_contra hc
  have : G.rootCount = 0 := by omega
  rw [this] at h; simp at h

/-- The coarse intervals of depth `0` are exactly the root intervals. -/
theorem mem_coarse_zero_iff (n : ℕ) : (⟨0, n⟩ : Σ _ : ℕ, ℕ) ∈ G.coarse ↔ G.IsRoot n := by
  rw [← G.lt_rootCount_iff, G.mem_coarse]
  simp only [pow_zero, mul_one, and_iff_right_iff_imp]
  intro hn
  exact (G.lt_fineDepth_iff 0).2 (by
    rw [G.mesh_zero]
    by_contra hc
    have := G.rootCount_eq_zero_of_not hc
    omega)

/-- The root of a coarse interval: `⟨0, n / 2^i⟩`. -/
def rootOf (p : Σ _ : ℕ, ℕ) : ℕ := p.2 / 2 ^ p.1

theorem rootOf_lt {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) : rootOf p < G.rootCount := by
  unfold rootOf
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (G.mem_coarse.1 hp).2

theorem isRoot_rootOf {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) : G.IsRoot (rootOf p) :=
  (G.lt_rootCount_iff _).1 (G.rootOf_lt hp)


/-- A coarse interval lies in its root `[u_min + q h_c, u_min + (q+1) h_c]`, `q = n / 2^i`. -/
theorem root_contains (p : Σ _ : ℕ, ℕ) :
    G.uMin + (rootOf p : ℝ) * G.hC ≤ G.start p ∧
      G.stop p ≤ G.uMin + ((rootOf p : ℝ) + 1) * G.hC := by
  have h1 : rootOf p * 2 ^ p.1 ≤ p.2 := Nat.div_mul_le_self _ _
  have h2 : p.2 < 2 ^ p.1 * (rootOf p + 1) := by
    unfold rootOf; exact Nat.lt_mul_div_succ _ (by positivity)
  have h1' : ((rootOf p : ℝ)) * 2 ^ p.1 ≤ p.2 := by exact_mod_cast h1
  have h2' : ((p.2 : ℝ)) + 1 ≤ 2 ^ p.1 * ((rootOf p : ℝ) + 1) := by exact_mod_cast h2
  have hm := G.mesh_pos p.1
  have hc := G.pow_mul_mesh p.1
  constructor
  · unfold start
    nlinarith
  · unfold stop
    nlinarith

/-- **Time room.**  A coarse potential interval `[s, s+h]` ends before the terminal region and
`s + 4h ≤ u_max`: this is the hypothesis of `hu_of_manuscript_root`. -/
theorem stop_le_termStart {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) : G.stop p ≤ G.termStart := by
  have h := (G.mem_coarse.1 hp).2
  have h' : (p.2 : ℝ) + 1 ≤ (G.rootCount : ℝ) * 2 ^ p.1 := by exact_mod_cast h
  have hm := G.mesh_pos p.1
  have hc := G.pow_mul_mesh p.1
  unfold stop termStart
  nlinarith

theorem start_add_four_le {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) :
    G.start p + 4 * G.mesh p.1 ≤ G.uMax := by
  have h1 := G.stop_le_termStart hp
  have h2 := G.three_hC_le_termLength (G.one_le_rootCount_of_mem hp)
  have h3 := G.mesh_le_hC p.1
  have h4 := G.stop_eq_start_add p
  unfold termLength at h2
  linarith

theorem stop_add_three_le {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) :
    G.stop p + 3 * G.mesh p.1 ≤ G.uMax := by
  have := G.start_add_four_le hp
  have := G.stop_eq_start_add p
  linarith

/-- The same, in the form of the root of the interval: `S₀ = u_min + q h_c`, `S₀ + 4h_c ≤ u_max`,
`s + h ≤ S₀ + h_c`. -/
theorem root_room {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) :
    G.start p + G.mesh p.1 ≤ (G.uMin + (rootOf p : ℝ) * G.hC) + G.hC ∧
      (G.uMin + (rootOf p : ℝ) * G.hC) + 4 * G.hC ≤ G.uMax := by
  have h1 := (G.root_contains p).2
  have h2 := (G.isRoot_rootOf hp).2
  have h3 := G.stop_eq_start_add p
  constructor <;> nlinarith

theorem start_lt_uMax {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) : G.start p < G.uMax := by
  have := G.start_add_four_le hp
  have := G.mesh_pos p.1
  linarith

theorem uMin_le_start (p : Σ _ : ℕ, ℕ) : G.uMin ≤ G.start p := by
  unfold start
  have := G.mesh_pos p.1
  have : (0 : ℝ) ≤ p.2 * G.mesh p.1 := by positivity
  linarith

/-! ### Lattices -/

/-- All starting times of coarse potential intervals of length `h_i` lie on the single lattice `u_min + h_i ℕ`;
the lattices are nested. -/
theorem start_mem_lattice (p : Σ _ : ℕ, ℕ) : ∃ n : ℕ, G.start p = G.uMin + n * G.mesh p.1 :=
  ⟨p.2, rfl⟩

theorem lattice_nested {i j : ℕ} (h : i ≤ j) (n : ℕ) :
    G.uMin + (n : ℝ) * G.mesh i = G.uMin + ((n * 2 ^ (j - i) : ℕ) : ℝ) * G.mesh j := by
  have : G.mesh i = 2 ^ (j - i) * G.mesh j := by
    unfold mesh
    have : (2 : ℝ) ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [this]; push_cast; ring

theorem start_injective_depth {p q : Σ _ : ℕ, ℕ} (hpq : p.1 = q.1) (h : G.start p = G.start q) :
    p = q := by
  obtain ⟨i, n⟩ := p
  obtain ⟨j, m⟩ := q
  simp only at hpq; subst hpq
  have hm := G.mesh_pos i
  unfold start at h
  simp only at h
  have : (n : ℝ) = m := by
    have := mul_right_cancel₀ hm.ne' (by linarith : (n : ℝ) * G.mesh i = m * G.mesh i)
    exact this
  have := Nat.cast_injective this
  subst this; rfl

/-! ### Dyadic structure -/

/-- The two children of a coarse interval (its halves). -/
def leftChild (p : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨p.1 + 1, 2 * p.2⟩
def rightChild (p : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨p.1 + 1, 2 * p.2 + 1⟩
/-- The parent (of a non-root interval). -/
def parent (p : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨p.1 - 1, p.2 / 2⟩

theorem start_leftChild (p : Σ _ : ℕ, ℕ) : G.start (leftChild p) = G.start p := by
  unfold start leftChild
  simp only [G.mesh_succ]; push_cast; ring

theorem stop_leftChild (p : Σ _ : ℕ, ℕ) :
    G.stop (leftChild p) = G.start p + G.mesh p.1 / 2 := by
  unfold stop start leftChild
  simp only [G.mesh_succ]; push_cast; ring

theorem start_rightChild (p : Σ _ : ℕ, ℕ) :
    G.start (rightChild p) = G.start p + G.mesh p.1 / 2 := by
  unfold start rightChild
  simp only [G.mesh_succ]; push_cast; ring

theorem stop_rightChild (p : Σ _ : ℕ, ℕ) : G.stop (rightChild p) = G.stop p := by
  unfold stop rightChild
  simp only [G.mesh_succ]; push_cast; ring

theorem mesh_leftChild (p : Σ _ : ℕ, ℕ) : G.mesh (leftChild p).1 = G.mesh p.1 / 2 :=
  G.mesh_succ _

theorem mesh_rightChild (p : Σ _ : ℕ, ℕ) : G.mesh (rightChild p).1 = G.mesh p.1 / 2 :=
  G.mesh_succ _

@[simp] theorem parent_leftChild (p : Σ _ : ℕ, ℕ) : parent (leftChild p) = p := by
  obtain ⟨i, n⟩ := p
  simp [parent, leftChild]

@[simp] theorem parent_rightChild (p : Σ _ : ℕ, ℕ) : parent (rightChild p) = p := by
  obtain ⟨i, n⟩ := p
  simp only [parent, rightChild]
  congr 1
  · omega

theorem eq_child_parent {p : Σ _ : ℕ, ℕ} (hp : 0 < p.1) :
    p = leftChild (parent p) ∨ p = rightChild (parent p) := by
  obtain ⟨i, n⟩ := p
  simp only at hp
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · left
    simp only [parent, leftChild]
    have : i - 1 + 1 = i := by omega
    have h2 : 2 * (n / 2) = n := by omega
    rw [this, h2]
  · right
    simp only [parent, rightChild]
    have : i - 1 + 1 = i := by omega
    have h2 : 2 * (n / 2) + 1 = n := by omega
    rw [this, h2]

/-- The parent of a coarse interval of positive depth is a coarse interval. -/
theorem parent_mem_coarse {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) (h0 : 0 < p.1) :
    parent p ∈ G.coarse := by
  rw [G.mem_coarse] at hp ⊢
  obtain ⟨h1, h2⟩ := hp
  simp only [parent]
  refine ⟨by omega, ?_⟩
  have : 2 ^ p.1 = 2 ^ (p.1 - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  rw [this, ← mul_assoc] at h2
  omega

/-- The children of a coarse interval are coarse intervals iff they are longer than `h_f`; in particular
a coarse interval of length `≤ 2 h_f` has no coarse children. -/
theorem children_mem_coarse_iff {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) :
    leftChild p ∈ G.coarse ↔ 2 * G.hF < G.mesh p.1 := by
  rw [G.mem_coarse]
  have h2 := (G.mem_coarse.1 hp).2
  unfold leftChild
  simp only
  rw [G.lt_fineDepth_iff, G.mesh_succ, pow_succ]
  constructor
  · rintro ⟨h, _⟩; linarith
  · intro h
    refine ⟨by linarith, ?_⟩
    have : 2 * p.2 < G.rootCount * (2 ^ p.1 * 2) := by
      rw [← mul_assoc]; omega
    exact this

theorem rightChild_mem_coarse_iff {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) :
    rightChild p ∈ G.coarse ↔ 2 * G.hF < G.mesh p.1 := by
  rw [← G.children_mem_coarse_iff hp, G.mem_coarse, G.mem_coarse]
  have h2 := (G.mem_coarse.1 hp).2
  unfold leftChild rightChild
  simp only [pow_succ]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, by rw [← mul_assoc] at h' ⊢; omega⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by rw [← mul_assoc] at h' ⊢; omega⟩

/-! ### Counts -/

/-- The number of coarse potential intervals of depth `i` (length `h_i`). -/
theorem card_coarse_depth (i : ℕ) :
    (range (G.rootCount * 2 ^ i)).card = G.rootCount * 2 ^ i := card_range _

/-- At most `L_u / h` potential intervals of length `h = h_i`. -/
theorem coarse_depth_count_le (i : ℕ) :
    ((G.rootCount * 2 ^ i : ℕ) : ℝ) ≤ G.span / G.mesh i := by
  rw [le_div_iff₀ (G.mesh_pos i)]
  have := G.rootCount_mul_le
  have hc := G.pow_mul_mesh i
  push_cast
  calc (G.rootCount : ℝ) * 2 ^ i * G.mesh i = G.rootCount * (2 ^ i * G.mesh i) := by ring
    _ = G.rootCount * G.hC := by rw [hc]
    _ ≤ G.span := this

theorem card_coarse : G.coarse.card = ∑ i ∈ range G.fineDepth, G.rootCount * 2 ^ i := by
  simp [coarse, Finset.card_sigma]

/-- The number of intervals of the initial partition: `≤ L_u / h_c` roots and the boundary intervals. -/
theorem initialCount_eq : G.initialCount = G.rootCount + G.boundaryCount := rfl

/-! ### The strength -/

/-- The diffusion strength as a deterministic function of time: `η` on the root intervals (and their
descendants), `η_b = 1/2` on the boundary intervals. -/
def strength (η t : ℝ) : ℝ := if t < G.termStart then η else 1 / 2

theorem strength_coarse {p : Σ _ : ℕ, ℕ} (hp : p ∈ G.coarse) (η : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ico (G.start p) (G.stop p)) : G.strength η t = η := by
  have := G.stop_le_termStart hp
  simp [strength, ht.2.trans_le this]

theorem strength_boundary (η : ℝ) (b : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (G.boundaryPiece b).left (G.boundaryPiece b).right) :
    G.strength η t = 1 / 2 := by
  have := G.boundaryPiece_left_ge b
  simp [strength, not_lt.2 (this.trans ht.1)]

end V3Grid

end SqrtDiffusion.Algorithm
