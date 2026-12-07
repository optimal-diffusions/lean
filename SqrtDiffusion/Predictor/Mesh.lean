import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The direct predictor's coarse and fine meshes

This module implements the direct coarse mesh in `eq:direct-picard-mesh` of the
v2 manuscript: startup length `h / 2^J`, followed by `J` dyadic panels. It does
not define or identify the retained approximate-score reference mesh. The fine
interval is defined separately and has no startup interval.

Closed panels share endpoints; their open interiors are disjoint. These facts
make no assertion about equality of one-sided derivatives at a shared node.
-/

noncomputable section

namespace SqrtDiffusion.Predictor

open Set

/-- The startup length of the direct coarse predictor. -/
def directCoarseStartup (J : ℕ) (h : ℝ) : ℝ := h / 2 ^ J

/-- The `J + 1` endpoints of the direct coarse interpolation panels. -/
def directCoarseEndpoint (J : ℕ) (s h : ℝ) (i : Fin (J + 1)) : ℝ :=
  s + 2 ^ (i : ℕ) * directCoarseStartup J h

/-- A closed panel of the direct coarse mesh, indexed from zero. -/
def directCoarsePanel (J : ℕ) (s h : ℝ) (i : Fin J) : Set ℝ :=
  Icc (directCoarseEndpoint J s h i.castSucc) (directCoarseEndpoint J s h i.succ)

/-- The open interior between the endpoints of a direct coarse panel. -/
def directCoarsePanelInterior (J : ℕ) (s h : ℝ) (i : Fin J) : Set ℝ :=
  Ioo (directCoarseEndpoint J s h i.castSucc) (directCoarseEndpoint J s h i.succ)

/-- The interval on which the direct coarse predictor keeps the Euler curve. -/
def directCoarseStartupInterval (J : ℕ) (s h : ℝ) : Set ℝ :=
  Icc s (s + directCoarseStartup J h)

/-- The entire direct fine interpolation interval, with no startup subdivision. -/
def directFineInterval (s h : ℝ) : Set ℝ := Icc s (s + h)

lemma directCoarseStartup_pos (J : ℕ) {h : ℝ} (hh : 0 < h) :
    0 < directCoarseStartup J h := by
  exact div_pos hh (pow_pos (by norm_num) _)

lemma directCoarseStartup_le_half {J : ℕ} (hJ : 2 ≤ J) {h : ℝ} (hh : 0 < h) :
    directCoarseStartup J h ≤ h / 2 := by
  apply div_le_div_of_nonneg_left hh.le (by norm_num)
  simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
    (show 1 ≤ J by omega))

@[simp] lemma directCoarseEndpoint_zero (J : ℕ) (s h : ℝ) :
    directCoarseEndpoint J s h 0 = s + directCoarseStartup J h := by
  simp [directCoarseEndpoint]

@[simp] lemma directCoarseEndpoint_last (J : ℕ) (s h : ℝ) :
    directCoarseEndpoint J s h (Fin.last J) = s + h := by
  simp [directCoarseEndpoint, directCoarseStartup, mul_div_cancel₀]

lemma directCoarseEndpoint_strictMono (J : ℕ) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    StrictMono (directCoarseEndpoint J s h) := by
  intro i j hij
  simpa [directCoarseEndpoint, add_comm] using add_lt_add_left (mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ (show (1 : ℝ) < 2 by norm_num) hij) (directCoarseStartup_pos J hh)) s

/-- The panel agrees literally with the manuscript's dyadic formula. -/
lemma directCoarsePanel_eq (J : ℕ) (s h : ℝ) (i : Fin J) :
    directCoarsePanel J s h i =
      Icc (s + 2 ^ (i : ℕ) * directCoarseStartup J h)
        (s + 2 ^ ((i : ℕ) + 1) * directCoarseStartup J h) := rfl

lemma directCoarsePanel_width (J : ℕ) (s h : ℝ) (i : Fin J) :
    directCoarseEndpoint J s h i.succ - directCoarseEndpoint J s h i.castSucc =
      2 ^ (i : ℕ) * directCoarseStartup J h := by
  simp only [directCoarseEndpoint, Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

lemma directCoarsePanel_width_pos (J : ℕ) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (i : Fin J) :
    0 < directCoarseEndpoint J s h i.succ - directCoarseEndpoint J s h i.castSucc := by
  rw [directCoarsePanel_width]
  exact mul_pos (pow_pos (by norm_num) _) (directCoarseStartup_pos J hh)

/-- Consecutive panels have the same common endpoint, despite distinct indices. -/
lemma directCoarsePanel_shared_endpoint (J : ℕ) (s h : ℝ) {i j : Fin J}
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    directCoarseEndpoint J s h i.succ = directCoarseEndpoint J s h j.castSucc := by
  simp only [directCoarseEndpoint, Fin.val_succ, Fin.val_castSucc, hij]

/-- Adjacent closed panels meet at exactly their common endpoint. -/
lemma directCoarsePanel_inter_adjacent (J : ℕ) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {i j : Fin J} (hij : (j : ℕ) = (i : ℕ) + 1) :
    directCoarsePanel J s h i ∩ directCoarsePanel J s h j =
      {directCoarseEndpoint J s h i.succ} := by
  have hmono := (directCoarseEndpoint_strictMono J s hh).monotone
  unfold directCoarsePanel
  rw [← directCoarsePanel_shared_endpoint J s h hij]
  exact Icc_inter_Icc_eq_singleton (hmono (by exact Nat.le_succ _))
    (by rw [directCoarsePanel_shared_endpoint J s h hij]; exact hmono (by exact Nat.le_succ _))

lemma directCoarsePanelInterior_disjoint (J : ℕ) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {i j : Fin J} (hij : i ≠ j) :
    Disjoint (directCoarsePanelInterior J s h i) (directCoarsePanelInterior J s h j) := by
  have hmono := (directCoarseEndpoint_strictMono J s hh).monotone
  rcases lt_or_gt_of_ne hij with hij | hji
  · apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hsep : directCoarseEndpoint J s h i.succ ≤
        directCoarseEndpoint J s h j.castSucc := hmono (by exact hij)
    exact (not_lt_of_ge hsep) (lt_trans hxj.1 hxi.2)
  · apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hsep : directCoarseEndpoint J s h j.succ ≤
        directCoarseEndpoint J s h i.castSucc := hmono (by exact hji)
    exact (not_lt_of_ge hsep) (lt_trans hxi.1 hxj.2)

/-- The open panel interval is the topological interior of the closed panel. -/
lemma interior_directCoarsePanel (J : ℕ) (s h : ℝ) (i : Fin J) :
    interior (directCoarsePanel J s h i) = directCoarsePanelInterior J s h i := by
  exact interior_Icc

lemma directCoarsePanel_interiors_disjoint (J : ℕ) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {i j : Fin J} (hij : i ≠ j) :
    Disjoint (interior (directCoarsePanel J s h i))
      (interior (directCoarsePanel J s h j)) := by
  simpa only [interior_directCoarsePanel] using directCoarsePanelInterior_disjoint J s hh hij

/-- A finite chain of closed intervals covers the interval between its extremes. -/
private lemma iUnion_fin_Icc_of_monotone (f : ℕ → ℝ) (hf : Monotone f) (n : ℕ) :
    (⋃ i : Fin (n + 1), Icc (f i) (f ((i : ℕ) + 1))) = Icc (f 0) (f (n + 1)) := by
  induction n with
  | zero =>
    ext x
    simp
  | succ n ih =>
    rw [Set.iUnion_fin_add_one_eq_iUnion_castSucc]
    change (⋃ i : Fin (n + 1), Icc (f i) (f ((i : ℕ) + 1))) ∪
      Icc (f (n + 1)) (f (n + 1 + 1)) = _
    rw [ih]
    exact Icc_union_Icc_eq_Icc (hf (Nat.zero_le _)) (hf (Nat.le_succ _))

/-- The direct coarse panels cover all of the step after startup. -/
lemma iUnion_directCoarsePanel {J : ℕ} (hJ : 2 ≤ J) (s : ℝ) {h : ℝ}
    (hh : 0 < h) :
    (⋃ i : Fin J, directCoarsePanel J s h i) = Icc (s + directCoarseStartup J h) (s + h) := by
  cases J with
  | zero => omega
  | succ n =>
    have hmono : Monotone (fun i : ℕ => s + 2 ^ i * directCoarseStartup (n + 1) h) := by
      intro i j hij
      simpa [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hij) (directCoarseStartup_pos (n + 1) hh).le) s
    simpa [directCoarsePanel, directCoarseEndpoint, directCoarseStartup, mul_div_cancel₀]
      using iUnion_fin_Icc_of_monotone _ hmono n

/-- Adding the startup interval recovers the complete coarse step. -/
lemma directCoarseStartupInterval_union_panels {J : ℕ} (hJ : 2 ≤ J) (s : ℝ)
    {h : ℝ} (hh : 0 < h) :
    directCoarseStartupInterval J s h ∪ (⋃ i : Fin J, directCoarsePanel J s h i) =
      Icc s (s + h) := by
  rw [iUnion_directCoarsePanel hJ s hh]
  apply Icc_union_Icc_eq_Icc
  · exact le_add_of_nonneg_right (directCoarseStartup_pos _ hh).le
  · have := directCoarseStartup_le_half hJ hh
    linarith

@[simp] lemma directFineInterval_eq (s h : ℝ) :
    directFineInterval s h = Icc s (s + h) := rfl

lemma directFineInterval_width_pos (s : ℝ) {h : ℝ} (hh : 0 < h) :
    0 < (s + h) - s := by simpa using hh

/-- Boundary check: two panels have startup length `h / 4`. -/
@[simp] lemma directCoarseStartup_two (h : ℝ) : directCoarseStartup 2 h = h / 4 := by
  norm_num [directCoarseStartup]

/-- At `J = 2` the first coarse panel is `[s + h/4, s + h/2]`. -/
lemma directCoarsePanel_two_zero (s h : ℝ) :
    directCoarsePanel 2 s h 0 = Icc (s + h / 4) (s + h / 2) := by
  simp only [directCoarsePanel_eq, Fin.val_zero, pow_zero, one_mul,
    directCoarseStartup_two]
  congr 1
  norm_num
  ring

/-- At `J = 2` the second coarse panel is `[s + h/2, s + h]`. -/
lemma directCoarsePanel_two_one (s h : ℝ) :
    directCoarsePanel 2 s h 1 = Icc (s + h / 2) (s + h) := by
  norm_num [directCoarsePanel_eq, directCoarseStartup]
  congr 1 <;> ring

end SqrtDiffusion.Predictor
