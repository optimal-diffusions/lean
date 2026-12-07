import SqrtDiffusion.Algorithm.Execution.CorrectorClip

/-! # Deterministic half-open panel selection

The final endpoint is handled separately, so startup and interior joins select
the right-hand panel without ever adding two panel values.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)

def correctorPanelActive (J : ℕ) (s h : ℝ) (i : Fin J) (u : ℝ) : Prop :=
  directCoarseEndpoint J s h i.castSucc ≤ u ∧ u < directCoarseEndpoint J s h i.succ

instance (J : ℕ) (s h : ℝ) (i : Fin J) (u : ℝ) :
    Decidable (correctorPanelActive J s h i u) := inferInstanceAs (Decidable (_ ∧ _))

include hh

theorem correctorPanelActive_unique {i j : Fin J} {u : ℝ}
    (hi : correctorPanelActive J s h i u) (hj : correctorPanelActive J s h j u) : i = j := by
  have hm := (directCoarseEndpoint_strictMono J s hh).monotone
  rcases lt_trichotomy i j with hij | hij | hij
  · have hp : i.succ ≤ j.castSucc := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
    exact False.elim (lt_irrefl _ ((hi.2.trans_le (hm hp)).trans_le hj.1))
  · exact hij
  · have hp : j.succ ≤ i.castSucc := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
    have hb := (hj.2.trans_le (hm hp)).trans_le hi.1
    exact False.elim (lt_irrefl _ hb)

theorem correctorPanelActive_left (i : Fin J) :
    correctorPanelActive J s h i (directCoarseEndpoint J s h i.castSucc) := by
  refine ⟨le_rfl, (directCoarseEndpoint_strictMono J s hh) ?_⟩
  exact_mod_cast (show i.val < i.val + 1 by omega)

theorem correctorPanelActive_ne_final {i : Fin J} {u : ℝ}
    (hi : correctorPanelActive J s h i u) : u ≠ s + h := by
  have hp : i.succ ≤ Fin.last J := Fin.le_last _
  have hb := hi.2.trans_le ((directCoarseEndpoint_strictMono J s hh).monotone hp)
  simpa only [directCoarseEndpoint_last] using hb.ne

omit hh in
def correctorPanelSum (values : CoarseArray J ι) (u : ℝ) : E :=
  ∑ i : Fin J, if correctorPanelActive J s h i u then
    lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) (values i) u else 0

theorem correctorPanelSum_eq (values : CoarseArray J ι) {i : Fin J} {u : ℝ}
    (hi : correctorPanelActive J s h i u) :
    correctorPanelSum hJ s (h := h) values u =
      lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) (values i) u := by
  unfold correctorPanelSum
  rw [Finset.sum_eq_single i]
  · simp only [ite_eq_left hi]
  · intro j _ hji
    have hj : ¬ correctorPanelActive J s h j u := fun hj =>
      hji (correctorPanelActive_unique s hh hj hi)
    simp only [ite_eq_right hj]
  · simp

theorem correctorPanelSum_before_startup (values : CoarseArray J ι) {u : ℝ}
    (hu : u < s + directCoarseStartup J h) : correctorPanelSum hJ s (h := h) values u = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hle : s + directCoarseStartup J h ≤ directCoarseEndpoint J s h i.castSucc := by
    simpa only [directCoarseEndpoint_zero] using
      (directCoarseEndpoint_strictMono J s hh).monotone (Fin.zero_le i.castSucc)
  have hi : ¬ correctorPanelActive J s h i u := fun hi => (not_lt_of_ge (hle.trans hi.1)) hu
  simp only [ite_eq_right hi]

end SqrtDiffusion.Algorithm.Execution
