import SqrtDiffusion.Algorithm.Execution.CorrectorGuide

/-! # Direct one-sided guide derivatives from stored arrays -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ) (z m : EuclideanSpace ℝ ι)

theorem correctorGuide_fine_hasDerivAt (stored : FineStored J ι) (u : ℝ) :
    HasDerivAt (correctorGuide hJ s h eta z m (.inl stored))
      (correctorGuideDerivative hJ s h eta z m (.inl stored) u) u :=
  hasDerivAt_correctorGuide_of hJ s h eta z m (.inl stored) u
    (hasDerivAt_fineStoredEval hJ s h z m stored u)

variable (hh : 0 < h) (values : CoarseArray J ι)
include hh

theorem correctorGuide_coarse_hasDerivAt_panel (i : Fin J) {u : ℝ}
    (hu : u ∈ directCoarsePanelInterior J s h i) :
    HasDerivAt (correctorGuide hJ s h eta z m (.inr (some values)))
      (correctorGuideDerivative hJ s h eta z m (.inr (some values)) u) u :=
  hasDerivAt_correctorGuide_of hJ s h eta z m (.inr (some values)) u
    (hasDerivAt_coarseStoredEval_panel hJ s hh z m values i hu)

theorem correctorGuide_coarse_hasDerivAt_startup {u : ℝ} (hu : u < s + directCoarseStartup J h) :
    HasDerivAt (correctorGuide hJ s h eta z m (.inr (some values)))
      (correctorGuideDerivative hJ s h eta z m (.inr (some values)) u) u :=
  hasDerivAt_correctorGuide_of hJ s h eta z m (.inr (some values)) u
    (hasDerivAt_coarseStoredEval_startup hJ s hh z m values hu)

theorem correctorGuide_coarse_selected_right (i : Fin J) :
    let t := directCoarseEndpoint J s h i.castSucc
    HasDerivWithinAt (correctorGuide hJ s h eta z m (.inr (some values)))
      (correctorGuideDerivative hJ s h eta z m (.inr (some values)) t) (Ici t) t :=
  hasDerivWithinAt_correctorGuide_of hJ s h eta z m (.inr (some values)) _ _
    (hasDerivWithinAt_coarseStoredEval_selected_right hJ s hh z m values i)

theorem correctorGuide_coarse_selected_final :
    HasDerivWithinAt (correctorGuide hJ s h eta z m (.inr (some values)))
      (correctorGuideDerivative hJ s h eta z m (.inr (some values)) (s + h)) (Iic (s + h)) (s + h) :=
  hasDerivWithinAt_correctorGuide_of hJ s h eta z m (.inr (some values)) _ _
    (hasDerivWithinAt_coarseStoredEval_selected_final hJ s hh z m values)

/-- The other panel side is retained, without equating it to the selected right derivative. -/
theorem correctorGuide_coarse_left (i : Fin J) :
    let t := directCoarseEndpoint J s h i.succ
    HasDerivWithinAt (correctorGuide hJ s h eta z m (.inr (some values)))
      ((Real.exp (t - s) • m + values i ⟨J - 1, by omega⟩) -
        (eta * Real.exp (-eta * (t - s))) • (z - m)) (Iic t) t :=
  (coarseStored_left hJ s hh z m values i).sub
    (hasDerivAt_correctorGuideAdjustment s eta z m _).hasDerivWithinAt

/-- At startup, the left derivative has no interpolation correction. -/
theorem correctorGuide_coarse_startup_left :
    let t := s + directCoarseStartup J h
    HasDerivWithinAt (correctorGuide hJ s h eta z m (.inr (some values)))
      (Real.exp (t - s) • m - (eta * Real.exp (-eta * (t - s))) • (z - m)) (Iic t) t :=
  (coarseStored_startup_left hJ s hh z m values).sub
    (hasDerivAt_correctorGuideAdjustment s eta z m _).hasDerivWithinAt

end SqrtDiffusion.Algorithm.Execution
