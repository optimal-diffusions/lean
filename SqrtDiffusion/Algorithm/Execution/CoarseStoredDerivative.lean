import SqrtDiffusion.Algorithm.Execution.CoarseStoredCurve

/-! # Pure stored panel derivatives, retaining the distinct sides of joins -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
variable (z m : EuclideanSpace ℝ ι) (values : CoarseArray J ι)

def coarseStoredPanelDerivative (i : Fin J) (u : ℝ) : E :=
  Real.exp (u - s) • m + lobattoInterpolate hJ
    (directCoarseEndpoint J s h i.castSucc) (directCoarseEndpoint J s h i.succ) (values i) u

include hh

theorem coarseStored_hasDerivWithin_panel (i : Fin J) {u : ℝ}
    (hu : u ∈ directCoarsePanel J s h i) :
    HasDerivWithinAt (coarseStoredEval hJ s h z m (some values))
      (coarseStoredPanelDerivative hJ s (h := h) m values i u) (directCoarsePanel J s h i) u :=
  (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt.add
    (hasDerivWithinAt_directCoarseNodalIntegral hJ s hh values i hu)

theorem coarseStored_hasDerivAt_panel (i : Fin J) {u : ℝ}
    (hu : u ∈ directCoarsePanelInterior J s h i) :
    HasDerivAt (coarseStoredEval hJ s h z m (some values))
      (coarseStoredPanelDerivative hJ s (h := h) m values i u) u :=
  (hasDerivAt_directEulerCurve s z m u).add
    (hasDerivAt_directCoarseNodalIntegral hJ s hh values i hu)

theorem coarseStored_right (i : Fin J) :
    let t := directCoarseEndpoint J s h i.castSucc
    HasDerivWithinAt (coarseStoredEval hJ s h z m (some values))
      (Real.exp (t - s) • m + values i ⟨0, by omega⟩) (Ici t) t :=
  (hasDerivAt_directEulerCurve s z m _).hasDerivWithinAt.add
    (hasDerivWithinAt_directCoarseNodalIntegral_right hJ s hh values i)

theorem coarseStored_left (i : Fin J) :
    let t := directCoarseEndpoint J s h i.succ
    HasDerivWithinAt (coarseStoredEval hJ s h z m (some values))
      (Real.exp (t - s) • m + values i ⟨J - 1, by omega⟩) (Iic t) t :=
  (hasDerivAt_directEulerCurve s z m _).hasDerivWithinAt.add
    (hasDerivWithinAt_directCoarseNodalIntegral_left hJ s hh values i)

theorem coarseStored_oneSided_join (i j : Fin J) (hij : j.val = i.val + 1) :
    let t := directCoarseEndpoint J s h i.succ
    HasDerivWithinAt (coarseStoredEval hJ s h z m (some values))
      (Real.exp (t - s) • m + values i ⟨J - 1, by omega⟩) (Iic t) t ∧
    HasDerivWithinAt (coarseStoredEval hJ s h z m (some values))
      (Real.exp (t - s) • m + values j ⟨0, by omega⟩) (Ici t) t := by
  constructor
  · exact coarseStored_left hJ s hh z m values i
  · rw [directCoarsePanel_shared_endpoint J s h hij]
    exact coarseStored_right hJ s hh z m values j

theorem coarseStored_startup_left :
    let t := s + directCoarseStartup J h
    HasDerivWithinAt (coarseStoredEval hJ s h z m (some values))
      (Real.exp (t - s) • m) (Iic t) t := by
  have ht := (hasDerivAt_directEulerCurve s z m _).hasDerivWithinAt.add
    (hasDerivWithinAt_directCoarseNodalIntegral_startup_left hJ s hh values)
  convert ht using 1
  · funext u; rfl
  · simp

end SqrtDiffusion.Algorithm.Execution
