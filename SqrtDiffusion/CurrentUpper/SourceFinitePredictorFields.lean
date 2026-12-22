import SqrtDiffusion.CurrentUpper.SourceFiniteForce

/-! The reported predictor and its right-cell speed are measurable functions
of exactly the retained finite source data. No private corrector seed appears. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November
variable {d r NP : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceFinitePoint (m : NodalMesh r) (w : CellWeights m) (cells : ℕ) (s a : ℝ)
    (score : ℝ → X → X) (l : SourceFiniteLabels d NP) : ℝ → X:=
  sourceRightGlue m.time (causalPoint m w l.1 l.2.1
    (sourceFiniteNodalOracle m s a l.2.1 (SqrtDiffusion.Oracle.normalizedField score) l.2.2)) l.1 cells

def sourceFiniteSpeed (m : NodalMesh r) (w : CellWeights m) (cells : ℕ) (s a : ℝ)
    (score : ℝ → X → X) (l : SourceFiniteLabels d NP) : ℝ → X:=
  sourceRightGlue m.time (causalVelocity m w l.1 l.2.1
    (sourceFiniteNodalOracle m s a l.2.1 (SqrtDiffusion.Oracle.normalizedField score) l.2.2)) 0 cells

theorem measurable_sourceFinitePredictorFields (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (hw : ∀ j,Continuous (w.weight j))
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun p : SourceFiniteLabels d NP × ℝ => sourceFinitePoint m w cells s a score p.1 p.2) ∧
    Measurable (fun p : SourceFiniteLabels d NP × ℝ => sourceFiniteSpeed m w cells s a score p.1 p.2) := by
  let x : ReadyVisit d r (SourceFiniteLabels d NP):=sourceFiniteReady m w cells s a hw
  have hj:=measurable_computedCellFields x.mesh x.z x.cache (x.node score) x.mz x.mc (x.node_measurable score hs) x.weights x.mweight
  have hp:=measurable_rightGlue_label x.mesh.time
    (fun l => causalPoint x.mesh x.weights (x.z l) (x.cache l) (x.node score l)) x.z x.mz (fun i => (hj i).1) x.cells
  have hv:=measurable_rightGlue_label x.mesh.time
    (fun l => causalVelocity x.mesh x.weights (x.z l) (x.cache l) (x.node score l)) (fun _ => 0) measurable_const (fun i => (hj i).2) x.cells
  constructor
  · have he : (fun p : SourceFiniteLabels d NP × ℝ => sourceFinitePoint m w cells s a score p.1 p.2)=
        (fun p => rightGlue m.time (causalPoint m w p.1.1 p.1.2.1 (x.node score p.1)) p.1.1 cells p.2):=by
      funext p
      unfold sourceFinitePoint
      rw [sourceRightGlue_eq_native,sourceFiniteReady_node]
    rw [he]
    exact hp
  · have he : (fun p : SourceFiniteLabels d NP × ℝ => sourceFiniteSpeed m w cells s a score p.1 p.2)=
        (fun p => rightGlue m.time (causalVelocity m w p.1.1 p.1.2.1 (x.node score p.1)) 0 cells p.2):=by
      funext p
      unfold sourceFiniteSpeed
      rw [sourceRightGlue_eq_native,sourceFiniteReady_node]
    rw [he]
    exact hv

theorem measurable_sourceFinitePredictorReport (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (hw : ∀ j,Continuous (w.weight j))
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun l : SourceFiniteLabels d NP =>
      (sourceFinitePoint m w cells s a score l,sourceFiniteSpeed m w cells s a score l)) := by
  have hm:=measurable_sourceFinitePredictorFields (NP:=NP) m w cells s a hw score hs
  exact (Measurable.of_eval fun t => hm.1.comp measurable_prodMk_right).prodMk
    (Measurable.of_eval fun t => hm.2.comp measurable_prodMk_right)

end SqrtDiffusion.CurrentUpper
