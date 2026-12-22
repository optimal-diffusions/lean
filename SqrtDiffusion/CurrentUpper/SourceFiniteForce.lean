import SqrtDiffusion.CurrentUpper.SourceFiniteCorrector

/-! The finite retained data determine the literal source force measurably
at every time. This is the same force used by the native physical visit. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
variable {d r NP : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceFiniteReady_node (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (hw : ∀ j,Continuous (w.weight j)) (score : ℝ → X → X) (l : SourceFiniteLabels d NP) :
    (sourceFiniteReady m w cells s a hw).node score l=
      sourceFiniteNodalOracle m s a l.2.1 (SqrtDiffusion.Oracle.normalizedField score) l.2.2 :=
  sourceNativeNode_run m s a l.2.1 (sourceFiniteNoise l.2.2) score

def sourceFiniteForce (m : NodalMesh r) (w : CellWeights m) (cells : ℕ) (s a eta : ℝ)
    (score : ℝ → X → X) (l : SourceFiniteLabels d NP) : ℝ → X:=
  boundedGuideForce eta l.2.1 (sourceRightGlue m.time
    (causalVelocity m w l.1 l.2.1 (sourceFiniteNodalOracle m s a l.2.1
      (SqrtDiffusion.Oracle.normalizedField score) l.2.2)) 0 cells)

theorem sourceFiniteForce_eq_computed (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a eta : ℝ) (hw : ∀ j,Continuous (w.weight j)) (score : ℝ → X → X) (l : SourceFiniteLabels d NP) :
    sourceFiniteForce m w cells s a eta score l=
      computedGuideForceRight m w l.1 l.2.1 ((sourceFiniteReady m w cells s a hw).node score l) cells eta := by
  rw [sourceFiniteReady_node]
  unfold sourceFiniteForce boundedGuideForce computedGuideForceRight
  rw [sourceRightGlue_eq_native]

theorem measurable_sourceFiniteForce (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a eta : ℝ) (hw : ∀ j,Continuous (w.weight j))
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun p : SourceFiniteLabels d NP × ℝ => sourceFiniteForce m w cells s a eta score p.1 p.2) := by
  have he : (fun p : SourceFiniteLabels d NP × ℝ => sourceFiniteForce m w cells s a eta score p.1 p.2)=
      (fun p => computedGuideForceRight m w p.1.1 p.1.2.1
        ((sourceFiniteReady m w cells s a hw).node score p.1) cells eta p.2):=by
    funext p
    exact congrFun (sourceFiniteForce_eq_computed m w cells s a eta hw score p.1) p.2
  rw [he]
  exact (sourceFiniteReady m w cells s a hw).forceRight_measurable score hs eta

end SqrtDiffusion.CurrentUpper
