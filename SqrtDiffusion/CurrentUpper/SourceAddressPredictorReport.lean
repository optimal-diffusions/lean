import SqrtDiffusion.CurrentUpper.SourceFinitePredictorFields
import SqrtDiffusion.CurrentUpper.SourceAugmentedRows

/-! Actual point and right-cell speed of the selected predictor are
measurable after dropping all unused arrays and the selector bank. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
variable {d N J : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceAddressPredictorReport (c : ProgramConfig) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (k : Addr N J) (l : SourceFiniteLabels d (c.Jp*c.m)) : (ℝ → X)×(ℝ → X):=
  let m:=squareMesh (c.stepAt N k.2) c.m c.Jp c.r hm hr
  let w:=squareWeights (c.stepAt N k.2) c.m c.Jp c.r hm hr
  let cells:=(c.Jp+1)*c.m
  let s:=uniformClock c.a c.b k.1
  let a:=c.eta*c.stepAt N k.2/c.Ca
  (sourceFinitePoint m w cells s a score l,sourceFiniteSpeed m w cells s a score l)

theorem measurable_sourceAddressPredictorReport (c : ProgramConfig) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (k : Addr N J) :
    Measurable (sourceAddressPredictorReport c hm hr score k):=
  measurable_sourceFinitePredictorReport _ _ _ _ _
    (fun j => continuous_iff_continuousAt.mpr fun x => ((squareBasis j).hasDerivAt x).continuousAt) score hs

theorem measurable_sourceIndexedPredictorReport (c : ProgramConfig) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun v : Addr N J × SourceFiniteLabels d (c.Jp*c.m) => sourceAddressPredictorReport c hm hr score v.1 v.2):=
  measurable_from_prod_countable_right (measurable_sourceAddressPredictorReport c hm hr score hs)

end SqrtDiffusion.CurrentUpper
