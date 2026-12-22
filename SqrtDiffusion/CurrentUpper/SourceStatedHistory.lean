import SqrtDiffusion.CurrentUpper.SourceAugmentedHistory
import SqrtDiffusion.CurrentUpper.SourceStatedDecision
import SqrtDiffusion.CurrentUpper.RetainedStatedHistory
import SqrtDiffusion.Probability.HellingerContraction

/-! The stated source history is a measurable projection of the augmented
history: initial state, then selected level/cache/covariance statistic,
predictor and right-cell speed, and the actual new endpoint. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceStatedHistory (c : ProgramConfig) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (n : ℕ) : SourceFullHistory c d N J q →
      State N X × (Fin n → SourceStatedDecision d J × State N X):=
  retainedStatedProjection (sourceStatedDecision c hm hr score) n

theorem measurable_sourceStatedHistory (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (n : ℕ) :
    Measurable (sourceStatedHistory (N:=N) (J:=J) (q:=q) c hm hr score n):=
  measurable_retainedStatedProjection _ (measurable_sourceStatedDecision c hab hN hm hr score hs) n

theorem sourceStatedHistory_hellinger_le (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (n : ℕ)
    (P Q : Measure (SourceFullHistory c d N J q)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    squaredHellinger (P.map (sourceStatedHistory c hm hr score n))
      (Q.map (sourceStatedHistory c hm hr score n))≤squaredHellinger P Q:=
  squaredHellinger_map_le P Q _ (measurable_sourceStatedHistory c hab hN hm hr score hs n)

end SqrtDiffusion.CurrentUpper
