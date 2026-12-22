import SqrtDiffusion.CurrentUpper.SourceAugmentedRows

/-! Explicit probability-law views of the actual finite source endpoint
kernel, avoiding any inference from unfolded installed parameter tables. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
variable {d N J : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceFiniteAddressKernel_markov (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) (k : Addr N J) :
    IsMarkovKernel (sourceFiniteAddressKernel c hab hN hm hr score hs k):=by
  unfold sourceFiniteAddressKernel
  infer_instance

def sourceFiniteAddressProbability (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) (k : Addr N J) (l : SourceFiniteLabels d (c.Jp*c.m)) : ProbabilityMeasure X:=
  ⟨sourceFiniteAddressKernel c hab hN hm hr score hs k l,inferInstance⟩

@[simp] theorem sourceFiniteAddressProbability_coe (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X)
    (hs : Measurable (Function.uncurry score)) (k : Addr N J) (l : SourceFiniteLabels d (c.Jp*c.m)) :
    (sourceFiniteAddressProbability c hab hN hm hr score hs k l : Measure X)=sourceFiniteAddressKernel c hab hN hm hr score hs k l:=rfl

end SqrtDiffusion.CurrentUpper
