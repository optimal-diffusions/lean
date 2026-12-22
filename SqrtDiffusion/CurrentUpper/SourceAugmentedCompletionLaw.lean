import SqrtDiffusion.CurrentUpper.SourceAugmentedStep

/-! Completion depends only on the selected finite record. The unused bank
and candidate arrays may be dropped after the good decision is evaluated. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

namespace SourceAugmented

theorem completion_eq_paddedLookup (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)]
    (v : State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c) :
    completion c hab hN score hs Q v=
      paddedCompletion (implementedLookup Q) (v.1,sourceGridDraw c score v) := by
  classical
  by_cases hx : v.1.1.val<N
  · have hv : v∈Prod.fst ⁻¹' live (d:=d) (N:=N):=hx
    rw [completion,Kernel.piecewise_apply,ite_eq_left hv,paddedCompletion_active _ _ hx]
    unfold liveCompletion
    rw [Kernel.map_apply _ (taggedOutput_measurable c hab hN score hs),Kernel.prod_apply,Kernel.id_apply,
      Measure.dirac_prod,Measure.map_map (taggedOutput_measurable c hab hN score hs) measurable_prodMk_left]
    rw [implementedLookup_apply]
    rfl
  · rw [completion_terminal c hab hN score hs Q v hx,paddedCompletion_inactive _ _ hx]

end SourceAugmented
end SqrtDiffusion.CurrentUpper
