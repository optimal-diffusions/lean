import SqrtDiffusion.CurrentUpper.SourceAugmentedCompletionLaw
import SqrtDiffusion.Legacy.Probability.TotalVariationContraction

/-! The common site tag does not increase a live endpoint TV loss. Terminal
padding contributes zero for every pair of endpoint families. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceAugmented
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

private theorem tv_eq_laws (P Q P' Q' : Measure (State (d:=d) (N:=N)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hP : P=P') (hQ : Q=Q') : totalVariationDistance P Q=totalVariationDistance P' Q':=by
  subst P'
  subst Q'
  rfl

theorem completion_live_tv_le (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (A B : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X)
    [∀ k,IsMarkovKernel (A k)] [∀ k,IsMarkovKernel (B k)]
    (v : State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c) (hv : v.1.1.val<N) :
    totalVariationDistance (completion c hab hN score hs A v) (completion c hab hN score hs B v)≤
      totalVariationDistance (A (sourceAugmentedLabels c score v).1 (sourceAugmentedLabels c score v).2)
        (B (sourceAugmentedLabels c score v).1 (sourceAugmentedLabels c score v).2) := by
  have law (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)] :
      completion c hab hN score hs Q v=
        (Q (sourceAugmentedLabels c score v).1 (sourceAugmentedLabels c score v).2).map
          (Prod.mk (nextSite v.1.1 (sourceAugmentedLabels c score v).1.2)):=by
    rw [completion_eq_paddedLookup,paddedCompletion_active _ _ hv,implementedLookup_apply]
    rfl
  exact (tv_eq_laws _ _ _ _ (law A) (law B)).trans_le
    (totalVariationDistance_map_le _ _ _ measurable_prodMk_left)

theorem completion_terminal_tv (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (A B : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X)
    [∀ k,IsMarkovKernel (A k)] [∀ k,IsMarkovKernel (B k)]
    (v : State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c) (hv : ¬v.1.1.val<N) :
    totalVariationDistance (completion c hab hN score hs A v) (completion c hab hN score hs B v)=0 := by
  exact (tv_eq_laws _ _ _ _ (completion_terminal c hab hN score hs A v hv)
    (completion_terminal c hab hN score hs B v hv)).trans (totalVariationDistance_self _)

end SqrtDiffusion.CurrentUpper.SourceAugmented
