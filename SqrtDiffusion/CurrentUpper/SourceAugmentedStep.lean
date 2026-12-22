import SqrtDiffusion.CurrentUpper.SourceAugmentedRows

/-! One common augmented decision and one endpoint-kernel argument give
the sampler, auxiliary and exact comparison rows with identical padding. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

namespace SourceAugmented
variable (c : ProgramConfig)
abbrev Raw:=SourceAugmentedNoise d J q (c.Jp*c.m)
abbrev State:=SqrtDiffusion.NovemberGridPadding.State N X

def live : Set (State (d:=d) (N:=N)):={x | x.1.val<N}
theorem live_measurable : MeasurableSet (live (d:=d) (N:=N)):=
  (MeasurableSet.of_discrete : MeasurableSet {s : Site N | s.val<N}).preimage measurable_fst

def decision : Kernel (State (d:=d) (N:=N)) (Raw (d:=d) (J:=J) (q:=q) c):=
  Kernel.piecewise live_measurable
    (Kernel.const _ (sourceAugmentedNoiseLaw d J q (c.Jp*c.m)))
    (Kernel.deterministic (fun _ => 0) measurable_const)
instance : IsMarkovKernel (decision (d:=d) (N:=N) (J:=J) (q:=q) c):=by unfold decision; infer_instance

def indexed (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) :
    Kernel (Addr N J × SourceFiniteLabels d (c.Jp*c.m)) X where
  toFun v:=Q v.1 v.2
  measurable':=measurable_from_prod_countable_right fun k => (Q k).measurable
instance (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)] :
    IsMarkovKernel (indexed c Q):=⟨fun v => inferInstanceAs (IsProbabilityMeasure (Q v.1 v.2))⟩

def endpoint (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) :
    Kernel (State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c) X:=
  (indexed c Q).comap (sourceAugmentedLabels c score) (measurable_sourceAugmentedLabels c hab hN score hs)
instance (hab : c.a<c.b) (hN : 0<N) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)] :
    IsMarkovKernel (endpoint (q:=q) c hab hN score hs Q):=by unfold endpoint; infer_instance

def taggedOutput (score : ℝ → X → X)
    (v : (State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c) × X) : State (d:=d) (N:=N):=
  (nextSite v.1.1.1 (c.nativeSelector (N:=N) (J:=J) (q:=q) score (v.1.1,v.1.2.1)),v.2)

theorem taggedOutput_measurable (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (taggedOutput (N:=N) (J:=J) (q:=q) c score):=by
  have hj : Measurable (fun v : (State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c) × X =>
      c.nativeSelector (N:=N) (J:=J) (q:=q) score (v.1.1,v.1.2.1)):=
    (c.nativeSelector_measurable hab hN score hs).comp (measurable_fst.fst.prodMk measurable_fst.snd.fst)
  exact ((measurable_of_countable (fun p : Site N × Level J => nextSite p.1 p.2)).comp
    (measurable_fst.fst.fst.prodMk hj)).prodMk measurable_snd

def liveCompletion (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) :
    Kernel (State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c) (State (d:=d) (N:=N)):=
  ((Kernel.id : Kernel (State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c)
    (State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c)) ×ₖ endpoint c hab hN score hs Q).map
      (taggedOutput c score)
instance (hab : c.a<c.b) (hN : 0<N) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)] :
    IsMarkovKernel (liveCompletion (q:=q) c hab hN score hs Q):=
  Kernel.IsMarkovKernel.map _ (taggedOutput_measurable c hab hN score hs)

def completion (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) :
    Kernel (State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c) (State (d:=d) (N:=N)):=
  Kernel.piecewise (live_measurable.preimage measurable_fst)
    (liveCompletion c hab hN score hs Q) (Kernel.deterministic Prod.fst measurable_fst)
instance (hab : c.a<c.b) (hN : 0<N) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀ k,IsMarkovKernel (Q k)] :
    IsMarkovKernel (completion (q:=q) c hab hN score hs Q):=by unfold completion; infer_instance

theorem completion_terminal (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X)
    (v : State (d:=d) (N:=N) × Raw (d:=d) (J:=J) (q:=q) c) (hv : ¬v.1.1.val<N) :
    completion c hab hN score hs Q v=Measure.dirac v.1:=by
  simp only [completion,Kernel.piecewise_apply,mem_preimage,live,mem_ofPred_eq,hv,ite_false,Kernel.deterministic_apply]

end SourceAugmented
end SqrtDiffusion.CurrentUpper
