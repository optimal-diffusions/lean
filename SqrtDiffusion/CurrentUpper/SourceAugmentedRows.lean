import SqrtDiffusion.CurrentUpper.SourceFiniteCorrector
import SqrtDiffusion.CurrentUpper.SourceProgramConfig

/-! Common augmented decisions retain the selector bank and every finite
candidate predictor array. Completion selects one array and keeps its physical
corrector seed private. Terminal completion is deterministic padding. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Predictor.NovemberCausal
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
abbrev SourceAugmentedNoise (d J q NP : ℕ):=(Fin q → EuclideanSpace ℝ (Fin d)) × SourceGridNoise d J NP

def sourceAugmentedNoiseLaw (d J q NP : ℕ) : Measure (SourceAugmentedNoise d J q NP):=
  (probeLaw (ι:=Fin d) q).prod (sourceGridNoiseLaw d J NP)
instance (d J q NP : ℕ) : IsProbabilityMeasure (sourceAugmentedNoiseLaw d J q NP):=by
  unfold sourceAugmentedNoiseLaw
  infer_instance

def sourceFiniteAddressKernel (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (k : Addr N J) :
    Kernel (SourceFiniteLabels d (c.Jp*c.m)) X:=
  sourceFiniteCorrectorKernel (squareMesh (c.stepAt N k.2) c.m c.Jp c.r hm hr)
    (squareWeights (c.stepAt N k.2) c.m c.Jp c.r hm hr) ((c.Jp+1)*c.m)
    (uniformClock c.a c.b k.1) (c.eta*c.stepAt N k.2/c.Ca) c.eta
    ((sourceProgramConfig c).localRadius (c.stepAt N k.2)) (c.stepAt N k.2)
    (c.stepAt_pos hab hN k.2).le (fun j => continuous_iff_continuousAt.mpr fun x =>
      ((squareBasis j).hasDerivAt x).continuousAt) c.order score hs

instance (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (k : Addr N J) :
    IsMarkovKernel (sourceFiniteAddressKernel c hab hN hm hr score hs k):=by
  unfold sourceFiniteAddressKernel
  infer_instance

def sourceIndexedEndpoint (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Kernel (Addr N J × SourceFiniteLabels d (c.Jp*c.m)) X where
  toFun v:=sourceFiniteAddressKernel c hab hN hm hr score hs v.1 v.2
  measurable':=measurable_from_prod_countable_right fun k =>
    (sourceFiniteAddressKernel c hab hN hm hr score hs k).measurable

instance (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    IsMarkovKernel (sourceIndexedEndpoint (J:=J) c hab hN hm hr score hs):=by
  constructor
  intro v
  change IsProbabilityMeasure (sourceFiniteAddressKernel c hab hN hm hr score hs v.1 v.2)
  infer_instance

def sourceAugmentedLabels (c : ProgramConfig) (score : ℝ → X → X)
    (v : State N X × SourceAugmentedNoise d J q (c.Jp*c.m)) :
    Addr N J × SourceFiniteLabels d (c.Jp*c.m):=
  let j:=c.nativeSelector (N:=N) (J:=J) (q:=q) score (v.1,v.2.1)
  ((v.1.1,j),v.1.2,SqrtDiffusion.Oracle.normalizedField score (uniformClock c.a c.b v.1.1) v.1.2,v.2.2 j)

theorem measurable_sourceAugmentedLabels (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Measurable (sourceAugmentedLabels (N:=N) (J:=J) (q:=q) c score):=by
  have hj : Measurable (fun v : State N X × SourceAugmentedNoise d J q (c.Jp*c.m) =>
      c.nativeSelector (N:=N) (J:=J) (q:=q) score (v.1,v.2.1)):=
    (c.nativeSelector_measurable hab hN score hs).comp (measurable_fst.prodMk measurable_snd.fst)
  have heval : Measurable (fun v : Level J × SourceGridNoise d J (c.Jp*c.m) => v.2 v.1):=
    measurable_from_prod_countable_right fun _ => measurable_pi_apply _
  have ht : Measurable (fun v : State N X × SourceAugmentedNoise d J q (c.Jp*c.m) =>
      uniformClock c.a c.b v.1.1):=
    (measurable_of_countable (uniformClock (N:=N) c.a c.b)).comp measurable_fst.fst
  have hc:= (SqrtDiffusion.Oracle.measurable_normalizedField hs).comp (ht.prodMk measurable_fst.snd)
  exact (measurable_fst.fst.prodMk hj).prodMk (measurable_fst.snd.prodMk
    (hc.prodMk (heval.comp (hj.prodMk measurable_snd.snd))))

def sourceAugmentedLiveEndpoint (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    Kernel (State N X × SourceAugmentedNoise d J q (c.Jp*c.m)) X:=
  (sourceIndexedEndpoint c hab hN hm hr score hs).comap (sourceAugmentedLabels c score)
    (measurable_sourceAugmentedLabels c hab hN score hs)

instance (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    IsMarkovKernel (sourceAugmentedLiveEndpoint (J:=J) (q:=q) c hab hN hm hr score hs):=by
  unfold sourceAugmentedLiveEndpoint
  infer_instance

@[simp] theorem sourceAugmentedLiveEndpoint_apply (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (v : State N X × SourceAugmentedNoise d J q (c.Jp*c.m)) :
    sourceAugmentedLiveEndpoint c hab hN hm hr score hs v=
      sourceFiniteAddressKernel c hab hN hm hr score hs (sourceAugmentedLabels c score v).1
        (sourceAugmentedLabels c score v).2:=rfl

end SqrtDiffusion.CurrentUpper
