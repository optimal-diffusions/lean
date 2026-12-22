import SqrtDiffusion.CurrentUpper.SourceFiniteAuxiliary
import SqrtDiffusion.CurrentUpper.SourceAugmentedStep

/-! One total auxiliary endpoint family is fixed at all discrete source
addresses before any history law or good decision is selected. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
variable {d N J : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceAddressForce (c : ProgramConfig) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (k : Addr N J) : SourceFiniteLabels d (c.Jp*c.m) → ℝ → X:=
  sourceFiniteForce (squareMesh (c.stepAt N k.2) c.m c.Jp c.r hm hr)
    (squareWeights (c.stepAt N k.2) c.m c.Jp c.r hm hr) ((c.Jp+1)*c.m)
    (uniformClock c.a c.b k.1) (c.eta*c.stepAt N k.2/c.Ca) c.eta score

def sourceAddressAuxiliaryDrift (prior : Measure X) [IsProbabilityMeasure prior]
    (c : ProgramConfig) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (k : Addr N J) : SourceFiniteLabels d (c.Jp*c.m) → ℝ → X → X:=
  sourceAuxiliaryDrift prior (uniformClock c.a c.b k.1) c.eta
    ((sourceProgramConfig c).localRadius (c.stepAt N k.2)) (sourceAddressForce c hm hr score k) score

set_option maxHeartbeats 800000 in
theorem exists_sourceAuxiliaryFamily (prior : Measure X) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (heta : 0<c.eta) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    ∃ K : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X,
      (∀ k,IsMarkovKernel (K k)) ∧
      ∀ k,let s:=uniformClock c.a c.b k.1
        let h:=c.stepAt N k.2
        let hh:=(c.stepAt_pos hab hN k.2).le
        ∀ l,∀ (ν : Measure (Unit×VectorPath s (s+h) (Fin d)))
          (B Z : Unit×VectorPath s (s+h) (Fin d) → VectorPath 0 h (Fin d)),
          IsWeakAdditiveSolution hh c.eta l.1 (sourceAddressAuxiliaryDrift prior c hm hr score k l)
            (localExactFiltration s h hh) ν B Z →
          K k l=ν.map (fun omega => Z omega ⟨h,hh,le_rfl⟩) := by
  classical
  have hExists (k : Addr N J):=exists_sourceFiniteAuxiliary (NP:=c.Jp*c.m) prior hD hmom
    (squareMesh (c.stepAt N k.2) c.m c.Jp c.r hm hr)
    (squareWeights (c.stepAt N k.2) c.m c.Jp c.r hm hr) ((c.Jp+1)*c.m)
    (uniformClock c.a c.b k.1) (c.eta*c.stepAt N k.2/c.Ca) c.eta
    ((sourceProgramConfig c).localRadius (c.stepAt N k.2)) (c.stepAt N k.2) heta
    (c.stepAt_pos hab hN k.2).le (by rw [sourceProgramConfig_localRadius]; positivity)
    (fun j => continuous_iff_continuousAt.mpr fun x => ((squareBasis j).hasDerivAt x).continuousAt)
    score hs
  choose K hK hLaw using hExists
  exact ⟨K,hK,hLaw⟩

end SqrtDiffusion.CurrentUpper
