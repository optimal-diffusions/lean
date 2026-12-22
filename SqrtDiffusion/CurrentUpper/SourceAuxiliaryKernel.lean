import SqrtDiffusion.CurrentUpper.SourceAuxiliaryDrift
import SqrtDiffusion.CurrentMatching.Auxiliary.EndpointKernel

/-! The source auxiliary endpoints form one total Markov kernel, identified
with every original weak solution at every retained label. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {L : Type*} [MeasurableSpace L] {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem exists_sourceAuxiliaryKernel (prior : Measure X) [IsProbabilityMeasure prior]
    {D s eta R h : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0<eta) (hh : 0≤h) (hR : 0≤R) (force : L → ℝ → X)
    (hf : Measurable (fun p : L×Icc (0:ℝ) h => force p.1 p.2))
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (start : L → X) (hx : Measurable start) :
    ∃ K : Kernel L X,IsMarkovKernel K ∧
      ∀ l,∀ (ν : Measure (Unit×VectorPath s (s+h) (Fin d)))
        (B Z : Unit×VectorPath s (s+h) (Fin d) → VectorPath 0 h (Fin d)),
        IsWeakAdditiveSolution hh eta (start l) (sourceAuxiliaryDrift prior s eta R force score l)
          (localExactFiltration s h hh) ν B Z →
        K l=ν.map (fun omega => Z omega ⟨h,hh,le_rfl⟩) := by
  apply CurrentMatching.Auxiliary.exists_endpointKernel hh heta
    (sourceAuxiliaryDrift prior s eta R force score) start
    (measurable_sourceAuxiliaryDrift prior hm s eta R h force hf score hs) hx
    (sourceAuxiliaryDrift_uniform_balls prior hm s eta R h hR force score)
    (fun _ => localExactFiltration s h hh)
  intro l
  obtain ⟨ν,B,hsol⟩:=sourceAuxiliaryDrift_weak_exists prior hD hm heta hh hR force hf score hs start l
  exact ⟨ν,B,localExactState prior hD hm heta.le hh (start l),hsol⟩

end SqrtDiffusion.CurrentUpper
