import SqrtDiffusion.CurrentUpper.SourceAuxiliaryKernel
import SqrtDiffusion.CurrentUpper.SourceFiniteForce

/-! The auxiliary law is a total measurable family on exactly the finite
predictor labels used by the source corrector, before any good-site test. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d r NP : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem exists_sourceFiniteAuxiliary (prior : Measure X) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (m : NodalMesh r) (w : CellWeights m) (cells : ℕ) (s a eta R H : ℝ)
    (heta : 0<eta) (hH : 0≤H) (hR : 0≤R) (hw : ∀ j,Continuous (w.weight j))
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    ∃ K : Kernel (SourceFiniteLabels d NP) X,IsMarkovKernel K ∧
      ∀ l,∀ (ν : Measure (Unit×VectorPath s (s+H) (Fin d)))
        (B Z : Unit×VectorPath s (s+H) (Fin d) → VectorPath 0 H (Fin d)),
        IsWeakAdditiveSolution hH eta l.1
          (sourceAuxiliaryDrift prior s eta R (sourceFiniteForce m w cells s a eta score) score l)
          (localExactFiltration s H hH) ν B Z →
        K l=ν.map (fun omega => Z omega ⟨H,hH,le_rfl⟩) := by
  have hinc : Measurable (fun p : SourceFiniteLabels d NP × Icc (0:ℝ) H => (p.1,(p.2:ℝ))):=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hraw:= (measurable_sourceFiniteForce (NP:=NP) m w cells s a eta hw score hs).comp hinc
  exact exists_sourceAuxiliaryKernel prior hD hm heta hH hR (sourceFiniteForce m w cells s a eta score)
    hraw score hs Prod.fst measurable_fst

end SqrtDiffusion.CurrentUpper
