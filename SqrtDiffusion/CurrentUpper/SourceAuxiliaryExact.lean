import SqrtDiffusion.CurrentUpper.SourceAuxiliaryKernel

/-! The measurable auxiliary kernel specializes to the actual conditional
reverse transition for an exact score on the original time panel. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Corrector.November SqrtDiffusion.NovemberGridPadding.SinglePath
variable {L : Type*} [MeasurableSpace L] {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceAuxiliaryKernel_exact (prior : Measure X) [IsProbabilityMeasure prior]
    {D s eta R h : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0<eta) (hh : 0≤h) (force : L → ℝ → X) (score : ℝ → X → X) (start : L → X)
    (K : Kernel L X)
    (hIdent : ∀ l,∀ (ν : Measure (Unit×VectorPath s (s+h) (Fin d)))
      (B Z : Unit×VectorPath s (s+h) (Fin d) → VectorPath 0 h (Fin d)),
      IsWeakAdditiveSolution hh eta (start l) (sourceAuxiliaryDrift prior s eta R force score l)
        (localExactFiltration s h hh) ν B Z → K l=ν.map (fun omega => Z omega ⟨h,hh,le_rfl⟩))
    (hExact : ∀ t : Icc (0:ℝ) h,∀ y,SqrtDiffusion.Oracle.normalizedField score (s+t) y=Channel.posteriorMean prior (s+t) y)
    (l : L) :
    K l=reverseTransitionKernel (a:=s) (b:=s+h) prior hD hm heta.le (le_add_of_nonneg_right hh) (start l) := by
  have htrue:=localExactState_isWeak (s:=s) prior hD hm heta.le hh (start l)
  have he : ∀ t : Icc (0:ℝ) h,∀ y,
      reverseDrift prior eta (s+t) y=sourceAuxiliaryDrift prior s eta R force score l t y:=by
    intro t y
    simp only [sourceAuxiliaryDrift,clippingExtraDrift,clipField,scoreResidual,hExact t y,sub_self,add_zero]
  have hw:=htrue.congr_on_interval he
  have hEnd:=localExactState_endpoint (s:=s) prior hD hm heta.le hh (start l)
  rw [Measure.map_map (continuous_eval_const (⟨h,hh,le_rfl⟩ : Icc (0:ℝ) h)).measurable htrue.measurable] at hEnd
  exact (hIdent l _ _ _ hw).trans hEnd

end SqrtDiffusion.CurrentUpper
