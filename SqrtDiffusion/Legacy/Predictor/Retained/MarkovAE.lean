import SqrtDiffusion.Legacy.Predictor.Retained.MarkovPanelBound
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Closed-panel polynomial bounds from genuine restricted-Lebesgue AE bounds. -/
noncomputable section
open Set MeasureTheory
namespace SqrtDiffusion.Predictor
variable {E : Type*} [NormedAddCommGroup E]

/-- Positive panel length is essential: AE bounds on a singleton carry no value information. -/
theorem norm_le_on_Icc_of_ae_bound {a b M : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b))
    (hbound : ∀ᵐ x ∂volume.restrict (Icc a b), ‖f x‖ ≤ M) :
    ∀ x ∈ Icc a b, ‖f x‖ ≤ M := by
  have hmax : (fun x => max (‖f x‖ - M) 0) =ᵐ[volume.restrict (Icc a b)] fun _ => 0 :=
    hbound.mono (fun _ hx => max_eq_right (sub_nonpos.mpr hx))
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hmax
    (continuous_max.comp_continuousOn ((hf.norm.sub continuousOn_const).prodMk continuousOn_const)) continuousOn_const
  intro x hx
  have hzero := heq hx
  have hle : ‖f x‖ - M ≤ 0 := (le_max_left _ _).trans hzero.le
  linarith

variable [NormedSpace ℝ E]

/-- The source's AE polynomial bound suffices for the closed-panel Markov estimate. -/
theorem norm_retainedLobattoDeriv_le_of_ae_bound {N : ℕ} (hN : 0 < N)
    {a b M u : ℝ} (hab : a < b) (hu : u ∈ Icc a b) (v : Fin (N+1) → E)
    (hpanel : ∀ᵐ x ∂volume.restrict (Icc a b),
      ‖lobattoInterpolate (by omega : 2 ≤ N+1) a b v x‖ ≤ M) :
    ‖retainedLobattoDeriv hN a b v u‖ ≤
      4 * Real.exp 1 * (((N : ℝ)+1)*((N : ℝ)+2))/(b-a)*M := by
  have hc : Continuous (lobattoInterpolate (by omega : 2 ≤ N+1) a b v) :=
    continuous_iff_continuousAt.mpr (fun x => (retained_hasDerivAt_lobattoInterpolate hN a b v x).continuousAt)
  exact norm_retainedLobattoDeriv_le_of_interpolant_bound hN hab hu v
    (norm_le_on_Icc_of_ae_bound hab hc.continuousOn hpanel)

end SqrtDiffusion.Predictor
