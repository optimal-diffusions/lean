import Mathlib.MeasureTheory.Integral.Prod

/-! Time averaging of the actual nonnegative Fisher inequality also supplies energy integrability. -/
noncomputable section
open MeasureTheory Real
namespace DiffusionLower.CurrentManuscript

theorem occupation_integrated_fisher {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (T : Measure ℝ) [SFinite T]
    (E J B : ℝ → Ω → ℝ) (mE : Measurable (Function.uncurry E))
    (hE : ∀u ω,0≤E u ω)
    (iErow : ∀ᵐu∂T,Integrable (E u) P)
    (iJ : Integrable (Function.uncurry J) (T.prod P))
    (iB : Integrable (Function.uncurry B) (T.prod P))
    (hRow : ∀ᵐu∂T,(∫ω,E u ω ∂P)/2-(∫ω,B u ω ∂P)/8≤∫ω,J u ω ∂P) :
    Integrable (Function.uncurry E) (T.prod P) ∧
      (∫p,Function.uncurry E p ∂T.prod P)/2-(∫p,Function.uncurry B p ∂T.prod P)/8≤
        ∫p,Function.uncurry J p ∂T.prod P := by
  have iJR : Integrable (fun u => ∫ω,J u ω ∂P) T := iJ.integral_prod_left
  have iBR : Integrable (fun u => ∫ω,B u ω ∂P) T := iB.integral_prod_left
  have hNorm u : (∫ω,‖E u ω‖ ∂P)=∫ω,E u ω ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => Real.norm_of_nonneg (hE u ω))
  have hOuter : Integrable (fun u => ∫ω,‖E u ω‖ ∂P) T := by
    apply ((iJR.abs.const_mul 2).add (iBR.abs.div_const 4)).mono'
      mE.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hRow] with u hu
    change ‖∫ω,‖E u ω‖ ∂P‖≤2*|∫ω,J u ω ∂P|+|∫ω,B u ω ∂P|/4
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),hNorm]
    linarith only [hu,le_abs_self (∫ω,J u ω ∂P),le_abs_self (∫ω,B u ω ∂P)]
  have iE : Integrable (Function.uncurry E) (T.prod P) :=
    (integrable_prod_iff mE.aestronglyMeasurable).2 ⟨iErow,hOuter⟩
  have iER : Integrable (fun u => ∫ω,E u ω ∂P) T := iE.integral_prod_left
  have hh := integral_mono_ae ((iER.div_const 2).sub (iBR.div_const 8)) iJR hRow
  change (∫u,((∫ω,E u ω ∂P)/2-(∫ω,B u ω ∂P)/8) ∂T)≤∫u,(∫ω,J u ω ∂P) ∂T at hh
  rw [integral_sub (f:=fun u => (∫ω,E u ω ∂P)/2) (g:=fun u => (∫ω,B u ω ∂P)/8)
    (iER.div_const 2) (iBR.div_const 8)] at hh
  rw [integral_div,integral_div] at hh
  have hEI : (∫u,(∫ω,E u ω ∂P) ∂T)=∫p,Function.uncurry E p ∂T.prod P :=
    (integral_prod _ iE).symm
  have hJI : (∫u,(∫ω,J u ω ∂P) ∂T)=∫p,Function.uncurry J p ∂T.prod P :=
    (integral_prod _ iJ).symm
  have hBI : (∫u,(∫ω,B u ω ∂P) ∂T)=∫p,Function.uncurry B p ∂T.prod P :=
    (integral_prod _ iB).symm
  rw [hEI,hJI,hBI] at hh
  exact ⟨iE,hh⟩

end DiffusionLower.CurrentManuscript
