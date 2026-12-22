import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
open MeasureTheory
namespace DiffusionLower.CurrentManuscript

theorem occupation_integral_sharp_drift {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y J E Tilt Hs : Ω → ℝ) (η rate : ℝ)
    (iY : Integrable Y P) (iJ : Integrable J P) (iE : Integrable E P)
    (iTilt : Integrable Tilt P) (iHs : Integrable Hs P)
    (hRow : ∀ᵐp∂P,Y p≤-(1-η)*J p+(1/8-η)*E p+63*Tilt p+(rate^2/2)*Hs p) :
    (∫p,Y p ∂P)≤-(1-η)*(∫p,J p ∂P)+(1/8-η)*(∫p,E p ∂P)+
      63*(∫p,Tilt p ∂P)+(rate^2/2)*(∫p,Hs p ∂P) := by
  have h1 := (iJ.const_mul (-(1-η))).add (iE.const_mul (1/8-η))
  have h2 := h1.add (iTilt.const_mul 63)
  have h3 := h2.add (iHs.const_mul (rate^2/2))
  have hh := integral_mono_ae iY h3 hRow
  change (∫p,Y p ∂P)≤∫p,((-(1-η)*J p+(1/8-η)*E p)+63*Tilt p)+(rate^2/2)*Hs p ∂P at hh
  rw [integral_add (f:=fun p => (-(1-η)*J p+(1/8-η)*E p)+63*Tilt p)
      (g:=fun p => (rate^2/2)*Hs p) h2 (iHs.const_mul _),
    integral_add (f:=fun p => -(1-η)*J p+(1/8-η)*E p) (g:=fun p => 63*Tilt p) h1 (iTilt.const_mul _),
    integral_add (iJ.const_mul _) (iE.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul] at hh
  exact hh

end DiffusionLower.CurrentManuscript
