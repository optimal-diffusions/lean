import SqrtDiffusion.CurrentUpper.ParametrixGuide
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A bounded Borel representative of the actual derivative of an absolutely
continuous source curve. Its primitive agrees at every closed-panel point. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Algorithm
open SqrtDiffusion.Simulation.OneCoin

/-- Almost-everywhere boundedness is sufficient; no derivative value at an
endpoint or exceptional time is imposed on the source curve. -/
theorem exists_bounded_guide_derivative {d : ℕ} {h M : ℝ} (hh : 0≤h) (hM : 0≤M)
    (curve : ℝ → E d) (hAC : AbsolutelyContinuousOnInterval curve 0 h)
    (hb : ∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → ‖intervalACDerivative h curve t‖≤M) :
    ∃ v : ℝ → E d, Measurable v ∧ Integrable v volume ∧
      (∀ t,‖v t‖≤M) ∧ v=ᵐ[volume] intervalACDerivative h curve ∧
      (∀ t∈Icc (0:ℝ) h,curve t=curve 0+∫ u in (0:ℝ)..t,v u) ∧
      LipschitzWith ⟨M,hM⟩ (fun t => curve 0+∫ u in (0:ℝ)..t,v u) := by
  have hi:=integrable_intervalACDerivative h hh curve hAC
  let w:=hi.aestronglyMeasurable.mk (intervalACDerivative h curve)
  have hwm : Measurable w:=hi.aestronglyMeasurable.measurable_mk
  let v : ℝ → E d:=fun t => if ‖w t‖≤M then w t else 0
  have hvm : Measurable v:=hwm.ite (measurableSet_le hwm.norm measurable_const) measurable_const
  have hvb (t : ℝ) : ‖v t‖≤M := by
    by_cases ht : ‖w t‖≤M
    · simpa only [v,ite_eq_left ht] using ht
    · simpa only [v,ite_eq_right ht,norm_zero] using hM
  have hve : v=ᵐ[volume] intervalACDerivative h curve := by
    filter_upwards [hi.aestronglyMeasurable.ae_eq_mk,hb] with t ht hbt
    have hbound : ‖intervalACDerivative h curve t‖≤M := by
      by_cases hmem : t∈Icc (0:ℝ) h
      · exact hbt hmem
      · simpa only [intervalACDerivative,indicator_of_notMem hmem,norm_zero] using hM
    change (if ‖w t‖≤M then w t else 0)=_
    have hw : w t=intervalACDerivative h curve t:=ht.symm
    rw [hw,ite_eq_left hbound]
  have hvi : Integrable v volume:=hi.congr hve.symm
  refine ⟨v,hvm,hvi,hvb,hve,?_,?_⟩
  · intro t ht
    have he:=intervalACExtension_eqOn h hh curve hAC ht
    rw [← he]
    unfold intervalACExtension
    congr 1
    exact intervalIntegral.integral_congr_ae (hve.symm.mono (fun _ he _ => he))
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [dist_add_left] using (bounded_primitive_lipschitz v hvi M hM hvb).dist_le_mul s t

/-- Pullback of a time-null exception is valid only for a nonconstant lag. -/
theorem ae_under_nonconstant_lag {eta : ℝ} (heta : eta≠1) {P : ℝ → Prop}
    (hP : ∀ᵐ t : ℝ,P t) : ∀ᵐ t : ℝ,P ((1-eta)*t) := by
  have hn : 1-eta≠0:=sub_ne_zero.mpr (Ne.symm heta)
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hn).ae hP

end SqrtDiffusion.CurrentUpper
