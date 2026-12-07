import SqrtDiffusion.Diffusion.BrownianVectorCut

/-! # Full centered spatial restriction laws on later subintervals -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set

variable {ι : Type*} [Fintype ι] {a b c d : ℝ}
  (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d)

def vectorCenteredRestriction (w : VectorPath a b ι) : VectorPath c d ι :=
  forcingRestriction hac hdb w - ContinuousMap.const _ (w ⟨c,hac,hcd.trans hdb⟩)

theorem measurable_vectorCenteredRestriction :
    Measurable (vectorCenteredRestriction (ι := ι) hac hdb hcd) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

theorem vectorPathLaw_centeredRestriction (hab : a ≤ b) :
    (vectorPathLaw hab ι).map (vectorCenteredRestriction hac hdb hcd) = vectorPathLaw hcd ι := by
  let f : (ι → ScalarPath a b) → (ι → ScalarPath c d) :=
    fun w i => centeredRestriction hac hdb hcd (w i)
  have hf : Measurable f := Measurable.of_eval (fun i =>
    (measurable_centeredRestriction hac hdb hcd).comp (measurable_pi_apply i))
  rw [vectorPathLaw,Measure.map_map (measurable_vectorCenteredRestriction hac hdb hcd)
    measurable_assemblePath]
  calc
    _ = ((Measure.pi (fun _ : ι => scalarPathLaw hab)).map f).map assemblePath := by
      rw [Measure.map_map measurable_assemblePath hf]
      rfl
    _ = _ := by
      rw [show (Measure.pi (fun _ : ι => scalarPathLaw hab)).map f =
          Measure.pi (fun _ : ι => scalarPathLaw hcd) from by
        rw [Measure.pi_map_pi (fun _ => (measurable_centeredRestriction hac hdb hcd).aemeasurable)]
        simp only [scalarPathLaw_centeredRestriction]]
      rfl

theorem vectorPathLaw_prefix (had : a ≤ d) :
    (vectorPathLaw (had.trans hdb) ι).map (forcingRestriction (a := a) le_rfl hdb) =
      vectorPathLaw had ι := by
  rw [← vectorPathLaw_centeredRestriction (ι := ι) (a := a) le_rfl hdb had (had.trans hdb)]
  apply Measure.map_congr
  filter_upwards [vectorPathLaw_initial (ι := ι) (had.trans hdb)] with w hw
  ext t
  simp only [vectorCenteredRestriction,ContinuousMap.sub_apply,ContinuousMap.const_apply,hw,sub_zero]

theorem vectorPathLaw_singleton (a : ℝ) :
    vectorPathLaw (le_refl a) ι = Measure.dirac 0 := by
  calc
    _ = (vectorPathLaw (le_refl a) ι).map id := Measure.map_id.symm
    _ = (vectorPathLaw (le_refl a) ι).map (fun _ => (0 : VectorPath a a ι)) := by
      apply Measure.map_congr
      filter_upwards [vectorPathLaw_initial (ι := ι) (le_refl a)] with w hw
      apply ContinuousMap.ext
      intro t
      have ht : t = (⟨a,le_rfl,le_rfl⟩ : Icc a a) := by
        apply Subtype.ext
        exact le_antisymm t.property.2 t.property.1
      simpa only [id_eq,ht,ContinuousMap.zero_apply] using hw
    _ = _ := by simp

end SqrtDiffusion.Diffusion.Brownian
