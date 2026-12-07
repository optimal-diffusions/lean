import SqrtDiffusion.Diffusion.BrownianSpatialPath

/-! # Product factorization for the complete finite-dimensional spatial paths -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set

variable {ι : Type*} [Fintype ι] {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)

def vectorPast (w : VectorPath a b ι) : VectorPath a c ι := forcingRestriction le_rfl hcb w

def vectorFuture (w : VectorPath a b ι) : VectorPath c b ι :=
  forcingRestriction hac le_rfl w - ContinuousMap.const _ (w ⟨c,hac,hcb⟩)

theorem measurable_vectorPast : Measurable (vectorPast (ι := ι) (a := a) hcb) :=
  measurable_forcingRestriction le_rfl hcb

theorem measurable_vectorFuture : Measurable (vectorFuture (ι := ι) hac hcb) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

theorem vectorPast_assemble (w : ι → ScalarPath a b) :
    vectorPast (a := a) hcb (assemblePath w) = assemblePath (fun i => pastPath (a := a) hcb (w i)) := by
  ext t i
  rfl

theorem vectorFuture_assemble (w : ι → ScalarPath a b) :
    vectorFuture hac hcb (assemblePath w) = assemblePath (fun i => futurePath hac hcb (w i)) := by
  ext t i
  rfl

theorem scalarTupleLaw_cut :
    (Measure.pi (fun _ : ι => scalarPathLaw (hac.trans hcb))).map
      (fun w => ((fun i => pastPath (a := a) hcb (w i)),fun i => futurePath hac hcb (w i))) =
      (Measure.pi (fun _ : ι => scalarPathLaw hac)).prod
        (Measure.pi (fun _ : ι => scalarPathLaw hcb)) := by
  let cut : ScalarPath a b → ScalarPath a c × ScalarPath c b :=
    fun w => (pastPath (a := a) hcb w,futurePath hac hcb w)
  have hm : Measurable cut := (measurable_pastPath hcb).prodMk (measurable_futurePath hac hcb)
  let e := MeasurableEquiv.arrowProdEquivProdArrow (ScalarPath a c) (ScalarPath c b) ι
  have htuple : Measurable (fun w : ι → ScalarPath a b => fun i => cut (w i)) :=
    Measurable.of_eval (fun i => hm.comp (measurable_pi_apply i))
  have hp : (Measure.pi (fun _ : ι => scalarPathLaw (hac.trans hcb))).map
      (fun w i => cut (w i)) =
      Measure.pi (fun _ : ι => (scalarPathLaw hac).prod (scalarPathLaw hcb)) := by
    rw [Measure.pi_map_pi (fun _ => hm.aemeasurable)]
    simp only [cut,scalarPathLaw_cut]
  calc
    _ = ((Measure.pi (fun _ : ι => scalarPathLaw (hac.trans hcb))).map
        (fun w i => cut (w i))).map e := by
      rw [Measure.map_map e.measurable htuple]
      rfl
    _ = _ := by
      rw [hp]
      exact (measurePreserving_arrowProdEquivProdArrow (ScalarPath a c) (ScalarPath c b) ι
        (fun _ => scalarPathLaw hac) (fun _ => scalarPathLaw hcb)).map_eq

theorem vectorPathLaw_cut :
    (vectorPathLaw (hac.trans hcb) ι).map
      (fun w => (vectorPast (a := a) hcb w,vectorFuture hac hcb w)) =
      (vectorPathLaw hac ι).prod (vectorPathLaw hcb ι) := by
  let cut : (ι → ScalarPath a b) → (ι → ScalarPath a c) × (ι → ScalarPath c b) :=
    fun w => ((fun i => pastPath (a := a) hcb (w i)),fun i => futurePath hac hcb (w i))
  have hm : Measurable cut :=
    (Measurable.of_eval (fun i => (measurable_pastPath hcb).comp (measurable_pi_apply i))).prodMk
      (Measurable.of_eval (fun i => (measurable_futurePath hac hcb).comp (measurable_pi_apply i)))
  rw [vectorPathLaw,Measure.map_map
    ((measurable_vectorPast hcb).prodMk (measurable_vectorFuture hac hcb)) measurable_assemblePath]
  calc
    _ = ((Measure.pi (fun _ : ι => scalarPathLaw (hac.trans hcb))).map cut).map
        (Prod.map assemblePath assemblePath) := by
      rw [Measure.map_map (measurable_assemblePath.prodMap measurable_assemblePath) hm]
      rfl
    _ = _ := by
      rw [show (Measure.pi (fun _ : ι => scalarPathLaw (hac.trans hcb))).map cut = _ from
        scalarTupleLaw_cut hac hcb]
      exact (Measure.map_prod_map _ _ measurable_assemblePath measurable_assemblePath).symm

end SqrtDiffusion.Diffusion.Brownian
