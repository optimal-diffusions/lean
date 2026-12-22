import SqrtDiffusion.Diffusion.FilteredBrownianGaussianStep

/-! The full future Brownian path is independent of an actual past
observable even after restriction to any event in that same past. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω T : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace T]
variable {a b : ℝ} {hab : a≤b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

theorem joint_future_law_restrict (hB : IsFilteredBrownianPath hab F Q B)
    (s : Icc a b) (A : Set Ω) (hA : MeasurableSet[F s] A) (C : Ω → T) (hC : Measurable[F s] C) :
    (Q.restrict A).map (fun omega => (C omega,vectorFuture s.property.1 s.property.2 (B omega)))=
      ((Q.restrict A).map C).prod (vectorPathLaw s.property.2 ι) := by
  let : IsProbabilityMeasure Q:=hB.probability
  have hAm : MeasurableSet A:=(F.le s) _ hA
  have hCa : Measurable C:=hC.mono (F.le s) le_rfl
  have hfuture : Measurable (fun omega => vectorFuture s.property.1 s.property.2 (B omega)):=
    (measurable_vectorFuture s.property.1 s.property.2).comp hB.measurable
  apply Measure.ext_prod
  intro U V hU hV
  have hpast : MeasurableSet[F s] (A∩C⁻¹' U):=hA.inter (hC hU)
  have hr:=congrArg (fun R : Measure (VectorPath s.val b ι) => R V) (hB.future s (A∩C⁻¹' U) hpast)
  rw [Measure.map_apply hfuture hV,Measure.restrict_apply (hfuture hV),Measure.smul_apply] at hr
  rw [Measure.map_apply (hCa.prodMk hfuture) (hU.prod hV),Measure.restrict_apply ((hCa.prodMk hfuture) (hU.prod hV)),
    Measure.prod_prod,Measure.map_apply hCa hU,Measure.restrict_apply (hCa hU)]
  simp only [smul_eq_mul] at hr
  convert hr using 1
  · congr 1
    ext omega
    simp only [mem_inter_iff,mem_preimage,mem_prod]
    tauto
  · rw [inter_comm (C⁻¹' U) A]

end SqrtDiffusion.CurrentMatching.Stopped
