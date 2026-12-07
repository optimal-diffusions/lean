import SqrtDiffusion.Diffusion.FilteredBrownianPath

/-! Conditional future laws on arbitrary filtered Brownian spaces. The joint
law below is derived from past-event restricted laws, not from a strong
representation of the underlying probability space. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι Ω T : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace T]
variable {a b : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- Every observable of the actual past is independent of the whole future
Brownian increment path, with its actual pushed-forward past marginal. -/
theorem IsFilteredBrownianPath.joint_future_law
    (hB : IsFilteredBrownianPath hab F Q B) (s : Icc a b) (C : Ω → T)
    (hC : Measurable[F s] C) :
    Q.map (fun omega => (C omega, vectorFuture s.property.1 s.property.2 (B omega))) =
      (Q.map C).prod (vectorPathLaw s.property.2 ι) := by
  let : IsProbabilityMeasure Q := hB.probability
  have hCa : Measurable C := hC.mono (F.le s) le_rfl
  have hfuture : Measurable (fun omega => vectorFuture s.property.1 s.property.2 (B omega)) :=
    (measurable_vectorFuture s.property.1 s.property.2).comp hB.measurable
  apply Measure.ext_prod
  intro A D hA hD
  have hr := congrArg (fun R : Measure (VectorPath s.val b ι) => R D)
    (hB.future s (C ⁻¹' A) (hC hA))
  rw [Measure.map_apply hfuture hD, Measure.restrict_apply (hfuture hD),
    Measure.smul_apply] at hr
  rw [Measure.map_apply (hCa.prodMk hfuture) (hA.prod hD),
    Measure.prod_prod, Measure.map_apply hCa hA]
  convert hr using 1
  congr 1
  ext omega
  simp [Set.mem_prod, and_comm]

end SqrtDiffusion.Diffusion
