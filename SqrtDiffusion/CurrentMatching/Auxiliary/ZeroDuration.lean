import SqrtDiffusion.CurrentMatching.Auxiliary.Identification

/-! Zero-duration endpoint laws are exactly point masses at the labelled start. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Auxiliary
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {eta : ℝ}
variable {x : EuclideanSpace ℝ ι}
variable {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc (0:ℝ) 0) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B X : Ω → VectorPath 0 0 ι}

theorem weak_endpoint_zero_eq_dirac
    (hsol : IsWeakAdditiveSolution (le_refl (0:ℝ)) eta x f F Q B X) :
    Q.map (fun omega => X omega ⟨0,le_rfl,le_rfl⟩)=Measure.dirac x := by
  let : IsProbabilityMeasure Q:=hsol.brownian.probability
  rw [Measure.map_congr hsol.initial,Measure.map_const,measure_univ,one_smul]

theorem endpoint_zero_eq_dirac
    (hsol : IsWeakAdditiveSolution (le_refl (0:ℝ)) eta x f F Q B X)
    (mu : Measure (EuclideanSpace ℝ ι))
    (hmu : mu=Q.map (fun omega => X omega ⟨0,le_rfl,le_rfl⟩)) :
    mu=Measure.dirac x := hmu.trans (weak_endpoint_zero_eq_dirac hsol)

end SqrtDiffusion.CurrentMatching.Auxiliary
