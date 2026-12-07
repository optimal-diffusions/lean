import SqrtDiffusion.Channel.JointPolynomialDifferentiation

/-! # The actual reverse-diffusion coefficient and its spatial derivative

These are deterministic coefficient facts. No process or transition law is defined here.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- The source coefficient, with one fixed diffusion parameter eta. -/
def reverseDrift (prior : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure prior] (eta u : ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1+eta) • Channel.posteriorMean prior u z - eta • z

/-- Literal spatial derivative of the source coefficient. -/
def reverseDriftDerivative (prior : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure prior] (eta u : ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (1+eta) • Channel.posteriorCovariance prior u z -
    eta • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

 theorem hasFDerivAt_reverseDrift (hprior : MemLp id 2 prior) (eta u : ℝ)
    (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (reverseDrift prior eta u) (reverseDriftDerivative prior eta u z) z := by
  exact ((Channel.hasFDerivAt_posteriorMean prior hprior u z).const_smul (1+eta)).sub
    ((hasFDerivAt_id z).const_smul eta)

 theorem continuous_posteriorMean_joint (hprior : MemLp id 2 prior) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ ι => Channel.posteriorMean prior p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨u,z⟩
  exact (Channel.differentiableAt_posteriorMean_joint prior hprior u z).continuousAt

 theorem continuous_posteriorCovariance_joint (hprior : MemLp id 2 prior) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ ι => Channel.posteriorCovariance prior p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨u,z⟩
  exact (Channel.differentiableAt_posteriorCovariance_joint prior hprior u z).continuousAt

 theorem continuous_reverseDrift_joint (hprior : MemLp id 2 prior) (eta : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ ι => reverseDrift prior eta p.1 p.2) := by
  exact ((continuous_posteriorMean_joint prior hprior).const_smul (1+eta)).sub
    (continuous_snd.const_smul eta)

 theorem measurable_reverseDrift_joint (hprior : MemLp id 2 prior) (eta : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ ι => reverseDrift prior eta p.1 p.2) :=
  (continuous_reverseDrift_joint prior hprior eta).measurable

 theorem continuous_reverseDriftDerivative_joint (hprior : MemLp id 2 prior) (eta : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ ι => reverseDriftDerivative prior eta p.1 p.2) := by
  exact ((continuous_posteriorCovariance_joint prior hprior).const_smul (1+eta)).sub
    continuous_const

end SqrtDiffusion.Diffusion
