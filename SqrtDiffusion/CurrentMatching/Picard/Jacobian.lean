import SqrtDiffusion.CurrentMatching.Picard.FullDomain
import SqrtDiffusion.Predictor.NovemberRealStartFrobenius

/-! The matrix bounded in the complex velocity lemma is the actual
Fréchet derivative with respect to displacement, in the coordinate basis. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def displacementDerivativeMatrix (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℂ) (Δ : EuclideanSpace ℂ ι) :
    Matrix ι ι ℂ := fun i j =>
  fderiv ℂ (fun v => centeredVelocity prior s z (t,v)) Δ (EuclideanSpace.basisFun ι ℂ j) i

theorem velocitySpatialMatrix_eq_fderiv (s : ℝ) (z : EuclideanSpace ℝ ι)
    (t : ℂ) (Δ : EuclideanSpace ℂ ι) (ht : 0<((Complex.exp t)^2).re)
    (hZ : centeredPartition prior s z (t,Δ)≠0) :
    centeredVelocitySpatialMatrix prior s z (t,Δ)=displacementDerivativeMatrix prior s z t Δ := by
  ext i j
  exact centeredVelocity_displacementDerivative_matrix prior s t z Δ ht
    ((centeredPartition_ne_zero_iff prior s z (t,Δ)).1 hZ) i j

end SqrtDiffusion.CurrentMatching.Picard
