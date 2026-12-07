import SqrtDiffusion.Predictor.NovemberSignedFlux

/-! Exact signed transport at the finite Picard inputs. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def fluxLinearCoeff (σ : ℝ) (t : ℂ) : ℝ :=
  signedComplexValue σ (Complex.exp t-1)

def fluxQuadraticCoeff (σ : ℝ) (t : ℂ) : ℝ :=
  signedComplexValue σ ((Complex.exp t-1)^2)/2

def fluxDirection (s : ℝ) (t : ℂ) (σ β : ℝ) (n : ℕ) (z x : E) : E :=
  fluxLinearCoeff σ t • Channel.posteriorFluctuation prior s z x +
    β • signedPicardDisplacement prior s t σ n z

def fluxCorrection (s : ℝ) (t : ℂ) (σ : ℝ) (z x : E) : ℝ :=
  fluxQuadraticCoeff σ t *
    (Matrix.trace (channelCovarianceMatrix prior s z)-‖Channel.posteriorFluctuation prior s z x‖^2)

def fluxJacobian (s : ℝ) (t : ℂ) (σ β scale : ℝ) (n : ℕ) (z : E) : E →L[ℝ] E :=
  fderiv ℝ (signedPicardStartMap prior s t σ (scale*fluxLinearCoeff σ t) (-scale*β) n) z

def fluxJacobianIncrementTrace (s : ℝ) (t : ℂ) (σ β scale : ℝ) (n : ℕ) (z : E) : ℝ :=
  (realStartJacobianMatrix (fluxJacobian prior s t σ β scale n z-ContinuousLinearMap.id ℝ E)).trace

def fluxTransportRemainder (s : ℝ) (t : ℂ) (σ β scale : ℝ) (n : ℕ) (z x : E) : ℝ :=
  scale*fluxCorrection prior s t σ z x + scale^2*‖fluxDirection prior s t σ β n z x‖^2/2 +
    (fluxJacobianIncrementTrace prior s t σ β scale n z -
      Real.log |(fluxJacobian prior s t σ β scale n z).det|)

private theorem fluxJacobianIncrementTrace_eq (s : ℝ) (t : ℂ) (σ β scale : ℝ)
    (n : ℕ) (z : E) (hp : MemLp id 2 prior)
    {D : E →L[ℝ] CF} (hP : HasFDerivAt (fun x => centeredPicardIterate prior s x n t) D z) :
    fluxJacobianIncrementTrace prior s t σ β scale n z =
      scale*(fluxLinearCoeff σ t*Matrix.trace (channelCovarianceMatrix prior s z) -
        β*signedPicardDivergence prior s t σ n z) := by
  let C := Channel.posteriorCovariance prior s z
  let B := (picardSignedPart (ι := ι) σ).comp (Complex.exp t • D)
  let a := fluxLinearCoeff σ t
  have hB : fderiv ℝ (signedPicardDisplacement prior s t σ n) z = B := by
    exact ((picardSignedPart (ι := ι) σ).hasFDerivAt.comp z
      (hP.const_smul (Complex.exp t))).fderiv
  unfold fluxJacobianIncrementTrace fluxJacobian signedPicardDivergence
  rw [hB,(hasFDerivAt_signedPicardStartMap prior s t σ (scale*a) (-scale*β) n z hp hP).fderiv]
  let I := ContinuousLinearMap.id ℝ E
  have he : I+(scale*a) • C+(-scale*β) • B-I = (scale*a) • C+(-scale*β) • B := by abel
  change (realStartJacobianMatrix (I+(scale*a) • C+(-scale*β) • B-I)).trace = _
  rw [he]
  have hCov (i : ι) :
      channelCovarianceMatrix prior s z i i =
        C (EuclideanSpace.basisFun ι ℝ i) i := by
    unfold channelCovarianceMatrix
    rw [real_inner_comm,EuclideanSpace.basisFun_inner]
  simp only [Matrix.trace,Matrix.diag,hCov,realStartJacobianMatrix_apply,add_apply,smul_apply,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  change (scale*a)*_+(-scale*β)*_ = scale*(a*_-β*_)
  ring

private theorem signedPicardFlux_direction_form (s : ℝ) (t : ℂ) (σ β scale : ℝ)
    (n : ℕ) (z x : E) (hp : MemLp id 2 prior)
    {D : E →L[ℝ] CF} (hP : HasFDerivAt (fun y => centeredPicardIterate prior s y n t) D z)
    (hscale : scale ≠ 0) :
    signedPicardFlux prior s t σ β n z x =
      ⟪z-Real.exp s • x,fluxDirection prior s t σ β n z x⟫ +
      fluxJacobianIncrementTrace prior s t σ β scale n z/scale + fluxCorrection prior s t σ z x := by
  rw [fluxJacobianIncrementTrace_eq prior s t σ β scale n z hp hP]
  unfold signedPicardFlux fluxDirection fluxLinearCoeff fluxCorrection fluxQuadraticCoeff
  dsimp only
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rw [real_inner_comm (z-Real.exp s • x) (signedPicardDisplacement prior s t σ n z)]
  field_simp; ring

omit [DecidableEq ι] in
private theorem fluxObservationMap_eq_shift (s : ℝ) (t : ℂ) (σ β scale : ℝ)
    (n : ℕ) (z x : E) :
    signedPicardObservationMap prior s t σ (scale*fluxLinearCoeff σ t) (-scale*β) n x z =
      (z-Real.exp s • x)-scale • fluxDirection prior s t σ β n z x := by
  unfold signedPicardObservationMap signedPicardStartMap fluxDirection Channel.posteriorFluctuation
  module

/-- Exact pointwise density cancellation with the true absolute Jacobian.
Only nonvanishing at the point is required; the area lemma already uses abs. -/
theorem exp_flux_eq_transport (s : ℝ) (t : ℂ) (σ β scale : ℝ) (n : ℕ) (z x : E)
    (hp : MemLp id 2 prior) (hscale : scale ≠ 0)
    {D : E →L[ℝ] CF} (hP : HasFDerivAt (fun y => centeredPicardIterate prior s y n t) D z)
    (hJ : 0 < |(fluxJacobian prior s t σ β scale n z).det|) :
    Real.exp (scale*signedPicardFlux prior s t σ β n z x) =
      (transportGaussianDensity (signedPicardObservationMap prior s t σ
        (scale*fluxLinearCoeff σ t) (-scale*β) n x z) /
        transportGaussianDensity (z-Real.exp s • x)) *
          |(fluxJacobian prior s t σ β scale n z).det| *
            Real.exp (fluxTransportRemainder prior s t σ β scale n z x) := by
  rw [fluxObservationMap_eq_shift,signedPicardFlux_direction_form prior s t σ β scale n z x hp hP hscale]
  let M := fluxJacobianIncrementTrace prior s t σ β scale n z
  let V := fluxDirection prior s t σ β n z x
  let Q := fluxCorrection prior s t σ z x
  let J := |(fluxJacobian prior s t σ β scale n z).det|
  let w := z-Real.exp s • x
  have h := signedGaussianTransport_identity w V scale (-M/scale) Q J hJ
  change Real.exp (scale*(⟪w,V⟫+M/scale+Q)) =
    (transportGaussianDensity (w-scale • V) / transportGaussianDensity w)*J*
      Real.exp (scale*Q+scale^2*‖V‖^2/2+(M-Real.log J))
  rw [show ⟪w,V⟫+M/scale+Q = ⟪w,V⟫-(-M/scale)+Q by ring,h]
  congr 2
  field_simp; ring

end SqrtDiffusion.Predictor.NovemberCausal
