import SqrtDiffusion.Predictor.NovemberPriorStart
import SqrtDiffusion.Channel.CovarianceDerivative

/-! Differentiate the actual complex predictor field in its real start.
Recenter at one fixed base; the absolute-prior coordinate identity then reuses
the established displacement derivative without differentiating a moving kernel. -/
noncomputable section
open MeasureTheory Filter SqrtDiffusion.Posterior
open scoped Topology
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def recenteredStartDisplacement (s : ℝ) (t : ℂ) (z₀ z : E) (Δ : F) : F :=
  Δ + realEuclideanComplexification (z-z₀) +
    (Complex.exp t-1) • realEuclideanComplexification
      (Channel.posteriorMean prior s z-Channel.posteriorMean prior s z₀)

theorem recenteredStartDisplacement_self (s : ℝ) (t : ℂ) (z : E) (Δ : F) :
    recenteredStartDisplacement prior s t z z Δ = Δ := by
  simp [recenteredStartDisplacement]

theorem channelAbsolutePriorCoefficients_recenter (s : ℝ) (t : ℂ)
    (z₀ z : E) (Δ : F) :
    channelAbsolutePriorCoefficients prior s z₀ (t,recenteredStartDisplacement prior s t z₀ z Δ) =
      channelAbsolutePriorCoefficients prior s z (t,Δ) := by
  apply Prod.ext
  · rfl
  · change Complex.exp t • (realEuclideanComplexification z₀ +
        (Complex.exp t-1) • realEuclideanComplexification (Channel.posteriorMean prior s z₀) +
        recenteredStartDisplacement prior s t z₀ z Δ) =
      Complex.exp t • (realEuclideanComplexification z +
        (Complex.exp t-1) • realEuclideanComplexification (Channel.posteriorMean prior s z) + Δ)
    congr 1
    unfold recenteredStartDisplacement
    simp only [map_sub, smul_sub]
    abel

theorem centeredVelocity_recenter (s : ℝ) (t : ℂ) (z₀ z : E) (Δ : F)
    (ht : 0 < ((Complex.exp t)^2).re)
    (hZ : channelComplexTiltPartition prior s z₀
      (t,recenteredStartDisplacement prior s t z₀ z Δ) ≠ 0) :
    centeredVelocity prior s z (t,Δ) =
      centeredVelocity prior s z₀ (t,recenteredStartDisplacement prior s t z₀ z Δ) -
        Complex.exp t • realEuclideanComplexification
          (Channel.posteriorMean prior s z-Channel.posteriorMean prior s z₀) := by
  have hW : channelAbsolutePriorWeight prior s z₀
      (t,recenteredStartDisplacement prior s t z₀ z Δ) =
      channelAbsolutePriorWeight prior s z (t,Δ) := by
    funext x
    unfold channelAbsolutePriorWeight
    rw [channelAbsolutePriorCoefficients_recenter]
  have hZ' : channelComplexTiltPartition prior s z (t,Δ) ≠ 0 := by
    apply (channelComplexTiltPartition_ne_zero_iff_absolute prior s z (t,Δ)).2
    rw [← hW]
    exact (channelComplexTiltPartition_ne_zero_iff_absolute prior s z₀ _).1 hZ
  rw [centeredVelocity_eq_absolutePrior prior s z (t,Δ) ht hZ',
    centeredVelocity_eq_absolutePrior prior s z₀ _ ht hZ]
  dsimp only
  rw [hW,map_sub, ← smul_sub]
  congr 1
  abel

def startComplexification : E →L[ℝ] F :=
  realEuclideanComplexification.toContinuousLinearMap

theorem hasFDerivAt_recenteredStartDisplacement (s : ℝ) (t : ℂ) (z₀ z : E)
    (hp : MemLp id 2 prior) {P : E → F} {D : E →L[ℝ] F}
    (hP : HasFDerivAt P D z) :
    HasFDerivAt (fun x => recenteredStartDisplacement prior s t z₀ x (P x))
      (D + startComplexification + (Complex.exp t-1) •
        (startComplexification.comp (Channel.posteriorCovariance prior s z))) z := by
  have h₁ := (startComplexification (ι := ι)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const z₀)
  have h₂ := (startComplexification (ι := ι)).hasFDerivAt.comp z
    ((Channel.hasFDerivAt_posteriorMean prior hp s z).sub_const
      (Channel.posteriorMean prior s z₀))
  have h := (hP.add h₁).add (h₂.const_smul (Complex.exp t-1))
  rw [ContinuousLinearMap.comp_id] at h
  exact h

/-- The chain rule for actual velocity along a real-start-dependent
displacement, expressed using the genuine complex displacement Jacobian. -/
theorem hasFDerivAt_centeredVelocity_realStart (s : ℝ) (t : ℂ) (z : E)
    (hp : MemLp id 2 prior) {P : E → F} {D : E →L[ℝ] F}
    (hP : HasFDerivAt P D z) (ht : 0 < ((Complex.exp t)^2).re)
    (hZ : channelComplexTiltPartition prior s z (t,P z) ≠ 0) :
    let B := fderiv ℂ (fun v => centeredVelocity prior s z (t,v)) (P z)
    let C := startComplexification.comp (Channel.posteriorCovariance prior s z)
    HasFDerivAt (fun x => centeredVelocity prior s x (t,P x))
      ((B.restrictScalars ℝ).comp (D+startComplexification+(Complex.exp t-1) • C) -
        Complex.exp t • C) z := by
  dsimp only
  let Q := fun x => recenteredStartDisplacement prior s t z x (P x)
  let C := startComplexification.comp (Channel.posteriorCovariance prior s z)
  have hQ := hasFDerivAt_recenteredStartDisplacement prior s t z z hp hP
  have hq : Q z = P z := recenteredStartDisplacement_self prior s t z (P z)
  have hparam : DifferentiableAt ℂ (fun v : F => ((t,v) : EulerTiltParameter ι)) (P z) := by fun_prop
  have hV : DifferentiableAt ℂ (fun v : F => centeredVelocity prior s z (t,v)) (P z) :=
    (differentiableAt_centeredVelocity prior s z ht hZ).comp (P z) hparam
  let B := (fderiv ℂ (fun v => centeredVelocity prior s z (t,v)) (P z)).restrictScalars ℝ
  have hF : HasFDerivAt (fun v => centeredVelocity prior s z (t,v)) B (Q z) := by
    rw [hq]
    exact hV.hasFDerivAt.restrictScalars ℝ
  have hd := hF.comp z (show HasFDerivAt Q _ z from hQ)
  have hPart : ContinuousAt (fun v : F => channelComplexTiltPartition prior s z (t,v)) (Q z) := by
    rw [hq]
    exact ((differentiableAt_channelComplexTiltPartition prior s z ht).comp (P z) hparam).continuousAt
  have hNear : ∀ᶠ x in 𝓝 z, channelComplexTiltPartition prior s z (t,Q x) ≠ 0 := by
    exact ((hPart.comp (show ContinuousAt Q z from hQ.continuousAt)).eventually_ne
      (by simpa only [Function.comp_apply,hq] using hZ))
  have hC := (startComplexification (ι := ι)).hasFDerivAt.comp z
    ((Channel.hasFDerivAt_posteriorMean prior hp s z).sub_const (Channel.posteriorMean prior s z))
  refine ((hd.sub (hC.const_smul (Complex.exp t))).congr_of_eventuallyEq ?_)
  filter_upwards [hNear] with x hx
  exact centeredVelocity_recenter prior s t z x (P x) ht hx

end SqrtDiffusion.Predictor.NovemberCausal
