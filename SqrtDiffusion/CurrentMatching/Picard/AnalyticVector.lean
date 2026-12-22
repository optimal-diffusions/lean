import SqrtDiffusion.CurrentMatching.Picard.Analytic
import SqrtDiffusion.Posterior.ComplexCovarianceAction

/-! Both actual integrals in the centered velocity are holomorphic on the
full positive damping domain. The numerator is the genuine vector integral. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def centeredPartition (s : ℝ) (z : EuclideanSpace ℝ ι) (v : EulerTiltParameter ι) : ℂ :=
  ∫ x, Complex.exp (centeredLikelihood prior s z v x) ∂SqrtDiffusion.Channel.posterior prior s z

def centeredNumerator (s : ℝ) (z : EuclideanSpace ℝ ι) (v : EulerTiltParameter ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => centeredMoment prior s z
    (fun x => (SqrtDiffusion.Channel.posteriorFluctuation prior s z x i:ℂ)) v)

private theorem coordinate_measurable (s : ℝ) (z : EuclideanSpace ℝ ι) (i : ι) :
    Measurable (fun x => (SqrtDiffusion.Channel.posteriorFluctuation prior s z x i:ℂ)) :=
  (((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.measurable).comp
    (measurable_channelComplexTilt_signal prior s z)).complex_ofReal

private theorem coordinate_growth (s : ℝ) (z : EuclideanSpace ℝ ι) (i : ι) (x : EuclideanSpace ℝ ι) :
    ‖(SqrtDiffusion.Channel.posteriorFluctuation prior s z x i:ℂ)‖≤
      1*(1+‖SqrtDiffusion.Channel.posteriorFluctuation prior s z x‖^2) := by
  rw [Complex.norm_real,one_mul]
  exact (PiLp.norm_apply_le _ i).trans (by nlinarith [sq_nonneg (‖SqrtDiffusion.Channel.posteriorFluctuation prior s z x‖-1)])

theorem integrable_centeredNumerator (s : ℝ) (z : EuclideanSpace ℝ ι)
    {v : EulerTiltParameter ι} (hv : 0<((Complex.exp v.1)^2).re) :
    Integrable (fun x => Complex.exp (centeredLikelihood prior s z v x) •
      realEuclideanComplexification (SqrtDiffusion.Channel.posteriorFluctuation prior s z x))
      (SqrtDiffusion.Channel.posterior prior s z) := by
  apply integrable_piLp_iff.mpr
  intro i
  simpa [realEuclideanComplexification] using
    integrable_centeredMoment prior s z (coordinate_measurable prior s z i).aestronglyMeasurable
      (C:=1) (by norm_num) (Filter.Eventually.of_forall (coordinate_growth prior s z i)) hv

theorem centeredNumerator_eq_integral (s : ℝ) (z : EuclideanSpace ℝ ι)
    {v : EulerTiltParameter ι} (hv : 0<((Complex.exp v.1)^2).re) :
    centeredNumerator prior s z v=∫ x, Complex.exp (centeredLikelihood prior s z v x) •
      realEuclideanComplexification (SqrtDiffusion.Channel.posteriorFluctuation prior s z x)
      ∂SqrtDiffusion.Channel.posterior prior s z := by
  apply PiLp.ext
  intro i
  have H := (EuclideanSpace.proj (𝕜:=ℂ) i).integral_comp_comm (integrable_centeredNumerator prior s z hv)
  exact H

theorem differentiableAt_centeredNumerator (s : ℝ) (z : EuclideanSpace ℝ ι)
    {v : EulerTiltParameter ι} (hv : 0<((Complex.exp v.1)^2).re) :
    DifferentiableAt ℂ (centeredNumerator prior s z) v := by
  rw [differentiableAt_piLp]
  intro i
  exact differentiableAt_centeredMoment prior s z (coordinate_measurable prior s z i).aestronglyMeasurable
    (C:=1) (by norm_num) (Filter.Eventually.of_forall (coordinate_growth prior s z i)) hv

theorem integrable_centeredPartition (s : ℝ) (z : EuclideanSpace ℝ ι)
    {v : EulerTiltParameter ι} (hv : 0<((Complex.exp v.1)^2).re) :
    Integrable (fun x => Complex.exp (centeredLikelihood prior s z v x))
      (SqrtDiffusion.Channel.posterior prior s z) := by
  simpa only [mul_one] using integrable_centeredMoment prior s z (V:=fun _ => 1)
    aestronglyMeasurable_const (C:=1) (by norm_num) (Filter.Eventually.of_forall (fun x => by simp)) hv

theorem differentiableAt_centeredPartition (s : ℝ) (z : EuclideanSpace ℝ ι)
    {v : EulerTiltParameter ι} (hv : 0<((Complex.exp v.1)^2).re) :
    DifferentiableAt ℂ (centeredPartition prior s z) v := by
  have heq : centeredPartition prior s z=centeredMoment prior s z (fun _ => 1) := by
    funext q
    simp only [centeredPartition,centeredMoment,mul_one]
  rw [heq]
  exact differentiableAt_centeredMoment prior s z (V:=fun _ => 1)
    aestronglyMeasurable_const (C:=1) (by norm_num) (Filter.Eventually.of_forall (fun x => by simp)) hv

end SqrtDiffusion.CurrentMatching.Picard
