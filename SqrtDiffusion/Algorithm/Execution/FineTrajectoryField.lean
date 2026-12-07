import SqrtDiffusion.Algorithm.Execution.FineComplexCorrection
import SqrtDiffusion.Posterior.FineLocalEllipse
import SqrtDiffusion.Predictor.EllipseBridge

/-! # The continued posterior mean along the Euler curve (T4 / F3, field part)

For a starting point `(s, z)` the analytic extension `F^C` of the posterior mean
`(u, x) ↦ m_u(x)` used by the fine induction is read off the local neighbourhood of
`lem:local-posterior`: with `Z^E(u) = z + (e^{u-s} - 1) m_s(z)` the complex Euler curve,

`F^C_u(x) = channelComplexTiltMean prior s z (u - s, x - Z^E(u))`,

the continuation of `m_u(x)` in the parameter `(τ, Δ) = (u - s, x - Z^E(u))`.  It is defined on all of
`ℂ × ℂ^d` (junk values where the continuation is not controlled) and **restricts to the genuine
posterior mean at every real time and every real observation, with no hypothesis**
(`fineContinuedField_real`).  Hence the generic fine iterates `finePicardC` for this field agree with
the canonical complex iterates `fineIterateComplex`. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The continued posterior mean `F^C_u(x)` at the starting point `(s, z)`:
the continuation of `m_u(x)` in the parameter `(u - s, x - Z^E(u))`. -/
def fineContinuedField (s : ℝ) (z : EuclideanSpace ℝ ι) (u : ℂ) (x : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  channelComplexTiltMean prior s z
    (u - (s : ℂ), x - complexEulerCurve s (realEuclideanComplexification z)
      (realEuclideanComplexification (Channel.posteriorMean prior s z)) u)

/-- **Real restriction** of the continued field: at a real time and the complexification of a real
point it is the complexification of the actual posterior mean (no hypothesis on the prior). -/
theorem fineContinuedField_real (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    fineContinuedField prior s z (t : ℂ) (realEuclideanComplexification x) =
      realEuclideanComplexification (Channel.posteriorMean prior t x) := by
  have hE := complexEulerCurve_ofReal (realEmbedding (ι := ι)) s z
    (Channel.posteriorMean prior s z) t
  have hE' : complexEulerCurve s (realEuclideanComplexification z)
      (realEuclideanComplexification (Channel.posteriorMean prior s z)) (t : ℂ) =
      realEuclideanComplexification (directEulerCurve s z (Channel.posteriorMean prior s z) t) :=
    hE
  unfold fineContinuedField
  rw [hE', ← map_sub]
  have hp : ((t : ℂ) - (s : ℂ), realEuclideanComplexification (x -
      directEulerCurve s z (Channel.posteriorMean prior s z) t)) =
      channelComplexRealParameter (t - s)
        (x - directEulerCurve s z (Channel.posteriorMean prior s z) t) := by
    simp [channelComplexRealParameter]
  rw [hp, channelComplexTiltMean_real]
  congr 2
  · ring
  · unfold channelEulerPoint directEulerCurve
    abel

/-- The cache condition `F^C_s(z) = m_s(z)` of the continued field. -/
theorem fineContinuedField_cache (s : ℝ) (z : EuclideanSpace ℝ ι) :
    fineContinuedField prior s z (s : ℂ) (realEuclideanComplexification z) =
      realEuclideanComplexification (Channel.posteriorMean prior s z) :=
  fineContinuedField_real prior s z s z

/-- The canonical complex iterates are the generic iterates of the continued field. -/
theorem fineIterateComplex_eq_finePicardC_continued {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (hh : 0 < h)
    (z : EuclideanSpace ℝ ι) (k : ℕ) (u : ℂ) :
    fineIterateComplex prior hJ s h z k u =
      finePicardC hJ s h (realEuclideanComplexification z)
        (realEuclideanComplexification (Channel.posteriorMean prior s z))
        (fineContinuedField prior s z) k u :=
  fineIterateComplex_eq_finePicardC prior hJ s h z hh (fineContinuedField prior s z)
    (fineContinuedField_real prior s z) k u

end SqrtDiffusion.Algorithm.Execution
