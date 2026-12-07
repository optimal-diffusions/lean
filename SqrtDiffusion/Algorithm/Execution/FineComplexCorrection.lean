import SqrtDiffusion.Predictor.FineComplexAgreement
import SqrtDiffusion.Algorithm.Execution.CanonicalPicardPerturbation
import SqrtDiffusion.Posterior.PairJeffreys

/-! # The actual single-panel fine complex iterates of the canonical exact-score construction

Mirror of `CoarseComplexCorrection`: the complex correction is the complex single-panel integral
of the complexification of the genuine real canonical field samples at the real Lobatto nodes of
`[s, s + h]`; no independent continuation record is supplied.  Its real restriction is proved to be
the canonical fine Picard perturbation (at every real time, since the stored fine operator is
polynomial), and the complex iterate is proved to coincide with the generic iterate
`Predictor.finePicardC` for every analytic extension `F^C` of the posterior mean that restricts to
the real field at real times.  Nothing is assumed about analyticity or posterior bounds. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)

/-- The real complexification as a real linear map for the real structure `complexToReal`
of `EuclideanSpace ℂ ι` (the form used by the generic statements of
`Predictor.FineComplexAgreement`). -/
def realEmbedding : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℂ ι where
  toFun := realEuclideanComplexification
  map_add' := map_add _
  map_smul' r x := by
    have := realEuclideanComplexification.map_smul r x
    exact this

theorem realEmbedding_apply (x : EuclideanSpace ℝ ι) :
    realEmbedding x = realEuclideanComplexification x := rfl

/-- The actual fine centered field of the `k`-th canonical iterate (fine analogue of
`canonicalCoarseField`): `m_t(Z^{[k]}_t) - e^{t-s} m_s(z)`. -/
def canonicalFineField (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  channelMeanOffset prior s t (canonicalFinePicard prior hJ s h k t) z

/-- Complexified genuine nodal data of the `k`-th canonical iterate at the real fine nodes. -/
def fineFieldSamplesComplex (k : ℕ) (j : Fin J) : EuclideanSpace ℂ ι :=
  realEuclideanComplexification
    (canonicalFineField prior hJ s h k (lobattoNode J hJ s (s + h) j) z)

/-- The complex single-panel correction of the `k`-th canonical iterate (zero for `k = 0`). -/
def fineCorrectionComplex : ℕ → ℂ → EuclideanSpace ℂ ι
  | 0, _ => 0
  | k + 1, u => fineNodalIntegralC hJ s h (fineFieldSamplesComplex prior hJ s h z k) u

/-- The complex canonical fine iterate: complex Euler curve plus the complex correction. -/
def fineIterateComplex (k : ℕ) (u : ℂ) : EuclideanSpace ℂ ι :=
  complexEulerCurve s (realEuclideanComplexification z)
    (realEuclideanComplexification (Channel.posteriorMean prior s z)) u +
    fineCorrectionComplex prior hJ s h z k u

theorem differentiable_fineCorrectionComplex (k : ℕ) :
    Differentiable ℂ (fineCorrectionComplex prior hJ s h z k) := by
  cases k with
  | zero => exact differentiable_const _
  | succ k => exact differentiable_fineNodalIntegralC hJ s h _

theorem differentiable_fineIterateComplex (k : ℕ) :
    Differentiable ℂ (fineIterateComplex prior hJ s h z k) :=
  (differentiable_complexEulerCurve _ _ _).add (differentiable_fineCorrectionComplex prior hJ s h z k)

/-- The complex nodal data are the complexification of the stored real samples. -/
theorem fineFieldSamplesComplex_eq (k : ℕ) (j : Fin J) :
    fineFieldSamplesComplex prior hJ s h z k j =
      realEuclideanComplexification (directFineSamples hJ s h (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior)
        (directFinePicard hJ s h z (Channel.posteriorMean prior s z)
          (Channel.posteriorMean prior) k) j) := rfl

/-- **Real restriction of the correction**: at every real time the complex correction is the
complexification of the canonical fine Picard perturbation. -/
theorem fineCorrectionComplex_real (hh : 0 < h) (k : ℕ) (t : ℝ) :
    fineCorrectionComplex prior hJ s h z k (t : ℂ) =
      realEuclideanComplexification (finePicardPerturbation prior hJ s h k t z) := by
  cases k with
  | zero =>
    simp [fineCorrectionComplex, finePicardPerturbation_zero]
  | succ k =>
    simp only [fineCorrectionComplex]
    have hm := fineNodalIntegralC_map_real (realEmbedding (ι := ι)) hJ s hh
      (fun j => canonicalFineField prior hJ s h k (lobattoNode J hJ s (s + h) j) z) t
    refine hm.trans ?_
    change realEuclideanComplexification _ = _
    congr 1
    unfold finePicardPerturbation canonicalFinePicard eulerMap
    simp only [directFinePicard, directFineUpdate, directEulerCurve]
    abel

/-- **Real restriction of the iterate**: at every real time the complex iterate is the
complexification of `canonicalFinePicard`. -/
theorem fineIterateComplex_real (hh : 0 < h) (k : ℕ) (t : ℝ) :
    fineIterateComplex prior hJ s h z k (t : ℂ) =
      realEuclideanComplexification (canonicalFinePicard prior hJ s h k t z) := by
  unfold fineIterateComplex
  rw [fineCorrectionComplex_real prior hJ s h z hh,
    canonicalFinePicard_eq_euler_add prior hJ s h k t z, map_add]
  congr 1
  exact complexEulerCurve_ofReal (realEmbedding (ι := ι)) s z (Channel.posteriorMean prior s z) t

/-- **Agreement with the generic iterates** `Predictor.finePicardC`, at every complex point, for
every analytic extension `F^C` of the posterior mean that restricts to it at real times. -/
theorem fineIterateComplex_eq_finePicardC (hh : 0 < h)
    (FC : ℂ → EuclideanSpace ℂ ι → EuclideanSpace ℂ ι)
    (hFC : ∀ (t : ℝ) (x : EuclideanSpace ℝ ι), FC (t : ℂ) (realEuclideanComplexification x) =
      realEuclideanComplexification (Channel.posteriorMean prior t x))
    (k : ℕ) (u : ℂ) :
    fineIterateComplex prior hJ s h z k u =
      finePicardC hJ s h (realEuclideanComplexification z)
        (realEuclideanComplexification (Channel.posteriorMean prior s z)) FC k u := by
  cases k with
  | zero => simp [fineIterateComplex, fineCorrectionComplex, finePicardC]
  | succ k =>
    have hc := finePicardC_succ_eq (realEmbedding (ι := ι)) hJ s hh z
      (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) FC hFC k u
    exact hc.symm

/-- The complex derivative of the canonical iterate is the exponential Euler derivative plus the
complex interpolant of the genuine nodal data. -/
theorem hasDerivAt_fineIterateComplex_succ (k : ℕ) (u : ℂ) :
    HasDerivAt (fineIterateComplex prior hJ s h z (k + 1))
      (Complex.exp (u - (s : ℂ)) • realEuclideanComplexification (Channel.posteriorMean prior s z) +
        fineInterpolantC hJ s h (fineFieldSamplesComplex prior hJ s h z k) u) u :=
  (hasDerivAt_complexEulerCurve s _ _ u).add (hasDerivAt_fineNodalIntegralC hJ s h _ u)

end SqrtDiffusion.Algorithm.Execution
