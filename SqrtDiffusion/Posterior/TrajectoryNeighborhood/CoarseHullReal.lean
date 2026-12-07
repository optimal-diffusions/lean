import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullBounds

/-! # Real restriction of the derived complex coarse trajectory -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)

/-- The literal real integrated displacement, with all panel and mode indices. -/
def hullRealDisplacement (t : ℝ) : EuclideanSpace ℝ ι :=
  ∑ j : Fin J, ∑ r : Fin J, integratedChebyshevBasisReal J s h q j r t • d j r

/-- The real polynomial panel curve associated to the stored coefficient array. -/
def coarseHullCurve (t : ℝ) : EuclideanSpace ℝ ι :=
  directEulerCurve s z (Channel.posteriorMean prior s z) t + hullRealDisplacement J s h d q t

omit prior z in
theorem hullDisplacement_real (t : ℝ) :
    hullDisplacement J s h q d (t:ℂ) =
      realEuclideanComplexification (hullRealDisplacement J s h d q t) := by
  unfold hullDisplacement hullRealDisplacement
  simp only [map_sum, map_smul, integratedChebyshevBasis_ofReal]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  ext i
  simp [realEuclideanComplexification]

theorem coarseHullCurve_eq_channelEulerPoint (t : ℝ) :
    coarseHullCurve prior J s h z d q t =
      channelEulerPoint prior s (t-s) z (hullRealDisplacement J s h d q t) := rfl

variable (Cstar : ℝ)

/-- Exact canonical field identity on the real restriction, before invoking any norm estimate. -/
theorem coarseHullField_real (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar) (t : ℝ)
    (hς : Predictor.hullTotalWeight s h (t:ℂ) ≠ 0) :
    coarseHullField prior J s h Cstar z d q (t:ℂ) =
      realEuclideanComplexification
        (directCenteredField (Channel.posteriorMean prior) s (Channel.posteriorMean prior s z)
          (coarseHullCurve prior J s h z d q) t) := by
  have hp : ((t:ℂ)-(s:ℂ), hullDisplacement J s h q d (t:ℂ)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    rw [hullDisplacement_real J s h d q t]
    simp only [channelComplexRealParameter, Complex.ofReal_sub]
  have he := coarseHullCenteredMean_eq_channel prior J s h Cstar z d q hJ hh hC (t:ℂ) hς
  have hm := channelComplexTiltMean_real prior s (t-s) z (hullRealDisplacement J s h d q t)
  have ht : s+(t-s) = t := by ring
  rw [ht, ← coarseHullCurve_eq_channelEulerPoint prior J s h z d q t] at hm
  rw [coarseHullField, he, hp]
  unfold directCenteredField
  rw [map_sub, map_smul, ← hm]
  unfold channelComplexTiltMean channelComplexRealParameter
  simp only [Complex.ofReal_sub, smul_add]
  have heR : Complex.exp ((t:ℂ)-(s:ℂ)) • realEuclideanComplexification (Channel.posteriorMean prior s z) =
      Real.exp (t-s) • realEuclideanComplexification (Channel.posteriorMean prior s z) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_exp]
    ext i
    simp
  rw [heR]
  module

/-- The covariance continuation restricts exactly to the actual posterior covariance matrix. -/
theorem coarseHullCovariance_real (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar) (t : ℝ)
    (hς : Predictor.hullTotalWeight s h (t:ℂ) ≠ 0) (i j : ι) :
    coarseHullCovariance prior J s h Cstar z d q (t:ℂ) i j =
      (channelCovarianceMatrix prior t (coarseHullCurve prior J s h z d q t) i j : ℂ) := by
  rw [coarseHullCovariance_eq_channel prior J s h Cstar z d q hJ hh hC (t:ℂ) hς]
  have hp : ((t:ℂ)-(s:ℂ), hullDisplacement J s h q d (t:ℂ)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    rw [hullDisplacement_real J s h d q t]
    simp only [channelComplexRealParameter, Complex.ofReal_sub]
  rw [hp, channelComplexTiltCovariance_real]
  have ht : s+(t-s) = t := by ring
  rw [ht, ← coarseHullCurve_eq_channelEulerPoint prior J s h z d q t]
end SqrtDiffusion.Posterior
