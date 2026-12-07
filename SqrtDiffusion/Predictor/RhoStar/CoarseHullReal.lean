import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # Real restriction of the derived complex coarse trajectory -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]

variable (Cstar : ℝ)

/-- Exact canonical field identity on the real restriction, before invoking any norm estimate. -/
theorem coarseHullField_real (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar) (t : ℝ)
    (hς : Predictor.hullTotalWeight s h (t:ℂ) ≠ 0) :
    coarseHullField cρ prior J s h Cstar z d q (t:ℂ) =
      realEuclideanComplexification
        (directCenteredField (Channel.posteriorMean prior) s (Channel.posteriorMean prior s z)
          (coarseHullCurve prior J s h z d q) t) := by
  have hp : ((t:ℂ)-(s:ℂ), hullDisplacement J s h q d (t:ℂ)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    rw [hullDisplacement_real J s h d q t]
    simp only [channelComplexRealParameter, Complex.ofReal_sub]
  have he := coarseHullCenteredMean_eq_channel cρ prior J s h Cstar z d q hJ hh hC (t:ℂ) hς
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
    coarseHullCovariance cρ prior J s h Cstar z d q (t:ℂ) i j =
      (channelCovarianceMatrix prior t (coarseHullCurve prior J s h z d q t) i j : ℂ) := by
  rw [coarseHullCovariance_eq_channel cρ prior J s h Cstar z d q hJ hh hC (t:ℂ) hς]
  have hp : ((t:ℂ)-(s:ℂ), hullDisplacement J s h q d (t:ℂ)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    rw [hullDisplacement_real J s h d q t]
    simp only [channelComplexRealParameter, Complex.ofReal_sub]
  rw [hp, channelComplexTiltCovariance_real]
  have ht : s+(t-s) = t := by ring
  rw [ht, ← coarseHullCurve_eq_channelEulerPoint prior J s h z d q t]
end SqrtDiffusion.RhoStar
