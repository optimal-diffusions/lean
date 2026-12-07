import SqrtDiffusion.Probability.HellingerDensityL2
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoStar.Basic

set_option linter.unusedSectionVars false

/-! # Actual latent-posterior Hellinger control on real coarse hull curves

The real restriction identifies the actual posterior measure. No density
callback, prior second moment, or extra posterior moment is assumed.
-/

noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Posterior
variable (cρ : ℝ)
open Predictor
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)
variable [RhoStarOK J cρ]

/-- The coarse likelihood on the real restriction is a positive normalized real exponential. -/
theorem coarseHullDensity_real (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar) (t : ℝ)
    (hς : Predictor.hullTotalWeight s h (t:ℂ) ≠ 0) (y : EuclideanSpace ℝ ι) :
    coarseHullDensity cρ prior J s h Cstar z d q (t:ℂ) y =
      ((Real.exp (channelEulerTiltExponent prior s (t-s) z
        (hullRealDisplacement J s h d q t) y) /
        ∫ x, Real.exp (channelEulerTiltExponent prior s (t-s) z
          (hullRealDisplacement J s h d q t) x) ∂Channel.posterior prior s z : ℝ) : ℂ) := by
  rw [coarseHullDensity_eq_channel cρ prior J s h Cstar z d q hJ hh hC _ hς]
  have hp : ((t:ℂ)-(s:ℂ), hullDisplacement J s h q d (t:ℂ)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    rw [hullDisplacement_real J s h d q t]
    simp only [channelComplexRealParameter, Complex.ofReal_sub]
  rw [hp, channelComplexTiltDensity_real]

/-- The same real restriction transports the starting posterior to the actual endpoint law. -/
theorem posterior_coarseHullCurve_eq_withDensity (hJ : J ≠ 0) (hh : 0 < h)
    (hC : 0 < Cstar) (t : ℝ) (hς : Predictor.hullTotalWeight s h (t:ℂ) ≠ 0) :
    Channel.posterior prior t (coarseHullCurve prior J s h z d q t) =
      (Channel.posterior prior s z).withDensity
        (fun y => ENNReal.ofReal ((coarseHullDensity cρ prior J s h Cstar z d q (t:ℂ) y).re)) := by
  have hp : ((t:ℂ)-(s:ℂ), hullDisplacement J s h q d (t:ℂ)) =
      channelComplexRealParameter (t-s) (hullRealDisplacement J s h d q t) := by
    rw [hullDisplacement_real J s h d q t]
    simp only [channelComplexRealParameter, Complex.ofReal_sub]
  rw [coarseHullDensity_eq_channel cρ prior J s h Cstar z d q hJ hh hC _ hς, hp]
  have he := posterior_channelComplexTiltDensity_real prior s (t-s) z
    (hullRealDisplacement J s h d q t)
  simpa only [show s+(t-s)=t by ring, ← coarseHullCurve_eq_channelEulerPoint,
    positiveWeightMeasure] using he

/-- A genuine complex L2 likelihood estimate restricts to actual posterior Hellinger control. -/
theorem squaredHellinger_coarseHullCurve_le (hJ : J ≠ 0) (hh : 0 < h)
    (hC : 0 < Cstar) (t : ℝ) (hς : Predictor.hullTotalWeight s h (t:ℂ) ≠ 0)
    (hL2 : MemLp (fun y => coarseHullDensity cρ prior J s h Cstar z d q (t:ℂ) y - 1)
      2 (Channel.posterior prior s z)) :
    squaredHellinger (Channel.posterior prior s z)
      (Channel.posterior prior t (coarseHullCurve prior J s h z d q t)) ≤
      ∫ y, ‖coarseHullDensity cρ prior J s h Cstar z d q (t:ℂ) y - 1‖ ^ 2
        ∂Channel.posterior prior s z := by
  let f := fun y => (coarseHullDensity cρ prior J s h Cstar z d q (t:ℂ) y).re
  have hf (y) : f y = Real.exp (channelEulerTiltExponent prior s (t-s) z
      (hullRealDisplacement J s h d q t) y) /
      ∫ x, Real.exp (channelEulerTiltExponent prior s (t-s) z
        (hullRealDisplacement J s h d q t) x) ∂Channel.posterior prior s z := by
    simp only [f, coarseHullDensity_real cρ prior J s h Cstar z d q hJ hh hC t hς,
      Complex.ofReal_re]
  have hm : Measurable f := by
    change Measurable (fun y => f y)
    simp_rw [hf]
    unfold channelEulerTiltExponent channelEulerExponent Channel.posteriorFluctuation
    fun_prop
  have hnonneg (y) : 0 ≤ f y := by
    rw [hf]
    exact (div_pos (Real.exp_pos _)
      (channelEuler_partition_pos prior s (t-s) z _)).le
  have hcast (y) : (f y : ℂ) = coarseHullDensity cρ prior J s h Cstar z d q (t:ℂ) y := by
    rw [hf, coarseHullDensity_real cρ prior J s h Cstar z d q hJ hh hC t hς]
  have hnorm (y) : ‖f y - 1‖ = ‖coarseHullDensity cρ prior J s h Cstar z d q (t:ℂ) y - 1‖ := by
    rw [← hcast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  have hrealL2 : MemLp (fun y => f y - 1) 2 (Channel.posterior prior s z) :=
    hL2.of_le (hm.sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => (hnorm y).le))
  have hb := squaredHellinger_le_integral_density_sub_one_sq
    (Channel.posterior prior s z) (Channel.posterior prior t (coarseHullCurve prior J s h z d q t))
    f hm hnonneg (posterior_coarseHullCurve_eq_withDensity cρ prior J s h Cstar z d q hJ hh hC t hς) hrealL2
  convert hb using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    dsimp only
    rw [← hnorm, Real.norm_eq_abs, sq_abs]

end SqrtDiffusion.RhoStar
