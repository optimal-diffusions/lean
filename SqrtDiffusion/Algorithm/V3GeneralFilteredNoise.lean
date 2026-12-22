import SqrtDiffusion.Algorithm.V3GeneralPhysical
import SqrtDiffusion.Diffusion.FilteredBrownianClock

/-! The construction's actual reduced and physical noise paths are Brownian
relative to the unchanged original raw history and its actual physical clock.
These suppliers use the actual endpoint tilt, not a marginal-law inference. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {alpha h beta : ℝ}
variable {gamma : H → ℝ → EuclideanSpace ℝ ι}
variable {f : H → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- Actual positive-damping reduced noise in the ORIGINAL reduced raw filtration. -/
theorem isFilteredBrownianPath_redNoise (halpha : 0<alpha) (hbeta : 0≤beta) (hh : 0≤h)
    (hgm : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => f p.1.1 p.1.2 p.2))
    (hfb : ∀ l u y,u∈Icc (0 : ℝ) h → ‖f l u y‖≤beta)
    (eta : ℝ) (mu : Measure H) [IsProbabilityMeasure mu] :
    IsFilteredBrownianPath (correctorClock_nonneg halpha hh)
      (brownianHistoryFiltration (correctorClock_nonneg halpha hh))
      (redTilt halpha hbeta hh hgm hfm hfb eta mu)
      (redNoise halpha hbeta hh hgm hfm hfb eta) := by
  exact isFilteredBrownianPath_compensated _ mu _ _ _ _ 1

/-- Actual zero-damping reduced noise in the ORIGINAL raw filtration. -/
theorem isFilteredBrownianPath_redNoise0 (hbeta : 0≤beta) (hh : 0≤h)
    (hgm : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => f p.1.1 p.1.2 p.2))
    (hfb : ∀ l u y,u∈Icc (0 : ℝ) h → ‖f l u y‖≤beta)
    (eta : ℝ) (mu : Measure H) [IsProbabilityMeasure mu] :
    IsFilteredBrownianPath hh (brownianHistoryFiltration hh)
      (redTilt0 hbeta hh hgm hfm hfb eta mu)
      (redNoise0 hbeta hh hgm hfm hfb eta) := by
  exact isFilteredBrownianPath_compensated _ mu _ _ _ _ 1

/-- Actual physical noise in the clocked ORIGINAL filtration, with genuine
future independence rather than merely a Brownian marginal law. -/
theorem isFilteredBrownianPath_physNoise (halpha : 0<alpha) (hbeta : 0≤beta) (hh : 0≤h)
    (hgm : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => f p.1.1 p.1.2 p.2))
    (hfb : ∀ l u y,u∈Icc (0 : ℝ) h → ‖f l u y‖≤beta)
    (eta : ℝ) (mu : Measure H) [IsProbabilityMeasure mu] :
    IsFilteredBrownianPath hh
      (clockedFiltration halpha hh (brownianHistoryFiltration (correctorClock_nonneg halpha hh)))
      (redTilt halpha hbeta hh hgm hfm hfb eta mu)
      (physNoise halpha hbeta hh hgm hfm hfb eta) :=
  (isFilteredBrownianPath_redNoise halpha hbeta hh hgm hfm hfb eta mu).dampedClockPathTransform halpha hh

end SqrtDiffusion.Algorithm.V3General
