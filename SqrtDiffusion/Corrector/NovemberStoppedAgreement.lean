import SqrtDiffusion.Corrector.NovemberEnergyStop
import SqrtDiffusion.Diffusion.CanonicalStoppedContinuation

/-! Localization agreement for actual canonical weak laws with path-dependent
progressive drift. Restriction to the full no-hit event is a derived
consequence, not a new weak-solution premise. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι : Type*} [Fintype ι] {h K : ℝ} (hh : 0 ≤ h)
local notation "Path" => Unit × VectorPath 0 h ι
local notation "E" => EuclideanSpace ℝ ι

private theorem stoppedTilt_congr
    (Θ Ξ : Icc 0 h → Path → E) (heq : Θ = Ξ)
    (hΘ : IsProgressive (brownianHistoryFiltration hh) Θ)
    (hΞ : IsProgressive (brownianHistoryFiltration hh) Ξ)
    (hK : 0 ≤ K) (hbΘ : ∀ t w, ‖Θ t w‖ ≤ K) (hbΞ : ∀ t w, ‖Ξ t w‖ ≤ K) :
    brownianEndpointTiltedMeasure hh (Measure.dirac ()) Θ hΘ hK hbΘ 1 =
      brownianEndpointTiltedMeasure hh (Measure.dirac ()) Ξ hΞ hK hbΞ 1 := by
  subst Ξ
  rfl

/-- Different actual progressive weak laws with the same pre-stop coefficient
agree as measures on the stopped sigma algebra. A spatial cutoff can be
included in the common stop to bound both original coefficients. -/
theorem canonical_restricted_agreement_of_stopCoeff_eq
    (Θ Ξ : Icc 0 h → Path → E)
    (hΘ : IsProgressive (brownianHistoryFiltration hh) Θ)
    (hΞ : IsProgressive (brownianHistoryFiltration hh) Ξ)
    (hiΘ : ∀ w, Integrable (fun u => intervalZero Θ u w) volume)
    (hiΞ : ∀ w, Integrable (fun u => intervalZero Ξ u w) volume)
    (τ : Path → WithTop (Icc 0 h)) (hτ : IsStoppingTime (brownianHistoryFiltration hh) τ)
    (hK : 0 ≤ K) (hbΘ : ∀ t w, ‖stopCoeff τ Θ t w‖ ≤ K)
    (hbΞ : ∀ t w, ‖stopCoeff τ Ξ t w‖ ≤ K)
    (heq : stopCoeff τ Θ = stopCoeff τ Ξ)
    (P Q : Measure Path)
    (hP : IsFilteredBrownianPath hh (brownianHistoryFiltration hh) P
      (fun w => w.2-progressiveDriftPath Θ hiΘ w))
    (hQ : IsFilteredBrownianPath hh (brownianHistoryFiltration hh) Q
      (fun w => w.2-progressiveDriftPath Ξ hiΞ w))
    (A : Set Path) (hA : MeasurableSet[hτ.measurableSpace] A) :
    P A = Q A := by
  have hp := canonical_weakLaw_eq_stoppedTilt_on_event hh Θ hΘ hiΘ τ hτ hK hbΘ P hP A hA
  have hq := canonical_weakLaw_eq_stoppedTilt_on_event hh Ξ hΞ hiΞ τ hτ hK hbΞ Q hQ A hA
  have ht := stoppedTilt_congr hh _ _ heq
    (isProgressive_stopCoeff _ τ hτ Θ hΘ) (isProgressive_stopCoeff _ τ hτ Ξ hΞ)
    hK hbΘ hbΞ
  rw [hp, hq, ht]

/-- On no hit, every full-path event belongs to the stopped sigma algebra.
Thus the two full laws have identical restrictions there. -/
theorem canonical_noHit_laws_agree
    (Θ Ξ : Icc 0 h → Path → E)
    (hΘ : IsProgressive (brownianHistoryFiltration hh) Θ)
    (hΞ : IsProgressive (brownianHistoryFiltration hh) Ξ)
    (hiΘ : ∀ w, Integrable (fun u => intervalZero Θ u w) volume)
    (hiΞ : ∀ w, Integrable (fun u => intervalZero Ξ u w) volume)
    (τ : Path → WithTop (Icc 0 h)) (hτ : IsStoppingTime (brownianHistoryFiltration hh) τ)
    (hK : 0 ≤ K) (hbΘ : ∀ t w, ‖stopCoeff τ Θ t w‖ ≤ K)
    (hbΞ : ∀ t w, ‖stopCoeff τ Ξ t w‖ ≤ K)
    (heq : stopCoeff τ Θ = stopCoeff τ Ξ)
    (P Q : Measure Path)
    (hP : IsFilteredBrownianPath hh (brownianHistoryFiltration hh) P
      (fun w => w.2-progressiveDriftPath Θ hiΘ w))
    (hQ : IsFilteredBrownianPath hh (brownianHistoryFiltration hh) Q
      (fun w => w.2-progressiveDriftPath Ξ hiΞ w)) :
    P.restrict {w | τ w = ⊤} = Q.restrict {w | τ w = ⊤} := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact canonical_restricted_agreement_of_stopCoeff_eq hh Θ Ξ hΘ hΞ hiΘ hiΞ τ hτ
    hK hbΘ hbΞ heq P Q hP hQ _ (measurableSet_inter_eq_top hh hτ hA)

end SqrtDiffusion.Corrector.November
