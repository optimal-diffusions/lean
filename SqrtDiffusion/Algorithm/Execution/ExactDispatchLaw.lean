import SqrtDiffusion.Algorithm.Execution.DispatchLawSupport

/-! # Source-facing full dispatch laws, with fresh retries and calibrated support

One legal shift is fixed throughout. Under calibration and N ≥ W, the output
is an actual prepared corrector input. Arbitrary budgets retain refusal mass.
No corrected sample or terminal sampler distribution is claimed.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory InformationTheory Execution
open scoped ENNReal

/-- Constants precede arbitrary problem data, and the probability support is derived from execution. -/
theorem calibratedInitialDispatchLaw_support (earlier : Parameters.Constants) (data : Parameters.ProblemData)
    (schedule : Parameters.ExactSchedule (Parameters.calibratePrecorrector earlier) data)
    (shift : ℝ) (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC) (Cstar : ℝ)
    (score : ℝ → ExactControllerValue data → ExactControllerValue data)
    (hscore : Measurable (Function.uncurry score)) (ρ : Measure (ExactControllerValue data)) :
    ∀ᵐ r ∂initialDispatchLaw schedule shift hx0 hx1 Cstar schedule.common.W score ρ,
      r.1.1.isHandoff ∧ r.1.1.prepared ∧ r.2.length ≤ schedule.common.W ∧
      ∀ a, r.1.1.handoffAttempt = some a →
        ((exactGrid schedule shift hx0 hx1).intervalView a.address).left = schedule.common.uMin := by
  have hc := Parameters.calibratePrecorrector_calibrated earlier
  filter_upwards [initialDispatchLaw_support schedule shift hx0 hx1 Cstar schedule.common.W score hscore hc ρ,
    initialDispatchLaw_handoff schedule shift hx0 hx1 Cstar schedule.common.W score hscore hc le_rfl ρ]
    with r hs hh
  exact ⟨hh, hs.2.1, hs.1, hs.2.2⟩

variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ) (N : ℕ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (hscore : Measurable (Function.uncurry score))

/-- Exact initialized fresh-kernel entropy, rather than a bound on a surrogate transcript. -/
theorem initialFreshDispatchLaw_klDiv_eq (P Q : Measure (ExactControllerValue data))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (P.bind (initialFreshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore))
      (Q.bind (initialFreshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore)) = klDiv P Q := by
  rw [← initialDispatchLaw_eq_fresh schedule shift hx0 hx1 Cstar N score hscore P,
    ← initialDispatchLaw_eq_fresh schedule shift hx0 hx1 Cstar N score hscore Q]
  exact initialDispatchLaw_klDiv_eq schedule shift hx0 hx1 Cstar N score hscore P Q

/-- The original q-to-Gaussian coefficient also controls the independently fresh-retry law. -/
theorem initialFreshDispatchLaw_klDiv_le (μ : Measure (ExactControllerValue data)) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ z, ‖z‖^2 ∂μ ≤ (data.d : ℝ)) :
    klDiv ((Channel.outputLaw μ schedule.common.uMin).bind
        (initialFreshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore))
      ((stdGaussian (ExactControllerValue data)).bind
        (initialFreshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore)) ≤
      ENNReal.ofReal (data.xi^2 / (2 * c.CT * (schedule.common.W : ℝ))) := by
  rw [← initialDispatchLaw_eq_fresh schedule shift hx0 hx1 Cstar N score hscore,
    ← initialDispatchLaw_eq_fresh schedule shift hx0 hx1 Cstar N score hscore]
  exact initialDispatchLaw_klDiv_le schedule shift hx0 hx1 Cstar N score μ hμ hm hscore

theorem initialFreshDispatchLaw_support (hc : Parameters.PrecorrectorCalibration c)
    (hWN : schedule.common.W ≤ N) (ρ : Measure (ExactControllerValue data)) :
    ∀ᵐ r ∂ρ.bind (initialFreshDispatchKernel schedule shift hx0 hx1 Cstar N score hscore),
      r.1.1.isHandoff ∧ r.1.1.prepared ∧ r.2.length ≤ N ∧
      ∀ a, r.1.1.handoffAttempt = some a →
        ((exactGrid schedule shift hx0 hx1).intervalView a.address).left = schedule.common.uMin := by
  rw [← initialDispatchLaw_eq_fresh schedule shift hx0 hx1 Cstar N score hscore]
  filter_upwards [initialDispatchLaw_support schedule shift hx0 hx1 Cstar N score hscore hc ρ,
    initialDispatchLaw_handoff schedule shift hx0 hx1 Cstar N score hscore hc hWN ρ] with r hs hh
  exact ⟨hh, hs.2.1, hs.1, hs.2.2⟩

end SqrtDiffusion.Algorithm
