import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKL
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Inhomogeneous rejection steps: comparing the actual iterated output
to the accepted-law chain loses only the product of the retained masses.
This applies to state-dependent kernels and does not assume that exhaustion
and the proposed output are independent. -/
open MeasureTheory InformationTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

theorem survival_smul_bind_le (μ ν : Measure Ω) (K H : Ω → Measure E)
    (hK : Measurable K) (hH : Measurable H) (c b : ℝ≥0∞)
    (hinit : c • μ ≤ ν) (hrow : ∀ x, b • K x ≤ H x) :
    (c*b) • μ.bind K ≤ ν.bind H := by
  refine Measure.le_iff.mpr ?_
  intro s hs
  rw [Measure.smul_apply,Measure.bind_apply hs hK.aemeasurable,Measure.bind_apply hs hH.aemeasurable]
  change c*b*(∫⁻ x, K x s ∂μ) ≤ ∫⁻ x, H x s ∂ν
  calc
    _ = c*(∫⁻ x, b*(K x s) ∂μ) := by
      have hms : Measurable (fun x => K x s) := (Measure.measurable_coe hs).comp hK
      rw [lintegral_const_mul b hms,mul_assoc]
    _ ≤ c*(∫⁻ x, H x s ∂μ) :=
      mul_le_mul_of_nonneg_left (lintegral_mono (fun x => (hrow x) s)) bot_le
    _ = ∫⁻ x, H x s ∂c • μ := (lintegral_smul_measure c (fun x => H x s)).symm
    _ ≤ _ := lintegral_mono' hinit le_rfl

/-- Time-inhomogeneous chain, using rows zero through (n-1). -/
def rejectionEndpointLaw (start : Measure E) (rows : ℕ → E → Measure E) : ℕ → Measure E
  | 0 => start
  | n+1 => (rejectionEndpointLaw start rows n).bind (rows n)

theorem rejectionEndpointLaw_isProbabilityMeasure (start : Measure E) [IsProbabilityMeasure start]
    (rows : ℕ → E → Measure E) (hm : ∀ i, Measurable (rows i))
    (hp : ∀ i x, IsProbabilityMeasure (rows i x)) (n : ℕ) :
    IsProbabilityMeasure (rejectionEndpointLaw start rows n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure start)
  | succ n ih =>
    exact isProbabilityMeasure_bind (hm n).aemeasurable (Filter.Eventually.of_forall (hp n))

theorem survival_prod_smul_rejectionEndpointLaw_le (start : Measure E)
    (ideal capped : ℕ → E → Measure E) (hI : ∀ i, Measurable (ideal i))
    (hC : ∀ i, Measurable (capped i)) (r : ℕ → ℝ≥0∞)
    (hdom : ∀ i x, r i • ideal i x ≤ capped i x) (n : ℕ) :
    (∏ j ∈ Finset.range n, r j) • rejectionEndpointLaw start ideal n ≤
      rejectionEndpointLaw start capped n := by
  induction n with
  | zero => simp [rejectionEndpointLaw]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact survival_smul_bind_le _ _ _ _ (hI n) (hC n) _ (r n) ih (hdom n)

/-- Uniform lower bounds can be strictly larger at individual states. All
row errors are accumulated in log scale, before comparing the two endpoints. -/
theorem rejectionSchedule_forwardKL (P start : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure start] (ideal capped : ℕ → E → Measure E)
    (hI : ∀ i, Measurable (ideal i)) (hC : ∀ i, Measurable (capped i))
    (hpI : ∀ i x, IsProbabilityMeasure (ideal i x))
    (hpC : ∀ i x, IsProbabilityMeasure (capped i x))
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hdom : ∀ i x, ENNReal.ofReal (r i) • ideal i x ≤ capped i x) (n : ℕ)
    (hKL : klDiv P (rejectionEndpointLaw start ideal n) ≠ ∞) :
    klDiv P (rejectionEndpointLaw start capped n) ≠ ∞ ∧
    (klDiv P (rejectionEndpointLaw start capped n)).toReal ≤
      (klDiv P (rejectionEndpointLaw start ideal n)).toReal -
        ∑ j ∈ Finset.range n, Real.log (r j) := by
  let := rejectionEndpointLaw_isProbabilityMeasure start ideal hI hpI n
  let := rejectionEndpointLaw_isProbabilityMeasure start capped hC hpC n
  have hdom' := survival_prod_smul_rejectionEndpointLaw_le start ideal capped hI hC
    (fun i => ENNReal.ofReal (r i)) hdom n
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => (hr i).le)] at hdom'
  have hmain := forwardKL_of_surviving_mass P (rejectionEndpointLaw start ideal n)
    (rejectionEndpointLaw start capped n) (∏ j ∈ Finset.range n, r j)
    (Finset.prod_pos (fun i _ => hr i)) hdom' hKL
  rwa [Real.log_prod (fun i _ => (hr i).ne')] at hmain

/-- Applying finite independent-attempt rejection at each step yields the
row-order premise directly from the geometric exhaustion probabilities. -/
theorem cappedRejection_row_survival_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (fallback : E) (R : ℕ)
    (ha : Measurable accept) (hp : Measurable proposal)
    (hpos : μ (acceptanceEvent accept) ≠ 0)
    (e : ℝ) (he₀ : 0 ≤ e) (_he₁ : e ≤ 1)
    (he : μ (rejectionEvent accept)^R ≤ ENNReal.ofReal e) :
    ENNReal.ofReal (1-e) • normalizedAccepted μ accept proposal ≤
      outputLaw μ accept proposal fallback R := by
  have hw : ENNReal.ofReal (1-e) ≤ 1 - μ (rejectionEvent accept)^R := by
    rw [ENNReal.ofReal_sub 1 he₀,ENNReal.ofReal_one]
    exact tsub_le_tsub_left he _
  refine le_trans ?_ (survivingMass_smul_normalizedAccepted_le μ accept proposal fallback ha hp hpos R)
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hw bot_le

end SqrtDiffusion.Simulation
