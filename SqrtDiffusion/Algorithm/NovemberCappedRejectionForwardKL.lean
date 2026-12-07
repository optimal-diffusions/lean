import SqrtDiffusion.Probability.RareMixture
import SqrtDiffusion.Simulation.CappedRejectionTV
import Mathlib.MeasureTheory.Measure.Sub

/-! Forward KL under uniform measure domination. The positive surviving
mass in capped rejection dominates the exact accepted law even when the
exhaustion fallback is singular. -/
open MeasureTheory InformationTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- If the alternative output retains an (r)-fraction of the reference law,
finite forward KL increases by at most (-log r). Target and references
need not be mutually absolutely continuous. -/
theorem forwardKL_of_surviving_mass
    (P S T : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure S] [IsProbabilityMeasure T]
    (r : ℝ) (hr : 0 < r) (hdom : ENNReal.ofReal r • S ≤ T)
    (hK : klDiv P S ≠ ∞) :
    klDiv P T ≠ ∞ ∧
      (klDiv P T).toReal ≤ (klDiv P S).toReal - Real.log r := by
  let c := ENNReal.ofReal r
  let W := T - c • S
  let : IsFiniteMeasure (c • S) := S.smul_finite ENNReal.ofReal_ne_top
  let : IsFiniteMeasure W := isFiniteMeasure_of_le T Measure.sub_le
  have he : W+c • S=T := Measure.sub_add_cancel_of_le hdom
  obtain ⟨hPS,hiS⟩ := klDiv_ne_top_iff.mp hK
  have hPT : P ≪ T := (hPS.trans (Measure.absolutelyContinuous_smul
    (ENNReal.ofReal_pos.mpr hr).ne')).trans (Measure.absolutelyContinuous_of_le hdom)
  have hRN : ∀ᵐ z ∂P, r*(S.rnDeriv P z).toReal ≤ (T.rnDeriv P z).toReal := by
    filter_upwards [Measure.rnDeriv_add W (c • S) P,
      Measure.rnDeriv_smul_left_of_ne_top S P (r := c) ENNReal.ofReal_ne_top,
      Measure.rnDeriv_lt_top T P] with z hz hz' hzT
    change (W+c • S).rnDeriv P z = W.rnDeriv P z + (c • S).rnDeriv P z at hz
    change (c • S).rnDeriv P z = c * S.rnDeriv P z at hz'
    rw [he,hz'] at hz
    have hle : c*S.rnDeriv P z ≤ T.rnDeriv P z := by rw [hz]; exact le_add_of_nonneg_left bot_le
    simpa only [ENNReal.toReal_mul, c, ENNReal.toReal_ofReal hr.le] using ENNReal.toReal_mono hzT.ne hle
  have hLL : llr P T ≤ᵐ[P] fun z => llr P S z - Real.log r := by
    filter_upwards [Probability.llr_eq_neg_log_rnDeriv P T hPT,
      Probability.llr_eq_neg_log_rnDeriv P S hPS,hRN,Measure.rnDeriv_pos' hPS,
      Measure.rnDeriv_lt_top S P] with z hT hS h hz hz'
    have hp := ENNReal.toReal_pos hz.ne' hz'.ne
    have hlog := Real.log_le_log (mul_pos hr hp) h
    rw [Real.log_mul hr.ne' hp.ne'] at hlog
    rw [hT,hS]
    linarith only [hlog]
  have hiT : Integrable (llr P T) P := integrable_of_le_of_le
    (measurable_llr _ _).aestronglyMeasurable (Probability.one_sub_rnDeriv_le_llr P T hPT) hLL
    ((integrable_const 1).sub (Probability.integrable_toReal_rnDeriv P T)) (hiS.sub (integrable_const _))
  refine ⟨klDiv_ne_top hPT hiT,?_⟩
  have hi := integral_mono_ae hiT (hiS.sub (integrable_const _)) hLL
  change (∫ x, llr P T x ∂P) ≤ ∫ x, llr P S x - Real.log r ∂P at hi
  simpa only [toReal_klDiv hPT hiT,toReal_klDiv hPS hiS,probReal_univ,
    add_sub_cancel_right, integral_sub hiS (integrable_const (Real.log r)),
    integral_const, smul_eq_mul, one_mul] using hi

theorem survivingMass_smul_normalizedAccepted_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (accept : Ω → Bool) (proposal : Ω → E) (fallback : E)
    (haccept : Measurable accept) (hproposal : Measurable proposal)
    (hmass : μ (acceptanceEvent accept) ≠ 0) (R : ℕ) :
    (1 - μ (rejectionEvent accept)^R) • normalizedAccepted μ accept proposal ≤
      outputLaw μ accept proposal fallback R := by
  rw [outputLaw_eq_mixture μ accept proposal fallback haccept hproposal hmass R]
  exact Measure.le_add_right le_rfl

/-- The original mass of exhausted attempts is included in the simulated
output; the stated loss is finite whenever at least some mass survives. -/
theorem cappedRejection_forwardKL (P : Measure E) [IsProbabilityMeasure P]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (accept : Ω → Bool) (proposal : Ω → E)
    (fallback : E) (haccept : Measurable accept) (hproposal : Measurable proposal)
    (hmass : μ (acceptanceEvent accept) ≠ 0) (R : ℕ)
    (hSurv : μ (rejectionEvent accept)^R < 1)
    (hK : klDiv P (normalizedAccepted μ accept proposal) ≠ ∞) :
    klDiv P (outputLaw μ accept proposal fallback R) ≠ ∞ ∧
    (klDiv P (outputLaw μ accept proposal fallback R)).toReal ≤
      (klDiv P (normalizedAccepted μ accept proposal)).toReal -
        Real.log (1-(μ (rejectionEvent accept)^R).toReal) := by
  let := normalizedAccepted_isProbabilityMeasure μ accept proposal hproposal hmass
  let q := μ (rejectionEvent accept)^R
  have hq : 0 < (1-q).toReal := ENNReal.toReal_pos (tsub_pos_of_lt hSurv).ne' (by finiteness)
  have hdom := survivingMass_smul_normalizedAccepted_le μ accept proposal fallback haccept hproposal hmass R
  have hu : ENNReal.ofReal (1-q).toReal = 1-q := ENNReal.ofReal_toReal (by finiteness)
  have hh := forwardKL_of_surviving_mass P (normalizedAccepted μ accept proposal)
    (outputLaw μ accept proposal fallback R) (1-q).toReal hq (by rw [hu]; exact hdom) hK
  simpa only [ENNReal.toReal_sub_of_le hSurv.le ENNReal.one_ne_top, ENNReal.toReal_one,q] using hh

end SqrtDiffusion.Simulation
