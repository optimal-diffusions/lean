import DiffusionLower.Model.Basic
import DiffusionLower.Reduction.ReferenceMass
import SqrtDiffusion.Probability.TotalVariation
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# The admissible class and the uniform risks

Source: `main_lower.tex`, Section 2.1: Assumptions `ass:data` and `ass:score`,
the class `P_{d,d⋆,δ}` of `eq:intrinsic-dimension`, and the uniform expected
query count and KL risks of `eq:risk`.

An *input* is an admissible prior together with an admissible field.  The
algorithm knows `d`, `d⋆`, `δ`, `ε_sc` and the promises, and receives the field
only through evaluations; this is exactly the `Algorithm` of
`DiffusionLower.Model.Algorithm` run on `Field.onQueries`.

The intrinsic dimension `dim_δ(π)` is `SqrtDiffusion.Channel.intrinsicDimension`,
which is `eq:intrinsic-dimension` verbatim.
-/

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace DiffusionLower

variable {d : ℕ}

/-- Assumption `ass:data` together with the covering promise of
`eq:intrinsic-dimension`: `π ∈ P_{d,d⋆,δ}`. -/
structure IsAdmissiblePrior (d : ℕ) (dstar δ : ℝ) (π : Measure (Euc d)) : Prop where
  isProbability : IsProbabilityMeasure π
  second_moment : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂π ≤ (d : ℝ≥0∞)
  intrinsic : SqrtDiffusion.Channel.intrinsicDimension d δ π.support ≤ dstar

/-- Assumption `ass:score`, `eq:score-assumption`: the field is fixed, jointly
measurable, and has normalized squared error at most `ε_sc²` at every noise
variance at least `δ`. -/
structure IsAdmissibleField (d : ℕ) (δ esc : ℝ) (π : Measure (Euc d)) (s : Field d) : Prop where
  measurable : Measurable fun q : Query d => s q.1 q.2
  score_error : ∀ t, δ ≤ t →
    ENNReal.ofReal t *
        ∫⁻ x, ENNReal.ofReal (‖s t x - exactScore π t x‖ ^ 2) ∂(smoothed π t)
      ≤ ENNReal.ofReal (esc ^ 2)

/-- An admissible input: a prior in the class with a field obeying the advertised
tolerance. -/
structure Input (d : ℕ) (dstar δ esc : ℝ) where
  prior : Measure (Euc d)
  field : Field d
  prior_ok : IsAdmissiblePrior d dstar δ prior
  field_ok : IsAdmissibleField d δ esc prior field

namespace Input

variable {dstar δ esc : ℝ}

instance isProbabilityMeasure_prior (I : Input d dstar δ esc) :
    IsProbabilityMeasure I.prior := I.prior_ok.isProbability

/-- The sampling target `π_δ`. -/
noncomputable def target (I : Input d dstar δ esc) : Measure (Euc d) := smoothed I.prior δ

instance isProbabilityMeasure_target (I : Input d dstar δ esc) :
    IsProbabilityMeasure I.target :=
  isProbabilityMeasure_smoothed _ _

/-- The oracle the algorithm sees. -/
def oracle (I : Input d dstar δ esc) : Query d → Euc d := I.field.onQueries

theorem measurable_oracle (I : Input d dstar δ esc) : Measurable I.oracle :=
  I.field_ok.measurable

end Input

section Risks

variable {Ω : Type*} [MeasurableSpace Ω]
variable (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) (dstar δ esc : ℝ)

/-- The output law `𝖰_{π,ŝ}`, averaging all of the algorithm's private
randomness including its stopping decisions. -/
noncomputable def outputLaw {dstar δ esc : ℝ} (I : Input d dstar δ esc) : Measure (Euc d) :=
  μ.map (A.result I.oracle)

instance isProbabilityMeasure_outputLaw [IsProbabilityMeasure μ] {dstar δ esc : ℝ}
    (I : Input d dstar δ esc) : IsProbabilityMeasure (outputLaw A μ I) :=
  (Measure.isProbabilityMeasure_map_iff
    (A.measurable_result' I.measurable_oracle).aemeasurable).2 inferInstance

/-- `q(𝒜)` of `eq:risk`: the uniform expected number of score evaluations. -/
noncomputable def uniformCount : ℝ≥0∞ :=
  ⨆ I : Input d dstar δ esc, A.expectedCount I.oracle μ

/-- `r_→(𝒜)` of `eq:risk`. -/
noncomputable def uniformForwardKL : ℝ≥0∞ :=
  ⨆ I : Input d dstar δ esc, klDiv I.target (outputLaw A μ I)

/-- `r_←(𝒜)` of `eq:risk`. -/
noncomputable def uniformReverseKL : ℝ≥0∞ :=
  ⨆ I : Input d dstar δ esc, klDiv (outputLaw A μ I) I.target

theorem expectedCount_le_uniformCount (I : Input d dstar δ esc) :
    A.expectedCount I.oracle μ ≤ uniformCount A μ dstar δ esc :=
  le_iSup (fun J : Input d dstar δ esc => A.expectedCount J.oracle μ) I

theorem forwardKL_le_uniform (I : Input d dstar δ esc) :
    klDiv I.target (outputLaw A μ I) ≤ uniformForwardKL A μ dstar δ esc :=
  le_iSup (fun J : Input d dstar δ esc => klDiv J.target (outputLaw A μ J)) I

theorem reverseKL_le_uniform (I : Input d dstar δ esc) :
    klDiv (outputLaw A μ I) I.target ≤ uniformReverseKL A μ dstar δ esc :=
  le_iSup (fun J : Input d dstar δ esc => klDiv (outputLaw A μ J) J.target) I

/-- The uniform terminal total-variation error. -/
noncomputable def uniformTV [IsProbabilityMeasure μ] : ℝ :=
  ⨆ I : Input d dstar δ esc,
    SqrtDiffusion.totalVariationDistance I.target (outputLaw A μ I)

theorem tv_le_uniformTV [IsProbabilityMeasure μ] (I : Input d dstar δ esc) :
    SqrtDiffusion.totalVariationDistance I.target (outputLaw A μ I)
      ≤ uniformTV A μ dstar δ esc := by
  refine le_ciSup (f := fun J : Input d dstar δ esc =>
    SqrtDiffusion.totalVariationDistance J.target (outputLaw A μ J)) ?_ I
  exact ⟨1, by rintro r ⟨J, rfl⟩; exact SqrtDiffusion.totalVariationDistance_le_one _ _⟩

/-- The algorithm terminates almost surely on every admissible input. -/
def TerminatesAS : Prop :=
  ∀ I : Input d dstar δ esc, μ {ω : Ω | A.Halts I.oracle ω}ᶜ = 0

end Risks

end DiffusionLower
