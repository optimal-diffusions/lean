import DiffusionLower.Model.PositiveQueries
import DiffusionLower.Smoothness.SmoothClass

/-!
# Pointwise and quantitative score promises of the revised lower manuscript

The additional limits concern the class of inputs, not the legal query
domain. A sampler may still use an arbitrary positive variance below delta.
The old Borel field and the physical score-error integral are unchanged.
-/

noncomputable section
open MeasureTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower
variable {d : ℕ} {D δ esc : ℝ}

def PointwiseScoreOn (I : Input d D δ esc) : Prop :=
  ∀ t, δ ≤ t → ∀ x : Euc d, Real.sqrt t * ‖I.field t x - exactScore I.prior t x‖ ≤ esc

/-- A literal global spatial Lipschitz bound at each variance at least δ. -/
def SpatialLipschitzOn (δ bound : ℝ) (s : Field d) : Prop :=
  ∀ t, δ ≤ t → ∀ x y : Euc d, ‖s t x - s t y‖ ≤ bound * ‖x-y‖

/-- Equation (2.3): joint smoothness and the printed quantitative cap on the
approximate score only. -/
def revisedApproxScoreClass (d : ℕ) (D δ esc C : ℝ) : Set (Input d D δ esc) :=
  {I | IsSmoothField d I.field ∧ SpatialLipschitzOn δ (C * d / δ) I.field}

/-- Equation (2.4): the same cap on the exact and approximate scores. -/
def revisedBothScoresClass (d : ℕ) (D δ esc C : ℝ) : Set (Input d D δ esc) :=
  {I | I ∈ revisedApproxScoreClass d D δ esc C ∧
    SpatialLipschitzOn δ (C * d / δ) (exactScore I.prior)}

/-- Theorem 3.1's genuinely pointwise class; the simultaneous restriction is
its intersection with revisedBothScoresClass. -/
def revisedPointwiseClass (d : ℕ) (D δ esc : ℝ) : Set (Input d D δ esc) :=
  {I | PointwiseScoreOn I}

section Risks
variable {Ω : Type*} [MeasurableSpace Ω]
  (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
  (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))

def positiveTVOn : ℝ :=
  ⨆ I : S, totalVariationDistance I.val.target (positiveOutput A μ I.val)

def positiveSquaredHellingerOn : ℝ :=
  ⨆ I : S, squaredHellinger I.val.target (positiveOutput A μ I.val)

theorem positive_tv_le_on (I : S) :
    totalVariationDistance I.val.target (positiveOutput A μ I.val) ≤ positiveTVOn A μ S := by
  refine le_ciSup (f := fun J : S =>
    totalVariationDistance J.val.target (positiveOutput A μ J.val)) ?_ I
  exact ⟨1, by rintro _ ⟨J, rfl⟩; exact totalVariationDistance_le_one _ _⟩

theorem positive_squaredHellinger_le_on (I : S) :
    squaredHellinger I.val.target (positiveOutput A μ I.val) ≤
      positiveSquaredHellingerOn A μ S := by
  refine le_ciSup (f := fun J : S =>
    squaredHellinger J.val.target (positiveOutput A μ J.val)) ?_ I
  exact ⟨2, by rintro _ ⟨J, rfl⟩; exact squaredHellinger_le_two _ _⟩

end Risks
end DiffusionLower
