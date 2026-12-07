import DiffusionLower.Model.RevisedPositiveOptimal
import DiffusionLower.Model.RevisedPositiveRestriction
import DiffusionLower.Model.OptimalCount

/-! Exact positive simulation of any total-address upper-bound sampler.

Negative or zero addresses are redirected to one fixed positive query and
charged exactly once. In the proof, the old algorithm sees a fixed admissible
extension that has that same value at every nonpositive address.
-/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower
noncomputable section

variable {d : ℕ} {D δ esc : ℝ}

def Input.canonicalExtendedField (I : Input d D δ esc) : Field d :=
  fun t x => I.positiveOracle (positiveAddress (t,x))

def Input.canonicalExtension (hδ : 0 < δ) (I : Input d D δ esc) : Input d D δ esc where
  prior := I.prior
  field := I.canonicalExtendedField
  prior_ok := I.prior_ok
  field_ok := by
    refine ⟨I.measurable_positiveOracle.comp measurable_positiveAddress,?_⟩
    intro t ht
    have hx : ∀ x : Euc d, I.canonicalExtendedField t x = I.field t x := by
      intro x
      rw [Input.canonicalExtendedField,positiveAddress,dite_eq_left (hδ.trans_le ht)]
      rfl
    simpa only [hx] using I.field_ok.score_error t ht

variable {Ω : Type*} [MeasurableSpace Ω]
  (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω)
  (hδ : 0 < δ) (I : Input d D δ esc)

theorem canonicalExtension_output_eq :
    positiveOutput A.restrictPositive μ I = outputLaw A μ (I.canonicalExtension hδ) := rfl

theorem canonicalExtension_count_eq :
    A.restrictPositive.expectedCount I.positiveOracle μ = A.expectedCount (I.canonicalExtension hδ).oracle μ := rfl

theorem canonicalExtension_halts_eq (ω : Ω) :
    A.restrictPositive.Halts I.positiveOracle ω ↔ A.Halts (I.canonicalExtension hδ).oracle ω := Iff.rfl

variable (S : Set (Input d D δ esc))

include hδ in
theorem canonicalExtension_terminates (hA : TerminatesAS A μ D δ esc) :
    positiveTerminatesOn A.restrictPositive μ S := by
  intro J
  exact hA (J.val.canonicalExtension hδ)

include hδ in
theorem canonicalExtension_count_le :
    positiveCountOn A.restrictPositive μ S ≤ uniformCount A μ D δ esc := by
  apply iSup_le
  intro J
  rw [canonicalExtension_count_eq A μ hδ]
  exact expectedCount_le_uniformCount A μ D δ esc (J.val.canonicalExtension hδ)


include hδ in
theorem canonicalExtension_forward_le :
    positiveForwardKLOn A.restrictPositive μ S ≤ uniformForwardKL A μ D δ esc := by
  apply iSup_le
  intro J
  exact le_iSup
    (fun K : Input d D δ esc => InformationTheory.klDiv K.target (outputLaw A μ K))
    (J.val.canonicalExtension hδ)

universe u

/-- The current positive-query optimum cannot exceed the total-address
optimum of a fully verified legacy companion. -/
theorem positive_optimum_le_total_optimum (S : Set (Input d D δ esc)) (hδ : 0 < δ) (eps : ℝ) :
    positiveForwardOptimalCount.{u} S eps ≤ forwardOptimalCount.{u} d D δ esc eps := by
  apply le_sInf
  rintro _ ⟨Ω,mΩ,ν,hν,B,hterm,hKL,rfl⟩
  let _ := mΩ
  let _ := hν
  apply (positiveForwardOptimalCount_le S eps Ω B.restrictPositive ν
    (canonicalExtension_terminates B ν hδ S hterm)
    ((canonicalExtension_forward_le B ν hδ S).trans hKL)).trans
  exact canonicalExtension_count_le B ν hδ S

end
end DiffusionLower
