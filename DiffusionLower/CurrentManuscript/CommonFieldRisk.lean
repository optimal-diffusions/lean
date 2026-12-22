import DiffusionLower.CurrentManuscript.TailPairRisks
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A shared common-output predicate for sequential samplers and arbitrary functions of an entire field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

def PairTVGuarantee {d : ℕ} {D δ esc : ℝ} (S : Set (Input d D δ esc)) (ε : ℝ) : Prop :=
  ∀ P Q, P ∈ S → Q ∈ S → P.field=Q.field → ∃ M : ProbabilityMeasure (Euc d),
    SqrtDiffusion.totalVariationDistance P.target (M : Measure (Euc d)) ≤ ε ∧
      SqrtDiffusion.totalVariationDistance Q.target (M : Measure (Euc d)) ≤ ε

def PairHellingerGuarantee {d : ℕ} {D δ esc : ℝ} (S : Set (Input d D δ esc)) (ε : ℝ) : Prop :=
  ∀ P Q, P ∈ S → Q ∈ S → P.field=Q.field → ∃ M : ProbabilityMeasure (Euc d),
    SqrtDiffusion.squaredHellinger P.target (M : Measure (Euc d)) ≤ ε^2 ∧
      SqrtDiffusion.squaredHellinger Q.target (M : Measure (Euc d)) ≤ ε^2

theorem pairTVGuarantee_of_field_function {d : ℕ} {D δ esc ε : ℝ}
    (F : Field d → ProbabilityMeasure (Euc d)) (S : Set (Input d D δ esc))
    (hF : ∀ I ∈ S, SqrtDiffusion.totalVariationDistance I.target (F I.field : Measure (Euc d)) ≤ ε) :
    PairTVGuarantee S ε := by
  intro P Q hP hQ hsame
  refine ⟨F P.field,hF P hP,?_⟩
  simpa only [hsame] using hF Q hQ

theorem pairHellingerGuarantee_of_field_function {d : ℕ} {D δ esc ε : ℝ}
    (F : Field d → ProbabilityMeasure (Euc d)) (S : Set (Input d D δ esc))
    (hF : ∀ I ∈ S, SqrtDiffusion.squaredHellinger I.target (F I.field : Measure (Euc d)) ≤ ε^2) :
    PairHellingerGuarantee S ε := by
  intro P Q hP hQ hsame
  refine ⟨F P.field,hF P hP,?_⟩
  simpa only [hsame] using hF Q hQ

theorem PairTVGuarantee.tail_relation {d : ℕ} {δ esc β h ε : ℝ}
    (S : Set (Input d d δ esc)) (hG : PairTVGuarantee S ε) (W : CurrentTailPair d δ esc β h)
    (hP : W.P ∈ S) (hQ : W.Q ∈ S) : h*β ≤ 16*ε := by
  obtain ⟨M,hPout,hQout⟩ := hG W.P W.Q hP hQ W.same
  exact W.common_output_tv (M : Measure (Euc d)) hPout hQout

theorem PairHellingerGuarantee.tail_relation {d : ℕ} {δ esc β h ε : ℝ}
    (S : Set (Input d d δ esc)) (hG : PairHellingerGuarantee S ε) (W : CurrentTailPair d δ esc β h)
    (hβ : 0 < β) (hh : 0 ≤ h) (hε : 0 ≤ ε) (hP : W.P ∈ S) (hQ : W.Q ∈ S) :
    h^2*β ≤ 3072*ε^2 := by
  obtain ⟨M,hPout,hQout⟩ := hG W.P W.Q hP hQ W.same
  exact W.common_output_hellinger hβ hh hε (M : Measure (Euc d)) hPout hQout

end DiffusionLower.CurrentManuscript
