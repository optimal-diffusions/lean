import SqrtDiffusion.CurrentMatching.ExactFiniteAffinity
import Mathlib.Analysis.SpecificLimits.Basic

/-! A fixed repetition count amplifies any fixed finite TV separation into
a four-way classification error at most one sixteenth. -/
noncomputable section
open MeasureTheory Real
open scoped BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactFiniteTesting

theorem decoder_uniform_error_bound {A : Type*} [Fintype A] (J : ℕ) (p : Fin 4 → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) {a : ℝ}
    (hAffinity : ∀ i k, i ≠ k → affinity (p i) (p k) ≤ a) (i : Fin 4) :
    (∑ z : Fin J → A, if decode (fun k => likelihood J (p k) z) ≠ i then likelihood J (p i) z else 0) ≤
      3*a^J := by
  classical
  apply (decoder_error_bound J p hp i).trans
  calc
    _ ≤ ∑ _k ∈ Finset.univ.erase i, a^J := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sqrt_nonneg _))
        (hAffinity i k (Finset.ne_of_mem_erase hk).symm) J
    _ = _ := by simp

theorem exists_fixed_repetition {a : ℝ} (ha : a < 1) :
    ∃ J : ℕ, 0 < J ∧ 3*a^J ≤ 1/16 := by
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/48) ha
  have hpos : 0 < J := by
    by_contra hh
    have hzero : J = 0 := by omega
    subst J
    norm_num at hJ
  exact ⟨J,hpos,by linarith⟩

theorem fixed_repetition_of_TV_gap {gap : ℝ} (hgap : 0 < gap) :
    ∃ J : ℕ, 0 < J ∧ ∀ {A : Type*} [Fintype A] (p : Fin 4 → A → ℝ),
      (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a, p i a = 1) →
      (∀ i k, i ≠ k → gap ≤ variation (p i) (p k)) →
      ∀ i, (∑ z : Fin J → A,
        if decode (fun k => likelihood J (p k) z) ≠ i then likelihood J (p i) z else 0) ≤ 1/16 := by
  obtain ⟨J,hJ,herr⟩ := exists_fixed_repetition (by nlinarith [sq_pos_of_pos hgap] : 1-gap^2/2 < 1)
  refine ⟨J,hJ,?_⟩
  intro A _ p hp hP hsep i
  apply (decoder_uniform_error_bound J p hp ?_ i).trans herr
  intro j k hjk
  exact affinity_of_variation_gap (p j) (p k) (hp j) (hp k) (hP j) (hP k) hgap.le (hsep j k hjk)

end SqrtDiffusion.CurrentMatching.ExactFiniteTesting
