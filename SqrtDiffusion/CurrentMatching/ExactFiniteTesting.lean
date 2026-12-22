import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A measurable least-maximizer decoder for four finite likelihoods,
with the exact product-affinity error estimate used by preprocessing. -/
noncomputable section
open MeasureTheory Real
open scoped BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactFiniteTesting

def choose01 (s : Fin 4 → ℝ) : Fin 4 := if s 0 < s 1 then 1 else 0
def choose23 (s : Fin 4 → ℝ) : Fin 4 := if s 2 < s 3 then 3 else 2

def decode (s : Fin 4 → ℝ) : Fin 4 :=
  if max (s 0) (s 1) < max (s 2) (s 3) then choose23 s else choose01 s

theorem measurable_decode : Measurable decode := by
  have h01 : Measurable choose01 := Measurable.ite
    (measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)) measurable_const measurable_const
  have h23 : Measurable choose23 := Measurable.ite
    (measurableSet_lt (measurable_pi_apply 2) (measurable_pi_apply 3)) measurable_const measurable_const
  exact Measurable.ite (measurableSet_lt
    ((measurable_pi_apply 0).max (measurable_pi_apply 1))
    ((measurable_pi_apply 2).max (measurable_pi_apply 3))) h23 h01

theorem decoded_likelihood (s : Fin 4 → ℝ) : s (decode s) = max (max (s 0) (s 1)) (max (s 2) (s 3)) := by
  have h01 : s (choose01 s) = max (s 0) (s 1) := by
    unfold choose01
    split_ifs with h
    · exact (max_eq_right h.le).symm
    · exact (max_eq_left (not_lt.mp h)).symm
  have h23 : s (choose23 s) = max (s 2) (s 3) := by
    unfold choose23
    split_ifs with h
    · exact (max_eq_right h.le).symm
    · exact (max_eq_left (not_lt.mp h)).symm
  unfold decode
  split_ifs with h
  · exact h23.trans (max_eq_right h.le).symm
  · exact h01.trans (max_eq_left (not_lt.mp h)).symm

theorem le_decoded_likelihood (s : Fin 4 → ℝ) (i : Fin 4) : s i ≤ s (decode s) := by
  rw [decoded_likelihood s]
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

def likelihood {A : Type*} (J : ℕ) (p : A → ℝ) (z : Fin J → A) : ℝ := ∏ j, p (z j)
def affinity {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ := ∑ a, sqrt (p a*q a)

private theorem sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i∈s, 0 ≤ f i) :
    sqrt (∏ i∈s, f i) = ∏ i∈s, sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,sqrt_mul (hf a (by simp)),ih (fun i hi => hf i (by simp [hi]))]

theorem product_affinity {A : Type*} [Fintype A] (J : ℕ) (p q : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    affinity (likelihood J p) (likelihood J q) = (affinity p q)^J := by
  classical
  unfold affinity likelihood
  simp_rw [← Finset.prod_mul_distrib,sqrt_prod _ _ (fun j _ => mul_nonneg (hp _) (hq _))]
  simpa using (Fintype.prod_sum (fun (_ : Fin J) (a : A) => sqrt (p a*q a))).symm

theorem likelihood_nonneg {A : Type*} (J : ℕ) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (z : Fin J → A) :
    0 ≤ likelihood J p z := Finset.prod_nonneg fun j _ => hp (z j)

theorem decoder_error_bound {A : Type*} [Fintype A] (J : ℕ) (p : Fin 4 → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (i : Fin 4) :
    (∑ z : Fin J → A, if decode (fun k => likelihood J (p k) z) ≠ i then likelihood J (p i) z else 0) ≤
      ∑ k ∈ Finset.univ.erase i, (affinity (p i) (p k))^J := by
  classical
  have hpoint (z : Fin J → A) :
      (if decode (fun k => likelihood J (p k) z) ≠ i then likelihood J (p i) z else 0) ≤
        ∑ k ∈ Finset.univ.erase i, sqrt (likelihood J (p i) z*likelihood J (p k) z) := by
    by_cases he : decode (fun k => likelihood J (p k) z) = i
    · rw [ite_eq_right (not_not.mpr he)]
      exact Finset.sum_nonneg fun _ _ => sqrt_nonneg _
    · rw [ite_eq_left he]
      let k := decode (fun k => likelihood J (p k) z)
      have hm : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩
      have hlik := le_decoded_likelihood (fun k => likelihood J (p k) z) i
      have hsqrt : likelihood J (p i) z ≤ sqrt (likelihood J (p i) z*likelihood J (p k) z) := by
        apply (Real.le_sqrt (likelihood_nonneg J (hp i) z)
          (mul_nonneg (likelihood_nonneg J (hp i) z) (likelihood_nonneg J (hp k) z))).2
        simpa only [pow_two] using mul_le_mul_of_nonneg_left hlik (likelihood_nonneg J (hp i) z)
      exact hsqrt.trans (Finset.single_le_sum (f:=fun j => sqrt (likelihood J (p i) z*likelihood J (p j) z))
        (fun _ _ => sqrt_nonneg _) hm)
  have hsum := Finset.sum_le_sum (fun z (_ : z∈Finset.univ) => hpoint z)
  apply hsum.trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _hk
  exact product_affinity J (p i) (p k) (hp i) (hp k)

end SqrtDiffusion.CurrentMatching.ExactFiniteTesting
