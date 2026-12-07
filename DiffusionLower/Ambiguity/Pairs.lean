import DiffusionLower.Model.Class
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# Actual finite rare-pair priors

The carrier and weights implement `con:rare-pairs` in `main_lower.tex`.
The index `j : Fin n` denotes the manuscript's pair `j+1`.  No separation
hypothesis is needed for normalization or the finite atomic integral formulas.
-/

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Ambiguity

abbrev Atom (n : ℕ) := Option (Fin n × Bool)

/-- `false` is the negative atom, and `true` the positive atom. -/
def sign : Bool → ℝ
  | false => -1
  | true => 1

@[simp] theorem sign_false : sign false = -1 := rfl
@[simp] theorem sign_true : sign true = 1 := rfl
@[simp] theorem abs_sign (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]
@[simp] theorem sign_sq (s : Bool) : sign s ^ 2 = 1 := by cases s <;> norm_num [sign]

/-- Source weights, with signed tilt `α`; the opposite target uses `-α`. -/
noncomputable def weight {n : ℕ} (β α : ℝ) : Atom n → ℝ
  | none => 1 - β
  | some (_, s) => β / (2 * n) * (1 + α * sign s)

@[simp] theorem weight_none {n : ℕ} (β α : ℝ) : weight (n := n) β α none = 1 - β := rfl
@[simp] theorem weight_some {n : ℕ} (β α : ℝ) (j : Fin n) (s : Bool) :
    weight β α (some (j, s)) = β / (2 * n) * (1 + α * sign s) := rfl

 theorem weight_nonneg {n : ℕ} {β α : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα : |α| ≤ 1) (i : Atom n) : 0 ≤ weight β α i := by
  cases i with
  | none => simp only [weight_none]; linarith
  | some p =>
    rcases p with ⟨j,s⟩
    have ha := abs_le.mp hα
    cases s <;> simp only [weight_some, sign_false, sign_true] <;>
      apply mul_nonneg (by positivity) <;> linarith

 theorem sum_weight {n : ℕ} (hn : 0 < n) (β α : ℝ) :
    ∑ i : Atom n, weight β α i = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    weight_none, weight_some, sign_false, sign_true]
  have hp : β / (2 * n) * (1 + α * 1) + β / (2 * n) * (1 + α * -1) = β / n := by
    field_simp
    ring
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Embed the construction's line into the first ambient coordinate. -/
def line {d : ℕ} (hd : 0 < d) (x : ℝ) : Euc d := PiLp.single 2 ⟨0, hd⟩ x

@[simp] theorem norm_line {d : ℕ} (hd : 0 < d) (x : ℝ) : ‖line hd x‖ = |x| := by
  simp [line, Real.norm_eq_abs]

/-- Actual atom positions, with arbitrary radii for subsequent specialization. -/
def location {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ) : Atom n → Euc d
  | none => 0
  | some (j,s) => line hd (((j.val : ℝ) + 1) * R + sign s * radii j)

@[simp] theorem location_none {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ) :
    location hd R radii none = 0 := rfl
@[simp] theorem location_some {d n : ℕ} (hd : 0 < d) (R : ℝ)
    (radii : Fin n → ℝ) (j : Fin n) (s : Bool) :
    location hd R radii (some (j,s)) =
      line hd (((j.val : ℝ) + 1) * R + sign s * radii j) := rfl

/-- The actual atomic prior, including its background atom. -/
noncomputable def prior {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ)
    (β α : ℝ) : Measure (Euc d) :=
  ∑ i : Atom n, ENNReal.ofReal (weight β α i) • Measure.dirac (location hd R radii i)

 theorem prior_univ {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (R : ℝ)
    (radii : Fin n → ℝ) {β α : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1) :
    prior hd R radii β α Set.univ = 1 := by
  simp only [prior, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => weight_nonneg hβ hβ1 hα i), sum_weight hn]
  simp

 theorem prior_isProbabilityMeasure {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (R : ℝ)
    (radii : Fin n → ℝ) {β α : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1) :
    IsProbabilityMeasure (prior hd R radii β α) :=
  ⟨prior_univ hd hn R radii hβ hβ1 hα⟩

 theorem lintegral_prior {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ)
    (β α : ℝ) (f : Euc d → ℝ≥0∞) :
    ∫⁻ x, f x ∂prior hd R radii β α =
      ∑ i : Atom n, ENNReal.ofReal (weight β α i) * f (location hd R radii i) := by
  simp [prior, lintegral_finsetSum_measure, lintegral_smul_measure]

 theorem integrable_prior {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ)
    (β α : ℝ) (f : Euc d → ℝ) : Integrable f (prior hd R radii β α) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure (by simp)

 theorem integral_prior {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ)
    {β α : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1) (f : Euc d → ℝ) :
    ∫ x, f x ∂prior hd R radii β α =
      ∑ i : Atom n, weight β α i * f (location hd R radii i) := by
  unfold prior
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    congr 1
    ext i
    rw [ENNReal.toReal_ofReal (weight_nonneg hβ hβ1 hα i)]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

 theorem prior_add_opposite {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ)
    {β α : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1) :
    prior hd R radii β α + prior hd R radii β (-α) =
      (2 : ℝ≥0∞) • prior hd R radii β 0 := by
  classical
  unfold prior
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul, smul_smul]
  congr 1
  rw [← ENNReal.ofReal_add (weight_nonneg hβ hβ1 hα i)
    (weight_nonneg hβ hβ1 (by simpa using hα) i)]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  cases i with
  | none => simp only [weight_none]; ring
  | some p => rcases p with ⟨j,s⟩; simp only [weight_some]; ring

/-- The unbiased prior is literally the midpoint of the two source targets. -/
 theorem prior_midpoint {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ)
    {β α : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1) :
    (1 / 2 : ℝ≥0∞) • prior hd R radii β α +
      (1 / 2 : ℝ≥0∞) • prior hd R radii β (-α) = prior hd R radii β 0 := by
  rw [← smul_add, prior_add_opposite hd R radii hβ hβ1 hα, smul_smul]
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]

 theorem support_prior_subset {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ)
    (β α : ℝ) : (prior hd R radii β α).support ⊆ Set.range (location hd R radii) := by
  classical
  apply Measure.support_subset_of_isClosed (Set.finite_range _).isClosed
  rw [mem_ae_iff]
  simp only [prior, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.dirac_apply' _ ((Set.finite_range _).measurableSet.compl)]
  simp

 theorem finite_support_prior {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ)
    (β α : ℝ) : (prior hd R radii β α).support.Finite :=
  (Set.finite_range _).subset (support_prior_subset hd R radii β α)

/-- The rare component, rather than total mass, pays for the atom radius. -/
 theorem second_moment_prior_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (R : ℝ) (radii : Fin n → ℝ) {β α M : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα : |α| ≤ 1) (_hM : 0 ≤ M)
    (hbound : ∀ j s, ‖location hd R radii (some (j,s))‖ ≤ M) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior hd R radii β α ≤ ENNReal.ofReal (β * M ^ 2) := by
  rw [lintegral_prior]
  simp only [Fintype.sum_option, location_none, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ENNReal.ofReal_zero, mul_zero, zero_add]
  calc
    _ ≤ ∑ i : Fin n × Bool, ENNReal.ofReal (weight β α (some i)) * ENNReal.ofReal (M ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      gcongr
      exact hbound i.1 i.2
    _ = ENNReal.ofReal (β * M ^ 2) := by
      rw [← Finset.sum_mul]
      have hs : ∑ i : Fin n × Bool, weight β α (some i) = β := by
        have h := sum_weight hn β α
        simp only [Fintype.sum_option, weight_none] at h
        linarith
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => weight_nonneg hβ hβ1 hα _), hs,
        ENNReal.ofReal_mul hβ]

end DiffusionLower.Ambiguity
