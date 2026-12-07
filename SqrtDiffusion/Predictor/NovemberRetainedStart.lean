import SqrtDiffusion.Predictor.NovemberPicardPathModulus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Exact chronological retention and the finite-net reduction for the November predictor.
The fixed-time Gaussian transport budget is a separate premise of the mass bound. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {X T : Type*}

/-- At index zero nothing has been tested. At index `n+1` the input of
iterate `n` is tested on the whole domain. -/
def retainedStart (initial : Set X) (D : Set T) (score : ℕ → T → X → ℝ)
    (cut : ℝ) : ℕ → Set X
  | 0 => initial
  | n+1 => retainedStart initial D score cut n ∩ {x | ∀ t ∈ D, score n t x ≤ cut}

theorem retainedStart_succ_subset (initial : Set X) (D : Set T)
    (score : ℕ → T → X → ℝ) (cut : ℝ) (n : ℕ) :
    retainedStart initial D score cut (n+1) ⊆ retainedStart initial D score cut n :=
  inter_subset_left

theorem retainedStart_subset_initial (initial : Set X) (D : Set T)
    (score : ℕ → T → X → ℝ) (cut : ℝ) (n : ℕ) :
    retainedStart initial D score cut n ⊆ initial := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact (retainedStart_succ_subset initial D score cut n).trans ih

theorem retainedStart_sublevel (initial : Set X) (D : Set T)
    (score : ℕ → T → X → ℝ) (cut : ℝ) {n k : ℕ} (hk : k < n)
    {x : X} (hx : x ∈ retainedStart initial D score cut n) :
    ∀ t ∈ D, score k t x ≤ cut := by
  induction n with
  | zero => omega
  | succ n ih =>
    change x ∈ retainedStart initial D score cut n ∩ _ at hx
    by_cases he : k = n
    · subst k
      exact hx.2
    · exact ih (by omega) hx.1

/-- Countable tests suffice when, on starts still retained, the sublevel
test on those points implies the test on the whole domain. -/
theorem measurableSet_retainedStart [MeasurableSpace X] (initial : Set X)
    (D : Set T) (score : ℕ → T → X → ℝ) (cut : ℝ) (test : ℕ → T) (N : ℕ)
    (hi : MeasurableSet initial)
    (hd : ∀ j, test j ∈ D)
    (hm : ∀ n < N, ∀ j, Measurable (score n (test j)))
    (hc : ∀ n < N, ∀ x ∈ retainedStart initial D score cut n,
      (∀ j, score n (test j) x ≤ cut) → ∀ t ∈ D, score n t x ≤ cut) :
    MeasurableSet (retainedStart initial D score cut N) := by
  have aux (k : ℕ) (hk : k ≤ N) : MeasurableSet (retainedStart initial D score cut k) := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      have hlt : k < N := by omega
      have he : retainedStart initial D score cut (k+1) =
          retainedStart initial D score cut k ∩ ⋂ j, {x | score k (test j) x ≤ cut} := by
        ext x
        constructor
        · intro hx
          exact ⟨hx.1,mem_iInter.mpr fun j => hx.2 (test j) (hd j)⟩
        · intro hx
          exact ⟨hx.1,hc k hlt x hx.1 (fun j => (mem_iInter.mp hx.2 j : x ∈ {y | score k (test j) y ≤ cut}))⟩
      rw [he]
      exact (ih (by omega)).inter (MeasurableSet.iInter fun j =>
        (hm k hlt j) measurableSet_Iic)
  exact aux N le_rfl

/-- Finite exclusion with the exact pre-test retained law at each round.
`htransport` is an integrated moment bound at each deterministic net point.
No independence or bound for the score outside the respective retained set
is used. -/
theorem measure_retainedStart_exception_le [MeasurableSpace X] (μ : Measure X)
    (initial : Set X) (D : Set T) (score : ℕ → T → X → ℝ)
    (cut margin : ℝ) (N : ℕ) {m : ℕ} (net : Fin m → T) (C : ℝ≥0∞)
    (hs : ∀ k < N, ∀ j, Measurable (score k (net j)))
    (hnet : ∀ k < N, ∀ x ∈ retainedStart initial D score cut k,
      ∀ t ∈ D, ∃ j, score k t x ≤ score k (net j) x + margin)
    (htransport : ∀ k < N, ∀ j,
      (∫⁻ x in retainedStart initial D score cut k,
        ENNReal.ofReal (Real.exp (score k (net j) x)) ∂μ) ≤ C) :
    μ (initial \ retainedStart initial D score cut N) ≤
      (N : ℝ≥0∞) * (m : ℝ≥0∞) * (C / ENNReal.ofReal (Real.exp (cut-margin))) := by
  classical
  let e := ENNReal.ofReal (Real.exp (cut-margin))
  have h0 : e ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ht : e ≠ ∞ := ENNReal.ofReal_ne_top
  let R := retainedStart initial D score cut
  let bad (k : ℕ) (j : Fin m) := {x | e ≤ ENNReal.ofReal (Real.exp (score k (net j) x))}
  have hb (k : ℕ) (hk : k < N) (j : Fin m) :
      μ (R k ∩ bad k j) ≤ C / e := by
    rw [inter_comm, ← Measure.restrict_apply₀ (μ := μ) (s := R k)
      (t := bad k j) (by
        exact (measurableSet_le measurable_const
          ((Real.continuous_exp.measurable.comp (hs k hk j)).ennreal_ofReal)).nullMeasurableSet)]
    apply (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht)).2
    rw [mul_comm]
    exact (mul_meas_ge_le_lintegral
      ((Real.continuous_exp.measurable.comp (hs k hk j)).ennreal_ofReal) e).trans
        (htransport k hk j)
  have hstep (k : ℕ) (hk : k < N) :
      μ (R k \ R (k+1)) ≤ (m : ℝ≥0∞) * (C/e) := by
    have hsub : R k \ R (k+1) ⊆ ⋃ j, R k ∩ bad k j := by
      intro x hx
      have hfail : ¬ (∀ t ∈ D, score k t x ≤ cut) :=
        fun hg => hx.2 ⟨hx.1,hg⟩
      push Not at hfail
      obtain ⟨t, hD, hcut⟩ := hfail
      obtain ⟨j, hj⟩ := hnet k hk x hx.1 t hD
      exact mem_iUnion.mpr ⟨j,hx.1,ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (by linarith))⟩
    calc
      _ ≤ μ (⋃ j, R k ∩ bad k j) := measure_mono hsub
      _ ≤ ∑' j, μ (R k ∩ bad k j) := measure_iUnion_le _
      _ ≤ _ := by
        rw [tsum_fintype]
        calc
          _ ≤ ∑ _j : Fin m, C/e := Finset.sum_le_sum fun j _ => hb k hk j
          _ = _ := by simp [nsmul_eq_mul]
  have haux (n : ℕ) (hn : n ≤ N) :
      μ (initial \ R n) ≤ (n : ℝ≥0∞) * ((m : ℝ≥0∞) * (C/e)) := by
    induction n with
    | zero => simp [R, retainedStart]
    | succ n ih =>
      have he : initial \ R (n+1) = (initial \ R n) ∪ (R n \ R (n+1)) := by
        ext x
        have h1 := @retainedStart_subset_initial X T initial D score cut n x
        have h2 := @retainedStart_succ_subset X T initial D score cut n x
        change (x ∈ initial ∧ x ∉ R (n+1)) ↔
          (x ∈ initial ∧ x ∉ R n) ∨ (x ∈ R n ∧ x ∉ R (n+1))
        change (x ∈ R n → x ∈ initial) at h1
        change (x ∈ R (n+1) → x ∈ R n) at h2
        tauto
      rw [he]
      refine (measure_union_le _ _).trans ?_
      calc
        _ ≤ _ := add_le_add (ih (by omega)) (hstep n (by omega))
        _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]
  simpa only [mul_assoc] using haux N le_rfl


section Predictor

open SqrtDiffusion.Posterior
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The exact score of the manuscript, tested on the input of Picard round `n`. -/
def picardStartScore (s p : ℝ) (n : ℕ) (t : ℂ) (z : EuclideanSpace ℝ ι) : ℝ :=
  centeredPotential prior s z (t,centeredPicardIterate prior s z n t) p

/-- `picardRetainedStart ... (K+1)` is the manuscript's `Z_K`.
The initial set is `Z_in`, which carries the initial posterior conditions. -/
def picardRetainedStart (initial : Set (EuclideanSpace ℝ ι))
    (s H γ τ₀ p ℓ : ℝ) (N : ℕ) : Set (EuclideanSpace ℝ ι) :=
  retainedStart initial (centeredPicardTimeDomain H γ τ₀)
    (picardStartScore prior s p) (ℓ-2) N

/-- Finite-start exclusion for the actual potential and actual Picard iterates.
The deterministic-time moment estimate is the remaining transport input;
the time-discretization error can be supplied by
`centeredPotential_iterate_time_modulus`. -/
theorem measure_picardRetainedStart_exception_le
    (μ : Measure (EuclideanSpace ℝ ι)) (initial : Set (EuclideanSpace ℝ ι))
    (s H γ τ₀ p ℓ : ℝ) (N : ℕ) {m : ℕ} (net : Fin m → ℂ) (C : ℝ≥0∞)
    (hs : ∀ k < N, ∀ j, Measurable (picardStartScore prior s p k (net j)))
    (hnet : ∀ k < N, ∀ z ∈ picardRetainedStart prior initial s H γ τ₀ p ℓ k,
      ∀ t ∈ centeredPicardTimeDomain H γ τ₀,
        ∃ j, picardStartScore prior s p k t z ≤ picardStartScore prior s p k (net j) z + 1)
    (htransport : ∀ k < N, ∀ j,
      (∫⁻ z in picardRetainedStart prior initial s H γ τ₀ p ℓ k,
        ENNReal.ofReal (Real.exp (picardStartScore prior s p k (net j) z)) ∂μ) ≤ C) :
    μ (initial \ picardRetainedStart prior initial s H γ τ₀ p ℓ N) ≤
      (N : ℝ≥0∞) * (m : ℝ≥0∞) * (C / ENNReal.ofReal (Real.exp (ℓ-3))) := by
  have he : ℓ-2-1 = ℓ-3 := by ring
  simpa only [he, picardRetainedStart] using measure_retainedStart_exception_le μ initial
    (centeredPicardTimeDomain H γ τ₀) (picardStartScore prior s p) (ℓ-2) 1 N net C
    hs hnet htransport

end Predictor
end SqrtDiffusion.Predictor.NovemberCausal
