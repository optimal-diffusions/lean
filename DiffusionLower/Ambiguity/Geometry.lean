import DiffusionLower.Ambiguity.Parameters

/-! # Finite-support intrinsic dimension and rare-pair geometry -/

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Ambiguity

/-- A finite support may be covered at arbitrarily small radius.  The radius
penalty disappears in the infimum defining the actual intrinsic dimension. -/
 theorem intrinsic_le_of_encard_le {d N : ℕ} {δ D : ℝ} {S : Set (Euc d)}
    (hδ : 0 < δ) (hS : S.Nonempty) (hN : S.encard ≤ N)
    (hD : 1 ≤ D) (hlog : Real.log N ≤ D) :
    SqrtDiffusion.Channel.intrinsicDimension d δ S ≤ D := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let r : ℝ≥0 := ⟨Real.sqrt (ε * δ), Real.sqrt_nonneg _⟩
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hε hδ)
  have hcover : Metric.externalCoveringNumber r S ≤ N :=
    (Metric.externalCoveringNumber_le_encard_self S).trans hN
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
    (ne_of_lt (hcover.trans_lt (by simp)))
  have hm1 : 1 ≤ m := by
    have hp := (Metric.externalCoveringNumber_pos_iff (ε := r)).mpr hS
    rw [← hm] at hp
    exact_mod_cast hp
  have hmN : m ≤ N := by rw [← hm] at hcover; exact_mod_cast hcover
  have hcost := SqrtDiffusion.Channel.intrinsicDimension_le_cover_cost (d := d) δ hδ r hr S hm.symm hm1
  have hr2 : (r : ℝ) ^ 2 / δ = ε := by
    change Real.sqrt (ε * δ) ^ 2 / δ = ε
    rw [Real.sq_sqrt (mul_nonneg hε.le hδ.le)]
    field_simp
  apply hcost.trans
  rw [hr2]
  apply max_le
  · linarith
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmD := (Real.log_le_log hmpos (by exact_mod_cast hmN)).trans hlog
    linarith

 theorem support_prior_encard_le {d n : ℕ} (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ)
    (β α : ℝ) : (prior hd R radii β α).support.encard ≤ (2 * n + 1 : ℕ) := by
  calc
    _ ≤ (Set.range (location hd R radii)).encard :=
      Set.encard_le_encard (support_prior_subset hd R radii β α)
    _ ≤ (Fintype.card (Atom n) : ℕ) := by
      simpa only [Set.image_univ, Set.encard_univ, ENat.card_eq_coe_fintype_card] using
        Set.encard_image_le (location hd R radii) Set.univ
    _ = (2 * n + 1 : ℕ) := by simp [Atom, Fintype.card_option, Nat.mul_comm, Nat.add_comm]

 theorem intrinsic_prior_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (R : ℝ) (radii : Fin n → ℝ) {δ β α D : ℝ} (hδ : 0 < δ)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1) (hD : 1 ≤ D)
    (hlog : Real.log (2 * n + 1 : ℕ) ≤ D) :
    SqrtDiffusion.Channel.intrinsicDimension d δ (prior hd R radii β α).support ≤ D := by
  have := prior_isProbabilityMeasure hd hn R radii hβ hβ1 hα
  exact intrinsic_le_of_encard_le hδ
    (Measure.nonempty_support (μ := prior hd R radii β α) (NeZero.ne _)) (support_prior_encard_le hd R radii β α) hD hlog

/-- Scalar positions of the literal background and paired atoms. -/
def scalarLocation {n : ℕ} (R : ℝ) (radii : Fin n → ℝ) : Atom n → ℝ
  | none => 0
  | some (j,s) => ((j.val : ℝ) + 1) * R + sign s * radii j

 theorem location_eq_line_scalar {d n : ℕ} (hd : 0 < d) (R : ℝ)
    (radii : Fin n → ℝ) (i : Atom n) :
    location hd R radii i = line hd (scalarLocation R radii i) := by
  cases i with
  | none =>
    change (0 : Euc d) = PiLp.single 2 (⟨0, hd⟩ : Fin d) (0 : ℝ)
    exact ((PiLp.single_eq_zero_iff 2 (⟨0, hd⟩ : Fin d)).mpr rfl).symm
  | some p => rcases p with ⟨j,s⟩; rfl

 theorem location_first_coordinate {d n : ℕ} (hd : 0 < d) (R : ℝ)
    (radii : Fin n → ℝ) (i : Atom n) :
    location hd R radii i ⟨0, hd⟩ = scalarLocation R radii i := by
  rw [location_eq_line_scalar]
  simp [line]

 theorem signed_radius_bounds {n : ℕ} {r0 r : ℝ} (radii : Fin n → ℝ)
    (hr0 : 0 ≤ r0) (hrlo : ∀ j, r0 ≤ radii j) (hrhi : ∀ j, radii j ≤ r)
    (j : Fin n) (s : Bool) : -r ≤ sign s * radii j ∧ sign s * radii j ≤ r := by
  apply abs_le.mp
  rw [abs_mul, abs_sign, one_mul, abs_of_nonneg (hr0.trans (hrlo j))]
  exact hrhi j

 theorem rare_scalar_separation_of_lt {n : ℕ} {R r0 r : ℝ} (radii : Fin n → ℝ)
    (hr0 : 0 ≤ r0) (hrlo : ∀ j, r0 ≤ radii j) (hrhi : ∀ j, radii j ≤ r)
    (hR : 4 * r ≤ R) (j k : Fin n) (s t : Bool) (hjk : j < k) :
    2 * r0 ≤ scalarLocation R radii (some (k,t)) - scalarLocation R radii (some (j,s)) := by
  have hrs : r0 ≤ r := (hrlo j).trans (hrhi j)
  have hR0 : 0 ≤ R := by linarith
  have hjk' : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hjk
  have hprod := mul_le_mul_of_nonneg_right hjk' hR0
  have hs := signed_radius_bounds radii hr0 hrlo hrhi j s
  have ht := signed_radius_bounds radii hr0 hrlo hrhi k t
  dsimp [scalarLocation]
  nlinarith

/-- Distinct literal atoms have scalar separation at least twice the smallest
pair radius.  This includes the background atom. -/
 theorem scalarLocation_separated {n : ℕ} {R r0 r : ℝ} (radii : Fin n → ℝ)
    (hr0 : 0 ≤ r0) (hrlo : ∀ j, r0 ≤ radii j) (hrhi : ∀ j, radii j ≤ r)
    (hR : 4 * r ≤ R) (i k : Atom n) (hik : i ≠ k) :
    2 * r0 ≤ |scalarLocation R radii i - scalarLocation R radii k| := by
  have hbg : ∀ j s, 2 * r0 ≤ scalarLocation R radii (some (j,s)) := by
    intro j s
    have hrs : r0 ≤ r := (hrlo j).trans (hrhi j)
    have hR0 : 0 ≤ R := by linarith
    have hj : (1 : ℝ) ≤ j.val + 1 := by have := Nat.cast_nonneg (α := ℝ) j.val; linarith
    have hp := mul_le_mul_of_nonneg_right hj hR0
    have hs := signed_radius_bounds radii hr0 hrlo hrhi j s
    dsimp [scalarLocation]
    nlinarith
  cases i with
  | none =>
    cases k with
    | none => exact (hik rfl).elim
    | some p =>
      rcases p with ⟨j,s⟩
      simpa only [scalarLocation, zero_sub, abs_neg] using (hbg j s).trans (le_abs_self _)
  | some p =>
    rcases p with ⟨j,s⟩
    cases k with
    | none => simpa only [scalarLocation, sub_zero] using (hbg j s).trans (le_abs_self _)
    | some q =>
      rcases q with ⟨k,t⟩
      by_cases hjk : j = k
      · subst k
        have hst : s ≠ t := by intro h; subst t; exact hik rfl
        have hrj : 0 ≤ radii j := hr0.trans (hrlo j)
        cases s <;> cases t <;> simp_all only [Bool.false_eq_true, not_false_eq_true,
          ne_eq, not_true_eq_false, scalarLocation, sign_false, sign_true]
        all_goals
          ring_nf
          simp only [abs_neg, abs_mul, abs_of_nonneg hrj, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hrlo j]
      · rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have h := rare_scalar_separation_of_lt radii hr0 hrlo hrhi hR j k s t hlt
          exact h.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
        · exact (rare_scalar_separation_of_lt radii hr0 hrlo hrhi hR k j t s hgt).trans (le_abs_self _)

/-- The source rare-pair prior after its dimension-dependent count is chosen. -/
noncomputable def rarePrior {d : ℕ} (hd : 0 < d) (A D δ β α : ℝ) : Measure (Euc d) :=
  let n := pairCount (1 / 16) (ambiguityScale d D δ β)
  prior hd (centerSpacing A n δ β) (fun j : Fin n => pairRadius δ j.val) β α

/-- Actual source priors satisfy both promises, with one absolute threshold
for all `d,D,δ`; no moment or intrinsic-dimension conclusion is assumed. -/
 theorem exists_uniform_admissibility {A : ℝ} (hA : 1 ≤ A) :
    ∃ β0 : ℝ, 0 < β0 ∧ β0 ≤ 1 / 2 ∧
      ∀ (d : ℕ) (hd : 0 < d) (D δ β α : ℝ), 1 ≤ D → D ≤ d →
        0 < δ → δ ≤ 1 → 0 < β → β ≤ β0 → |α| ≤ 1 →
        (D = d ∨ Real.log 3 ≤ D) → IsAdmissiblePrior d D δ (rarePrior hd A D δ β α) := by
  obtain ⟨β0,hβ0,hβ01,hmoment⟩ := exists_uniform_moment_threshold A
  refine ⟨β0,hβ0,hβ01,?_⟩
  intro d hd D δ β α hD hDd hδ hδ1 hβ hβle hα hcase
  let n := pairCount (1 / 16) (ambiguityScale d D δ β)
  have hn : 0 < n := pairCount_pos _ _
  have hβ1 : β ≤ 1 := by linarith
  have hR0 : 0 ≤ centerSpacing A n δ β :=
    (pairRadius_nonneg δ (n - 1)).trans (spacing_ge_radius hA hn hβ hβ1)
  have hM0 : 0 ≤ atomBound A n δ β := by unfold atomBound; positivity
  refine ⟨prior_isProbabilityMeasure hd hn _ _ hβ.le hβ1 hα, ?_, ?_⟩
  · have h := second_moment_prior_le hd hn (centerSpacing A n δ β)
      (fun j => pairRadius δ j.val) hβ.le hβ1 hα hM0
      (location_norm_le_atomBound hd hn hA hβ hβ1)
    exact h.trans ((ENNReal.ofReal_le_ofReal (hmoment d D δ β hd hδ hδ1 hβ hβle)).trans_eq (by simp))
  · rcases hcase with heq | hlog3
    · rw [heq]
      exact SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd δ _
    · by_cases heq : D = d
      · rw [heq]
        exact SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd δ _
      · have hlt : D < d := lt_of_le_of_ne hDd heq
        have hH : ambiguityScale d D δ β ≤ Real.exp D := by
          simp only [ambiguityScale, hlt, ite_true]
          exact min_le_left _ _
        have hlog := pairCount_log_bound (by norm_num : (0 : ℝ) ≤ 1 / 16)
          (by norm_num) hH hlog3
        exact intrinsic_prior_le hd hn _ _ hδ hβ.le hβ1 hα hD hlog

/-- Source atom separation at the exact smallest radius `sqrt δ`. -/
 theorem rare_scalarLocation_separated {n : ℕ} {A δ β : ℝ} (hn : 0 < n)
    (hA : 4 ≤ A) (hβ : 0 < β) (hβ1 : β ≤ 1) (i k : Atom n) (hik : i ≠ k) :
    2 * Real.sqrt δ ≤
      |scalarLocation (centerSpacing A n δ β) (fun j => pairRadius δ j.val) i -
        scalarLocation (centerSpacing A n δ β) (fun j => pairRadius δ j.val) k| := by
  apply scalarLocation_separated (r := largestRadius δ n) _ (Real.sqrt_nonneg δ)
    (fun j => sqrt_le_pairRadius j.val) (fun j => pairRadius_le_largest j) _ i k hik
  exact (mul_le_mul_of_nonneg_right hA (pairRadius_nonneg δ (n - 1))).trans
    (spacing_ge_mul_radius (by linarith) hn hβ hβ1)

/-- The one-pair branch has no background mass. -/
noncomputable def singlePairPrior {d : ℕ} (hd : 0 < d) (δ α : ℝ) : Measure (Euc d) :=
  prior hd 0 (fun _ : Fin 1 => Real.sqrt δ) 1 α

 theorem support_singlePairPrior_subset {d : ℕ} (hd : 0 < d) (δ α : ℝ) :
    (singlePairPrior hd δ α).support ⊆ Set.range (fun s : Bool => line hd (sign s * Real.sqrt δ)) := by
  classical
  apply Measure.support_subset_of_isClosed (Set.finite_range _).isClosed
  rw [mem_ae_iff]
  rw [singlePairPrior, prior, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Fintype.sum_option, weight_none, sub_self,
    ENNReal.ofReal_zero, zero_mul, zero_add, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro s _
  rw [Measure.dirac_apply' _ ((Set.finite_range _).measurableSet.compl)]
  cases s <;> simp [location]

 theorem singlePairPrior_admissible {d : ℕ} (hd : 0 < d) {D δ α : ℝ}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδd : δ ≤ d) (hα : |α| ≤ 1) :
    IsAdmissiblePrior d D δ (singlePairPrior hd δ α) := by
  have hp := prior_isProbabilityMeasure hd (by norm_num : 0 < 1) 0
    (fun _ : Fin 1 => Real.sqrt δ) (by norm_num : (0 : ℝ) ≤ 1) le_rfl hα
  have : IsProbabilityMeasure (singlePairPrior hd δ α) := hp
  refine ⟨hp, ?_, ?_⟩
  · have hm := second_moment_prior_le hd (by norm_num : 0 < 1) 0
      (fun _ : Fin 1 => Real.sqrt δ) (by norm_num : (0 : ℝ) ≤ 1) le_rfl hα (Real.sqrt_nonneg δ)
      (fun j s => by simp [location, abs_mul, abs_sign, abs_of_nonneg (Real.sqrt_nonneg δ)])
    rw [one_mul, Real.sq_sqrt hδ.le] at hm
    exact hm.trans ((ENNReal.ofReal_le_ofReal hδd).trans_eq (by simp))
  · apply intrinsic_le_of_encard_le hδ (Measure.nonempty_support (μ := singlePairPrior hd δ α) (NeZero.ne _))
      (N := 2) _ hD
    · exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by linarith)
    · calc
        _ ≤ (Set.range (fun s : Bool => line hd (sign s * Real.sqrt δ))).encard :=
          Set.encard_le_encard (support_singlePairPrior_subset hd δ α)
        _ ≤ 2 := by
          have h := Set.encard_image_le (fun s : Bool => line hd (sign s * Real.sqrt δ)) Set.univ
          rw [Set.image_univ] at h
          exact h.trans_eq (by norm_num only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool])

/-- Different source pair centers are separated by one center spacing. -/
 theorem center_separation {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (j k : Fin n) (hjk : j ≠ k) :
    R ≤ |((j.val : ℝ) + 1) * R - ((k.val : ℝ) + 1) * R| := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hcast : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hlt
    have hp := mul_le_mul_of_nonneg_right hcast hR
    have hs : R ≤ ((k.val : ℝ) + 1) * R - ((j.val : ℝ) + 1) * R := by nlinarith
    exact hs.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  · have hcast : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hgt
    have hp := mul_le_mul_of_nonneg_right hcast hR
    exact (show R ≤ ((j.val : ℝ) + 1) * R - ((k.val : ℝ) + 1) * R by nlinarith).trans (le_abs_self _)

/-- Cross-pair atom distances retain half the center spacing. -/
 theorem cross_pair_separation {n : ℕ} {R r : ℝ} (radii : Fin n → ℝ)
    (hrlo : ∀ j, 0 ≤ radii j) (hrhi : ∀ j, radii j ≤ r) (hR : 4 * r ≤ R)
    (j k : Fin n) (s t : Bool) (hjk : j ≠ k) :
    R / 2 ≤ |scalarLocation R radii (some (j,s)) - scalarLocation R radii (some (k,t))| := by
  have hr : 0 ≤ r := (hrlo j).trans (hrhi j)
  have hR0 : 0 ≤ R := by linarith
  have hs := signed_radius_bounds radii le_rfl hrlo hrhi j s
  have ht := signed_radius_bounds radii le_rfl hrlo hrhi k t
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hcast : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hlt
    have hp := mul_le_mul_of_nonneg_right hcast hR0
    have hd : R / 2 ≤ scalarLocation R radii (some (k,t)) - scalarLocation R radii (some (j,s)) := by
      dsimp [scalarLocation]
      nlinarith
    exact hd.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  · have hcast : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hgt
    have hp := mul_le_mul_of_nonneg_right hcast hR0
    have hd : R / 2 ≤ scalarLocation R radii (some (j,s)) - scalarLocation R radii (some (k,t)) := by
      dsimp [scalarLocation]
      nlinarith
    exact hd.trans (le_abs_self _)

end DiffusionLower.Ambiguity
