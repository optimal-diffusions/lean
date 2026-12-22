import DiffusionLower.Revision20261203.PreprocessingWrappedNormalizedVisibility
import DiffusionLower.Revision20261203.PreprocessingWrappedSizes
import DiffusionLower.Revision20261203.PreprocessingDenseRetainedLaw

/-! Fixed-query A.20 under the genuine retained law, and the exact
uniform-log-size average. The numerical exponential parameter
calibration is separate. -/

open MeasureTheory ProbabilityTheory Real Set
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m n : ℕ}

def wrappedA20Bad (ell v t rho : ℝ) (x : Euc m) : Set (Fin n → Fin m → ℝ) :=
  {U | ¬ ((wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x ≤ rho ∨
    |wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x-1| ≤ rho) ∧
    ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖ ≤ rho)}

def wrappedA20Tolerance (m : ℕ) (ell : ℝ) (s : ℝ≥0) (rho : ℝ) : ℝ :=
  rho/(4*(1+wrappedLogGradientUpper m ell s))

def wrappedA20OutsideBound (m : ℕ) (ell : ℝ) (s : ℝ≥0) (rho w : ℝ) : ℝ :=
  2*max (exp (-w/2)+wrappedA20Tail m ell s w/wrappedA20Tolerance m ell s rho)
    (2*((exp (-w/4)+2*wrappedA20Tail m ell s w)/wrappedA20Tolerance m ell s rho))

theorem wrapped_retained_real_charges_subset {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsProbabilityMeasure mu] {E : Set X} (hE : MeasurableSet E)
    (hMass : (1/2:ℝ≥0∞) ≤ mu E) {A F : Set X} (hSub : F∩E⊆A) :
    (retainedBookLaw mu E).real F ≤ 2*mu.real A := by
  have hEq : retainedBookLaw mu E F = retainedBookLaw mu E (F∩E) := by
    unfold retainedBookLaw
    rw [Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply' hE,Measure.restrict_apply' hE]
    rw [Set.inter_assoc,Set.inter_self]
  have H : retainedBookLaw mu E F ≤ 2*mu A := by
    rw [hEq]
    exact (retainedBookLaw_charges_at_most_two mu E hMass (F∩E)).trans
      (mul_le_mul' le_rfl (measure_mono hSub))
  have hFinite : (2:ℝ≥0∞)*mu A≠∞ :=
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using ENNReal.toReal_mono hFinite H

theorem actual_wrapped_A20_retained_away {ell v t rho w : ℝ} (hL : 0 < ell) (hv : 0 < v)
    (ht : 0 < t) (hR0 : 0 < rho) (hR1 : rho ≤ 1) (hn : 0 < n) (hw : 0 ≤ w) (x : Euc m)
    (E : Set (Fin n → Fin m → ℝ)) (hE : MeasurableSet E)
    (hRet : ∀ U∈E, |empiricalWrappedReal (wrappedPhaseCloud U) ell v 0-1| ≤ rho/4)
    (hMass : (1/2:ℝ≥0∞) ≤ iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) n E)
    (hAway : w < |log (n:ℝ) - informationMean (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell))
      (wrappedWordReal ell (Real.toNNReal (wrappedBridgeVariance v t)) (wrappedBridgeCenter v t x))|) :
    (retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) n) E).real
      (wrappedA20Bad ell v t rho x) ≤
        wrappedA20OutsideBound m ell (Real.toNNReal (wrappedBridgeVariance v t)) rho w := by
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  let p := wrappedBridgeCenter v t x
  let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let P := iidLaw mu n
  let W := wrappedWordReal ell s p
  let V := wrappedUnitGradient ell s p
  let I := informationMean mu W
  let e := wrappedA20Tolerance m ell s rho
  have hs0 := wrappedBridgeVariance_pos hv ht
  have hs : 0 < s := by exact_mod_cast (Real.coe_toNNReal _ hs0.le) ▸ hs0
  have he : 0 < e := by
    unfold e wrappedA20Tolerance
    exact div_pos hR0 (mul_pos (by norm_num) (by linarith [wrappedLogGradientUpper_nonneg (m:=m) hL hs]))
  have hGood (U : Fin n→Fin m→ℝ) (hU : U∈E)
      (H : likelihoodAverage W n U ≤ e ∨
        (|likelihoodAverage W n U-1| ≤ e ∧ ‖weightedAverage W V n U‖ ≤ e)) :
      U ∉ wrappedA20Bad ell v t rho x := by
    exact fun hBad => hBad (actual_wrapped_A20_normalized_good hL hv ht hR0 hR1 hn U x (hRet U hU) H)
  change w < |log (n:ℝ)-I| at hAway
  change (retainedBookLaw P E).real _ ≤ _
  unfold wrappedA20OutsideBound
  by_cases hBelow : log (n:ℝ) < I-w
  · let A := {U : Fin n → Fin m → ℝ | e < likelihoodAverage W n U}
    have hS : wrappedA20Bad ell v t rho x∩E⊆A := by
      intro U hU
      by_contra hN
      exact hGood U hU.2 (Or.inl (le_of_not_gt hN)) hU.1
    refine (wrapped_retained_real_charges_subset P hE hMass hS).trans ?_
    have hprob := wrapped_empirical_below_information hL hs p hn hw he hBelow
    exact mul_le_mul_of_nonneg_left (hprob.trans (le_max_left _ _)) (by norm_num)
  · have hAbove : I+w < log (n:ℝ) := by
      by_contra! hHigh
      exact (not_lt_of_ge (abs_le.2 ⟨by linarith,by linarith⟩)) hAway
    let A := {U : Fin n → Fin m → ℝ | e < |likelihoodAverage W n U-1| ∨ e < ‖weightedAverage W V n U‖}
    have hS : wrappedA20Bad ell v t rho x∩E⊆A := by
      intro U hU
      by_contra hN
      have H : ¬(e < |likelihoodAverage W n U-1| ∨ e < ‖weightedAverage W V n U‖) := hN
      push Not at H
      exact hGood U hU.2 (Or.inr H) hU.1
    refine (wrapped_retained_real_charges_subset P hE hMass hS).trans ?_
    have hprob := wrapped_empirical_above_information hL hs p hn hw he hAbove
    exact mul_le_mul_of_nonneg_left (hprob.trans (le_max_right _ _)) (by norm_num)

theorem actual_wrapped_A20_uniform_size {ell v t rho base w : ℝ}
    (hL : 0 < ell) (hv : 0 < v) (ht : 0 < t) (hR0 : 0 < rho) (hR1 : rho ≤ 1)
    (hb : 0 ≤ base) (hw : 1 ≤ w) {k : ℕ} (hk : 0 < k) (x : Euc m)
    (E : (i : Fin k) → Set (Fin (wrappedRoundedSize base w i) → Fin m → ℝ))
    (hE : ∀ i, MeasurableSet (E i))
    (hRet : ∀ i U, U∈E i → |empiricalWrappedReal (wrappedPhaseCloud U) ell v 0-1| ≤ rho/4)
    (hMass : ∀ i, (1/2:ℝ≥0∞) ≤
      iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (wrappedRoundedSize base w i) (E i)) :
    (k:ℝ)⁻¹*∑ i : Fin k, (retainedBookLaw
      (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (wrappedRoundedSize base w i)) (E i)).real
      (wrappedA20Bad ell v t rho x) ≤
      wrappedA20OutsideBound m ell (Real.toNNReal (wrappedBridgeVariance v t)) rho w+1/(k:ℝ) := by
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  let p := wrappedBridgeCenter v t x
  let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let I := informationMean mu (wrappedWordReal ell s p)
  let a := wrappedA20OutsideBound m ell s rho w
  let R := fun i => (retainedBookLaw (iidLaw mu (wrappedRoundedSize base w i)) (E i)).real
      (wrappedA20Bad ell v t rho x)
  have hA : 0 ≤ a := by
    unfold a wrappedA20OutsideBound wrappedA20Tail wrappedA20Tolerance
    have hs0 := wrappedBridgeVariance_pos hv ht
    have hs : 0 < s := by exact_mod_cast (Real.coe_toNNReal _ hs0.le) ▸ hs0
    have hC := wrappedLogGradientUpper_nonneg (m:=m) hL hs
    positivity
  change (k:ℝ)⁻¹*∑ i : Fin k, R i ≤ a+1/(k:ℝ)
  apply wrapped_one_window_uniform_mean (I:=I) hb hw hA hk R
  · intro i
    let _ : IsProbabilityMeasure (retainedBookLaw (iidLaw mu (wrappedRoundedSize base w i)) (E i)) :=
      retainedBookLaw_probability _ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) (hMass i))) (measure_ne_top _ _)
    exact measureReal_le_one
  · intro i hi
    exact actual_wrapped_A20_retained_away hL hv ht hR0 hR1
      (wrapped_rounded_log_size hb (by linarith) i).1 (by linarith) x (E i) (hE i)
      (hRet i) (hMass i) hi

end
end DiffusionLower.Revision20261203
