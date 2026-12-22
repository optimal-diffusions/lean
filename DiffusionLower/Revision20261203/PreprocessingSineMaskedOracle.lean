import DiffusionLower.Revision20261203.PreprocessingSineActualBorel
import DiffusionLower.Revision20261203.PreprocessingSineTrainingRows
import DiffusionLower.Revision20261203.PreprocessingExposure

/-! Operate on the physical label/payload splits of the original
small-smoothing score. The masked reference differs from the real
answer only in a sign orthant and its unique visible frequency. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {r k : ℕ}
abbrev SineBooks (r k : ℕ) := Orthant r → SineParam k
abbrev SineQuery (r : ℕ) := Query r × ℝ
abbrev SineReply (r : ℕ) := Euc r × ℝ

def sineOracleIndex (q : SineQuery r) : Orthant r := trueOrthant q.1.2

theorem sineOracleIndex_measurable : Measurable (sineOracleIndex (r:=r)) :=
  (orthantForOutput_measurable r).comp (measurable_snd.comp measurable_fst)

def sineMaskedSplitScore (h T lo hi M B : ℝ) (seen : Finset (Orthant r))
    (books : SineBooks r k) (q : SineQuery r) : SineReply r :=
  let t := q.1.1
  let z := q.1.2
  let x := q.2
  ((-1/(1+t)) • z,-x/(1+t) +
    (if sineOracleIndex q∈seen then sineNativePayloadApprox h T lo hi M B books t z x else 0))

theorem sineMaskedSplitScore_joint_measurable (h T lo hi M B : ℝ) (seen : Finset (Orthant r)) :
    Measurable (fun p : SineBooks r k × SineQuery r => sineMaskedSplitScore h T lo hi M B seen p.1 p.2) := by
  let W := SineBooks r k × SineQuery r
  let t : W → ℝ := fun p => p.2.1.1
  let z : W → Euc r := fun p => p.2.1.2
  let x : W → ℝ := fun p => p.2.2
  let w : W → ℝ := fun p => sineNativePayloadApprox h T lo hi M B p.1 (t p) (z p) (x p)
  have hw : Measurable w := sineNativePayloadApprox_joint_measurable h T lo hi M B
  have ht : Measurable t := by unfold t; fun_prop
  have hz : Measurable z := by unfold z; fun_prop
  have hx : Measurable x := by unfold x; fun_prop
  have hm : MeasurableSet {p : W | sineOracleIndex p.2∈seen} :=
    (sineOracleIndex_measurable.comp measurable_snd) seen.finite_toSet.measurableSet
  have h1 : Measurable (fun p => (-1/(1+t p)) • z p) := by fun_prop
  have h2 : Measurable (fun p => -x p/(1+t p)) := by fun_prop
  exact h1.prodMk (h2.add (hw.ite hm measurable_const))

theorem sineMaskedSplitScore_one_read (h T lo hi M B : ℝ) (seen : Finset (Orthant r))
    (books books' : SineBooks r k) (q : SineQuery r)
    (hr : sineOracleIndex q∈seen → books (sineOracleIndex q)=books' (sineOracleIndex q)) :
    sineMaskedSplitScore h T lo hi M B seen books q =
      sineMaskedSplitScore h T lo hi M B seen books' q := by
  unfold sineMaskedSplitScore
  by_cases hI : sineOracleIndex q∈seen
  · simp only [ite_eq_left hI]
    congr 2
    exact sineNativePayloadApprox_reads_one h T lo hi M B books books' q.1.1 q.1.2 q.2 (hr hI)
  · simp only [ite_eq_right hI]

def sineHiddenWindow (lo hi M B : ℝ) (seen : Finset (Orthant r))
    (books : SineBooks r k) : Set (SineQuery r) :=
  {q | sineOracleIndex q∉seen ∧
    lo≤sqrt (q.1.1/(1+q.1.1))*(M*B^((books (sineOracleIndex q)).2:ℕ)) ∧
    sqrt (q.1.1/(1+q.1.1))*(M*B^((books (sineOracleIndex q)).2:ℕ))≤hi}

theorem sine_masked_agrees_away_from_visibility {lo hi : ℝ}
    (hLo : 0<lo) (hHi : 0<hi) (h T M B : ℝ)
    (seen : Finset (Orthant r)) (X Y : SineBooks r k)
    (q : SineQuery r) (hq : q∉sineHiddenWindow lo hi M B seen Y) :
    sineMaskedSplitScore h T lo hi M B Finset.univ (keepExposed seen X Y) q =
      sineMaskedSplitScore h T lo hi M B seen X q := by
  unfold sineMaskedSplitScore
  simp only [Finset.mem_univ,ite_true]
  by_cases hI : sineOracleIndex q∈seen
  · rw [ite_eq_left hI]
    congr 2
    have hI' : trueOrthant q.1.2∈seen := hI
    exact sineNativePayloadApprox_reads_one h T lo hi M B _ _ q.1.1 q.1.2 q.2
      (by simp only [keepExposed,ite_eq_left hI'])
  · rw [ite_eq_right hI]
    congr 2
    apply sineNativePayloadApprox_zero_off_window hLo hHi
    intro H
    apply hq
    refine ⟨hI,?_⟩
    have hI' : trueOrthant q.1.2∉seen := hI
    simpa only [sineOracleIndex,keepExposed,ite_eq_right hI'] using H

theorem sine_hiddenWindow_probability {lo hi M B : ℝ}
    (hLo : 0<lo) (hM : 0<M) (hB : 1<B) (hSep : hi<B*lo)
    (hk : 0<k) (seen : Finset (Orthant r)) (q : SineQuery r) :
    (Measure.pi (fun _ : Orthant r => sineParameterLaw k))
      {C | q∈sineHiddenWindow lo hi M B seen C}≤(k:ℝ≥0∞)⁻¹ := by
  let _ := sineParameterLaw_probability hk
  let _ := sineFrequencyIndexLaw_probability hk
  let _ := isProbabilityMeasure_sineRandomSign
  let s := sqrt (q.1.1/(1+q.1.1))
  let J : Set (Fin k) := {i | lo≤s*(M*B^(i:ℕ)) ∧ s*(M*B^(i:ℕ))≤hi}
  let E : Set (SineParam k) := Prod.snd ⁻¹' J
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hJ : MeasurableSet J := MeasurableSet.of_discrete
  have hSub : {C | q∈sineHiddenWindow lo hi M B seen C} ⊆ {C | C (sineOracleIndex q)∈E} :=
    fun _ h => h.2
  refine (measure_mono hSub).trans ?_
  rw [iid_books_one_coordinate (sineParameterLaw k) _ hE]
  have hl : sineParameterLaw k E = sineFrequencyIndexLaw k J := by
    change (sineRandomSign.prod (sineFrequencyIndexLaw k)) (Prod.snd ⁻¹' J)=_
    rw [← Measure.map_apply measurable_snd hJ,Measure.map_snd_prod,measure_univ,one_smul]
  rw [hl]
  exact sine_frequency_window_probability hB hM hLo hSep

end
end DiffusionLower.Revision20261203
