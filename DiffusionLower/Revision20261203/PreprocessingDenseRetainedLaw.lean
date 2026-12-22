import DiffusionLower.Revision20261203.PreprocessingDenseBookEnergy
import DiffusionLower.Dense.RevisedVisibility
import DiffusionLower.Dense.RevisedOracleAgreement
import DiffusionLower.Cloud.RevisedRecognition

/-! Conditioning each actual dense book on its high-variance retention
event costs at most a factor two for both revelation and blind hits. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

def retainedBookLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) (E : Set X) : Measure X :=
  (μ E)⁻¹ • μ.restrict E

theorem retainedBookLaw_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E : Set X) (h0 : μ E≠0) (hF : μ E≠⊤) :
    IsProbabilityMeasure (retainedBookLaw μ E) := by
  constructor
  rw [retainedBookLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel h0 hF]

theorem retainedBookLaw_charges_at_most_two {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E : Set X) (hE : (1/2:ℝ≥0∞)≤μ E) (F : Set X) :
    retainedBookLaw μ E F≤2*μ F := by
  have h := ENNReal.inv_le_inv.2 hE
  have hh : (μ E)⁻¹≤2 := by simpa only [one_div,inv_inv] using h
  rw [retainedBookLaw,Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' hh (Measure.restrict_le_self F)

theorem retainedBookLaw_on_event {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {E : Set X} (hE : MeasurableSet E) :
    ∀ᵐ x ∂retainedBookLaw μ E, x∈E :=
  Measure.ae_smul_measure (ae_restrict_mem hE) _

variable {m M : ℕ}

def denseBookRetentionEvent (m M : ℕ) (T β b : ℝ) : Set (Dense.Revised.Book m M) :=
  {C | denseBookHighEnergy T β C ≤ ENNReal.ofReal (β^2*Real.exp (-b*m/4))}

theorem dense_book_retainedLaw_noisy_visible
    (hm : 0<m) (hM : 1≤M) {β K t A T b : ℝ}
    (hβ : 0<β) (hβ' : β≤1/2) (hK : 1≤K) (ht : 0<t)
    (hA₀ : 0<A) (hA : 4*Dense.Revised.meanLossConstant*((m:ℝ)/M)^2 ≤ A)
    (hsize : 16*(24*(m:ℝ)/M)^2*(m:ℝ)^2 ≤ A^2*β^2*(2:ℝ)^M)
    (hMass : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b)) (x : Euc m) :
    retainedBookLaw (Dense.Revised.bookLaw m M) (denseBookRetentionEvent m M T β b)
      {C | Dense.Revised.oracle C β K (Dense.Revised.budget m A β K) t x≠
        exactScore (Cloud.Revised.reference m) t x} ≤ ENNReal.ofReal (6/K) := by
  have hvis := Dense.Revised.revealingSet_visibility hm hM hβ hβ' hK ht hA₀ hA hsize x
  refine (retainedBookLaw_charges_at_most_two _ _ hMass _).trans ?_
  have hSub : {C : Dense.Revised.Book m M | Dense.Revised.oracle C β K
      (Dense.Revised.budget m A β K) t x≠exactScore (Cloud.Revised.reference m) t x} ⊆
      {C : Dense.Revised.Book m M | (t,x)∈Dense.Revised.revealingSet C β K (Dense.Revised.budget m A β K)} := by
    intro C hC
    by_contra hnot
    exact hC (Dense.Revised.oracle_eq_reference_of_not_mem hm hM C hβ.le hβ'
      (zero_lt_one.trans_le hK) (Dense.budget_pos (by omega) hA₀ hβ (zero_lt_one.trans_le hK)) ht x hnot)
  refine (mul_le_mul' le_rfl ((measure_mono hSub).trans hvis)).trans_eq ?_
  rw [← show ENNReal.ofReal 2=2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

theorem dense_book_retainedLaw_half_mass
    (hm : 0<m) (hM : 1≤M) {β T b : ℝ}
    (hβ : 0<β) (hβ' : β≤1) (hT : 0<T) {n : ℕ}
    (hn : 0<n) (hN : ∀ i : Fin M, n≤Dense.cloudSize M i)
    (hExp : Real.exp (b*m)≤n) (hB : 3/(2*T)≤b/2)
    (hLarge : Real.exp (-b*m/4)≤1/2) :
    (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b) := by
  have h := dense_book_highVariance_retains_mass hm hM hβ hβ' hT hn hN hExp hB
  change 1-ENNReal.ofReal (Real.exp (-b*m/4)) ≤
    Dense.Revised.bookLaw m M (denseBookRetentionEvent m M T β b) at h
  refine le_trans ?_ h
  have hL : ENNReal.ofReal (Real.exp (-b*m/4))≤(1/2:ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal hLarge
  have hh : (1/2:ℝ≥0∞)≤1-1/2 := by norm_num
  exact hh.trans (tsub_le_tsub_left hL _)

end
end DiffusionLower.Revision20261203
