import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLExecuted
import SqrtDiffusion.Algorithm.NovemberFORSSourceAttempt

/-! End-to-end stability of the CCDR chain with two literal cutoffs. The
within-attempt loss is derived from the Poisson tilt of the accepted
proposal and is not a KL assumption or a bound only on total variation. -/
noncomputable section
open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

omit [MeasurableSpace E] [MeasurableSpace A] in
theorem guarded_cut_implies_uncut (w : E → A → ℝ) (n : ℕ) (z : E × CountSeed A)
    (hz : cutAccept w n z = true) : uncutAccept w z = true := by
  simp only [cutAccept,guardedAccept,decide_eq_true_eq] at hz
  unfold uncutAccept guardedAccept
  simp only [ite_true]
  split at hz
  · exact hz
  · contradiction

def unboundedCCDRRow (q : Measure E) (μ : Measure A) [IsProbabilityMeasure μ]
    (w : E → A → ℝ) : Measure E :=
  normalizedAccepted (q.prod (countSeedLaw μ)) (uncutAccept w) Prod.fst

def finiteCCDRRow (q : Measure E) (μ : Measure A) [IsProbabilityMeasure μ]
    (w : E → A → ℝ) (fallback : E) (n R : ℕ) : Measure E :=
  outputLaw (q.prod (countSeedLaw μ)) (cutAccept w n) Prod.fst fallback R

theorem actual_both_cutoffs_minorize (q : Measure E) [IsProbabilityMeasure q]
    (μ : Measure A) [IsProbabilityMeasure μ] (w : E → A → ℝ)
    (hw : Measurable (Function.uncurry w)) (h01 : ∀ x z, w x z ∈ Icc 0 1)
    (fallback : E) (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let e := rejectionRowTolerance k (ε/2)
    let n := innerQueryCutoff e
    let R := finiteRejectionAttemptCap k (ε/2) (Real.exp (-2)/2)
    ENNReal.ofReal ((1-e)*(1-e)) • unboundedCCDRRow q μ w ≤ finiteCCDRRow q μ w fallback n R := by
  intro e n R
  let ν := q.prod (countSeedLaw μ)
  have he : 0 < e := rejectionRowTolerance_pos k (half_pos hε)
  have heh : e ≤ 1/2 := rejectionRowTolerance_half k (by linarith only [hε1])
  have he1 : e < 1 := heh.trans_lt (by norm_num)
  have hsub := guarded_cut_implies_uncut w n
  have hbase := (actual_cut_mass_lower q μ w hw h01 n).trans (measure_mono hsub)
  have hret : ENNReal.ofReal (1-e) • singleAccepted ν (uncutAccept w) Prod.fst ≤
      singleAccepted ν (cutAccept w n) Prod.fst := by
    apply le_trans _ (actual_poisson_attempt_sandwich q μ w hw h01 n).1
    intro s
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (innerQueryCutoff_loss_le he) 1)) bot_le
  have hme : Measurable (cutAccept w n) := measurable_guardedAccept _ w hw
  have hA := paid_screened_acceptance_lower ν (uncutAccept w) (cutAccept w n) Prod.fst
    hme measurable_fst heh (Real.exp_pos (-2)) hbase hret
  apply paid_two_loss_rejection_row ν (uncutAccept w) (cutAccept w n) Prod.fst fallback R
    hme measurable_fst hA.1 he.le he1.le hsub hret
  calc
    _ ≤ (ENNReal.ofReal (Real.exp (-(Real.exp (-2)/2))))^R := pow_le_pow_left' hA.2 _
    _ = ENNReal.ofReal ((Real.exp (-(Real.exp (-2)/2)))^R) := (ENNReal.ofReal_pow (Real.exp_pos _).le _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (rejection_attempt_cap_geometric (half_pos (Real.exp_pos _)) (half_pos hε) k)

theorem unboundedCCDRRow_prob (q : Measure E) [IsProbabilityMeasure q]
    (μ : Measure A) [IsProbabilityMeasure μ] (w : E → A → ℝ)
    (hw : Measurable (Function.uncurry w)) (h01 : ∀ x z, w x z ∈ Icc 0 1) :
    IsProbabilityMeasure (unboundedCCDRRow q μ w) := by
  apply normalizedAccepted_isProbabilityMeasure _ _ _ measurable_fst
  exact ((ENNReal.ofReal_pos.mpr (Real.exp_pos (-2))).trans_le ((actual_cut_mass_lower q μ w hw h01 0).trans
    (measure_mono (guarded_cut_implies_uncut w 0)))).ne'

/-- The only remaining analytic input on the right is forward KL for
the *uncut* CCDR endpoints; both modifications have now been discharged. -/
theorem actual_ccdr_chain_two_cap_KL (P start : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure start]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (q : ℕ → E → Measure E) [∀ j y, IsProbabilityMeasure (q j y)]
    (w : ℕ → E → E → A → ℝ)
    (hw : ∀ j y, Measurable (Function.uncurry (w j y))) (h01 : ∀ j y x z, w j y x z ∈ Icc 0 1)
    (fallback : ℕ → E → E) (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let e := rejectionRowTolerance k (ε/2)
    let n := innerQueryCutoff e
    let R := finiteRejectionAttemptCap k (ε/2) (Real.exp (-2)/2)
    let I := fun j y => unboundedCCDRRow (q j y) μ (w j y)
    let C := fun j y => finiteCCDRRow (q j y) μ (w j y) (fallback j y) n R
    (∀ j, Measurable (I j)) → (∀ j, Measurable (C j)) →
    klDiv P (rejectionEndpointLaw start I k) ≠ ∞ →
    klDiv P (rejectionEndpointLaw start C k) ≠ ∞ ∧
      (klDiv P (rejectionEndpointLaw start C k)).toReal ≤ (klDiv P (rejectionEndpointLaw start I k)).toReal+ε := by
  intro e n R I C hI hC hK
  have he : 0 < e := rejectionRowTolerance_pos k (half_pos hε)
  have heh : e ≤ 1/2 := rejectionRowTolerance_half k (by linarith only [hε1])
  have he1 : e < 1 := heh.trans_lt (by norm_num)
  have H := rejectionSchedule_forwardKL P start I C hI hC
    (fun j y => unboundedCCDRRow_prob _ _ _ (hw j y) (h01 j y))
    (fun j y => isProbabilityMeasure_outputLaw _ _ _ _ _)
    (fun _ => (1-e)*(1-e)) (fun _ => mul_pos (sub_pos.mpr he1) (sub_pos.mpr he1))
    (fun j y => actual_both_cutoffs_minorize (q j y) μ (w j y) (hw j y) (h01 j y) (fallback j y) k ε hε hε1)
    k hK
  refine ⟨H.1,H.2.trans ?_⟩
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Real.log_mul (sub_pos.mpr he1).ne' (sub_pos.mpr he1).ne']
  have h := mul_le_mul_of_nonneg_left (neg_log_one_sub_rejection_tolerance_le he.le heh) (Nat.cast_nonneg (α:=ℝ) k)
  have hN : (k:ℝ)*(2*e) ≤ ε/2 := rejection_budget_total k (half_pos hε).le
  linarith only [h,hN]

end SqrtDiffusion.Simulation.CCDR
