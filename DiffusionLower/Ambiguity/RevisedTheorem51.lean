import DiffusionLower.Ambiguity.RevisedTwoAtomInput
import DiffusionLower.Ambiguity.RevisedTwoAtomTerminal

/-! Revised Section 5.1 target-first accuracy obstruction, even with the entire score. -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Ambiguity.Revised

def accuracyCoefficient (M : ℝ) : ℝ := 32*commonRiskConstant M

theorem accuracyCoefficient_pos (M : ℝ) : 0 < accuracyCoefficient M := by
  unfold accuracyCoefficient
  have := commonRiskConstant_pos M
  positivity

set_option maxHeartbeats 800000 in
/-- A fixed admissible smooth score is compatible with different actual
two-atom priors, and *every* proposed common output fails the stated
forward ordinary KL accuracy for at least one such prior. -/
theorem entire_common_score_obstruction
    {d : ℕ} (hd : 0 < d) {D δ eps esc M : ℝ}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < eps) (he0 : eps ≤ allowedAccuracy)
    (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M)
    (hsc : accuracyCoefficient M*eps^2/targetRarity d δ eps ≤ esc^2) :
    ∃ s : Field d, Measurable s.onQueries ∧ IsSmoothField d s ∧
      ∀ (Q : Measure (Euc d)), IsProbabilityMeasure Q →
        ∃ I : Input d D δ esc,
          I.field = s ∧ I ∈ commonApproxScoreClass d D δ esc (commonClassCoefficient M) ∧
          I.prior.support.encard ≤ (2:ℕ) ∧ ENNReal.ofReal (eps^2) < klDiv I.target Q := by
  let β := hardBeta d δ eps
  have hβ := hardBeta_bounds hd hδ hδ1 he he0
  have hBeta0 : 0 < β := hβ.1
  have hBetaCap : β ≤ betaCap := hβ.2.1
  have hBeta1 : β ≤ 1 := hBetaCap.trans (betaCap_le_quarter.trans (by norm_num))
  let s := twoAtomCommonField hd hBeta0.le hBeta1
  refine ⟨s,measurable_twoAtomCommonField hd hBeta0.le hBeta1,
    smooth_twoAtomCommonField hd hBeta0.le hBeta1,fun Q hQ => ?_⟩
  let _ := hQ
  obtain ⟨j,hj⟩ := twoAtom_terminal_obstruction hd hBeta0 hBetaCap hBeta1 hδ hδ1 Q
  have herr : commonRiskConstant M*β ≤ esc^2 := by
    unfold β hardBeta
    unfold accuracyCoefficient at hsc
    exact (le_of_eq (by ring : commonRiskConstant M * (32*eps^2/targetRarity d δ eps) =
      (32*commonRiskConstant M)*eps^2/targetRarity d δ eps)).trans hsc
  let a := atomLocation d β δ j
  have ha := location_in_window hd hBeta0 hBetaCap hδ j
  let I := twoAtomInput (D:=D) hd hD hδ hBeta0 hBetaCap hBeta1 ha hM hχ herr
  refine ⟨I,rfl,twoAtomInput_mem_approxClass hd hD hδ hδ1 hBeta0 hBetaCap hBeta1 ha hM hχ herr le_rfl,
    twoAtoms_support_encard_le hd hBeta0.le hBeta1,?_⟩
  have hl := hardBeta_rarity hd hδ hδ1 he he0
  have hL : 0 < targetRarity d δ eps := by
    have h4 : eps ≤ 1/4 := (he0.trans (min_le_left _ _)).trans (by norm_num)
    exact (by norm_num : (0:ℝ) < 1).trans_le (targetRarity_ge_one hd hδ hδ1 he h4)
  have hlow : eps^2 < β*packingRarity d β δ/16 := by
    calc
      eps^2 < 2*eps^2 := by nlinarith [sq_pos_of_pos he]
      _ = β*targetRarity d δ eps/16 := by
        unfold β hardBeta
        field_simp [hL.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hBeta0.le) (by norm_num)
  exact (ENNReal.ofReal_lt_ofReal_iff ((sq_pos_of_pos he).trans hlow)).2 hlow |>.trans_le hj

universe u

/-- Theorem 5.1, with its physical log and absolute coefficients. The result
covers ambient and arbitrary intrinsic caps D>=1, and the supremum is taken
on the very same selected class. No stopping assumption is needed. -/
theorem revised_theorem_5_1 :
    ∃ CScore CLip eps₀ : ℝ, 0 < CScore ∧ 0 < CLip ∧ 0 < eps₀ ∧ eps₀ ≤ 1/4 ∧
      ∀ (d : ℕ) (D δ eps esc : ℝ) (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc)),
      0 < d → 1 ≤ D → 0 < δ → δ ≤ 1 → 0 < eps → eps ≤ eps₀ →
      commonApproxScoreClass d D δ esc CLip ⊆ S →
      positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) →
      esc^2 ≤ CScore*eps^2/targetRarity d δ eps := by
  obtain ⟨M,hM,hχ⟩ := Dense.exists_bound_deriv_cutoff
  refine ⟨accuracyCoefficient M,commonClassCoefficient M,allowedAccuracy,
    accuracyCoefficient_pos M,commonClassCoefficient_pos hM,allowedAccuracy_pos,
    (min_le_left _ _).trans (by norm_num),?_⟩
  intro d D δ eps esc Ω hΩ A μ hμ S hd hD hδ hδ1 he he0 hClass hRisk
  by_contra! hbad
  obtain ⟨s,hs,_hsmooth,hobstruction⟩ := entire_common_score_obstruction
    (esc:=esc) hd hD hδ hδ1 he he0 hM hχ hbad.le
  let f : PositiveQuery d → Euc d := s.onQueries ∘ Subtype.val
  have hf : Measurable f := hs.comp measurable_subtype_coe
  let Q := μ.map (A.result f)
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (A.measurable_result' hf).aemeasurable).2 inferInstance
  obtain ⟨I,hField,hI,_hSupport,hKL⟩ := hobstruction Q hQ
  let J : S := ⟨I,hClass hI⟩
  have hQEq : Q = positiveOutput A μ I := by
    unfold Q positiveOutput f Input.positiveOracle Input.oracle
    rw [hField]
  rw [hQEq] at hKL
  have hu := (positive_forwardKL_le_on A μ S J).trans hRisk
  exact (not_lt_of_ge hu) hKL

end DiffusionLower.Ambiguity.Revised
