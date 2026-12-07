import DiffusionLower.Ambiguity.RevisedTerminalKL
import DiffusionLower.Ambiguity.RevisedTwoAtomCells
import DiffusionLower.Ambiguity.RevisedTwoAtomCalibration

/-! The two-atom code's actual common-output ordinary KL separation. -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Ambiguity.Revised

def allowedAccuracy : ℝ := min (1/32) (Real.sqrt (betaCap/32))

theorem allowedAccuracy_pos : 0 < allowedAccuracy := by
  unfold allowedAccuracy
  have := betaCap_pos
  positivity

def hardBeta (d : ℕ) (δ eps : ℝ) : ℝ := 32*eps^2 / targetRarity d δ eps

theorem targetRarity_ge_one {d : ℕ} (hd : 0 < d) {δ eps : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < eps) (he4 : eps ≤ 1/4) :
    1 ≤ targetRarity d δ eps := by
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hσ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hσ1 : Real.sqrt δ ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by simpa using hδ1)
  have hh : 4 ≤ (d:ℝ)/(Real.sqrt δ*eps) := by
    apply (le_div_iff₀ (mul_pos hσ he)).2
    have h := mul_le_mul_of_nonneg_right hσ1 he.le
    nlinarith only [hdR,h,he4]
  unfold targetRarity
  apply (Real.le_log_iff_exp_le (div_pos (by linarith : (0:ℝ) < d) (mul_pos hσ he))).2
  exact (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 4)).trans hh

theorem hardBeta_bounds {d : ℕ} (hd : 0 < d) {δ eps : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < eps) (he0 : eps ≤ allowedAccuracy) :
    0 < hardBeta d δ eps ∧ hardBeta d δ eps ≤ betaCap ∧ hardBeta d δ eps ≤ eps := by
  have he32 : eps ≤ 1/32 := he0.trans (min_le_left _ _)
  have he4 : eps ≤ 1/4 := he32.trans (by norm_num)
  have heS : eps ≤ Real.sqrt (betaCap/32) := he0.trans (min_le_right _ _)
  have hg := targetRarity_ge_one hd hδ hδ1 he he4
  have hg0 : 0 < targetRarity d δ eps := by linarith
  unfold hardBeta
  refine ⟨by positivity, ?_, ?_⟩
  · have hsq := (sq_le_sq₀ he.le (Real.sqrt_nonneg _)).2 heS
    rw [Real.sq_sqrt (div_nonneg betaCap_pos.le (by norm_num))] at hsq
    apply (div_le_iff₀ hg0).2
    have hCaps := mul_le_mul_of_nonneg_left hg betaCap_pos.le
    linarith only [hsq,hCaps]
  · apply (div_le_iff₀ hg0).2
    have h := mul_le_mul_of_nonneg_right he32 he.le
    have hp := mul_le_mul_of_nonneg_left hg he.le
    nlinarith only [h,hp]

theorem hardBeta_rarity {d : ℕ} (hd : 0 < d) {δ eps : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < eps) (he0 : eps ≤ allowedAccuracy) :
    targetRarity d δ eps ≤ packingRarity d (hardBeta d δ eps) δ := by
  have hβ := hardBeta_bounds hd hδ hδ1 he he0
  have hσ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hσ1 : Real.sqrt δ ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by simpa using hδ1)
  have hmul : hardBeta d δ eps*δ ≤ Real.sqrt δ*eps := by
    have h := mul_le_mul_of_nonneg_right hβ.2.2 hσ.le
    have h' := mul_le_mul_of_nonneg_left hσ1 hβ.1.le
    have h'' := mul_le_mul_of_nonneg_right h' hσ.le
    calc
      hardBeta d δ eps*δ = hardBeta d δ eps*(Real.sqrt δ)^2 := by rw [Real.sq_sqrt hδ.le]
      _ ≤ Real.sqrt δ*eps := by nlinarith only [h,h'']
  unfold targetRarity packingRarity
  exact Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hβ.1 hδ) hmul)

set_option maxHeartbeats 650000 in
/-- Arbitrary common Q fails on the genuine physical two-atom codebook. -/
theorem twoAtom_terminal_obstruction {d : ℕ} (hd : 0 < d) {β δ : ℝ}
    (hβ : 0 < β) (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (Q : Measure (Euc d)) [IsProbabilityMeasure Q] :
    ∃ j : Fin (atomCount d β δ),
      ENNReal.ofReal (β*packingRarity d β δ/16) ≤
        klDiv (smoothed (twoAtoms hd β (atomLocation d β δ j) hβ.le hβ1).prior δ) Q := by
  let N := atomCount d β δ
  let Γ := fun j : Fin N => terminalCell hd δ (atomLocation d β δ j)
  let P := fun j : Fin N => smoothed (twoAtoms hd β (atomLocation d β δ j) hβ.le hβ1).prior δ
  let _ (j : Fin N) : IsProbabilityMeasure (P j) := isProbabilityMeasure_smoothed _ _
  have hN := packing_positive_and_log_bound hd hβ hβcap hδ hδ1
  have hL := packingRarity_ge_large hd hβ hβcap hδ hδ1
  have hT := packing_separation_and_tail hd hβ hβcap hδ hδ1
  obtain ⟨j,hj⟩ := rare_cell_minimax hN.1 P Q Γ
    (fun _ => measurableSet_terminalCell _ _ _) (terminal_cells_pairwise hd hδ)
    (fun j => own_terminal_mass hd hβ.le hβ1 hδ)
    (fun j => union_terminal_mass (a:=atomLocation d β δ j) hd hβ hβcap hδ hT.1 hT.2)
  refine ⟨j,?_⟩
  apply (ENNReal.ofReal_le_ofReal ?_).trans hj
  have hlog : Real.log (2:ℝ) ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).2 (by
      linarith only [Real.add_one_le_exp (1:ℝ)])
  have hnlog : (8:ℝ)*Real.log 2 ≤ Real.log (N:ℝ) := by
    have hh : packingRarity d β δ/4 ≤ Real.log (N:ℝ) := hN.2
    linarith only [hL,hlog,hh]
  have hh := mul_le_mul_of_nonneg_right hN.2 hβ.le
  have hK := mul_le_mul_of_nonneg_right hnlog hβ.le
  nlinarith only [hh,hK]

end DiffusionLower.Ambiguity.Revised
