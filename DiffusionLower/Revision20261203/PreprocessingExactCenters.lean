import DiffusionLower.Revision20261203.PreprocessingHammingCenters
import DiffusionLower.Revision20261203.PreprocessingSignRecognition
import DiffusionLower.Revision20261203.PreprocessingTrainingRows

/-! Instantiate the actual signed hard family by well-separated physical
points at the exact smoothing scale. -/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

theorem exact_score_centers {M d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    (hSize : (2*M:ℝ) ≤ (41/40:ℝ)^d) :
    ∃ zPlus zMinus : Fin M → Euc d,
      (∀ i : Fin M × Bool, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*d) ∧
      (∀ i j : Fin M × Bool, i ≠ j → δ*d ≤
        ‖signedLabeledCenter zPlus zMinus i-signedLabeledCenter zPlus zMinus j‖^2) := by
  classical
  obtain ⟨S,hSep,hCard⟩ := exists_many_hamming_centers hd
  have hN : 2*M ≤ S.card := by exact_mod_cast hSize.trans hCard
  have hK : Fintype.card (Fin M × Bool) ≤ Fintype.card S := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe]
    omega
  let e : (Fin M × Bool) ↪ S := ((Fintype.equivFin (Fin M × Bool)).toEmbedding.trans
    (Fin.castLEEmb hK)).trans (Fintype.equivFin S).symm.toEmbedding
  let z := fun p : Fin M × Bool => signCenter δ (e p).val
  let zPlus := fun i : Fin M => z (i,true)
  let zMinus := fun i : Fin M => z (i,false)
  have hZ (i : Fin M × Bool) : signedLabeledCenter zPlus zMinus i=z i := by
    rcases i with ⟨i,s⟩
    cases s <;> rfl
  refine ⟨zPlus,zMinus,?_,?_⟩
  · intro i
    rw [hZ]
    exact signCenter_norm_sq hδ.le _
  · intro i j hij
    rw [hZ,hZ]
    change δ*d ≤ ‖signCenter δ (e i).val - signCenter δ (e j).val‖^2
    rw [signCenter_dist_sq hδ.le]
    have hh := hSep _ (e i).2 _ (e j).2
      (fun H => hij (e.injective (Subtype.ext H)))
    have H : (d:ℝ) ≤ 4*(hammingDist (e i).val (e j).val:ℝ) := by exact_mod_cast hh
    nlinarith [mul_le_mul_of_nonneg_left H hδ.le]

theorem exact_score_prior_second_moment {M d : ℕ} (hM : 0 < M) {δ B : ℝ}
    (hB : 0 < B) (u : Euc M) (hu : ∀ i, |u i| ≤ B) (zPlus zMinus : Fin M → Euc d)
    (hNorm : ∀ i : Fin M × Bool, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*d) :
    (∫ x, ‖x‖^2 ∂signedPairPrior zPlus zMinus B u.ofLp)=δ*d := by
  let P := signedPairPrior zPlus zMinus B u.ofLp
  let _ := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  have hAE : ∀ᵐ x ∂P, ‖x‖^2=δ*d := by
    change ∀ᵐ x ∂signedPairPrior zPlus zMinus B u.ofLp, ‖x‖^2=δ*d
    rw [signedPairPrior,ae_finsetSum_measure_iff]
    intro i hi
    apply ae_add_measure_iff.2
    constructor <;> apply Measure.ae_smul_measure _ _ <;> rw [ae_dirac_eq]
    · exact hNorm (i,true)
    · exact hNorm (i,false)
  rw [show (∫ x, ‖x‖^2 ∂signedPairPrior zPlus zMinus B u.ofLp) = ∫ _ : Euc d, δ*d ∂P
    from integral_congr_ae hAE,integral_const]
  simp

theorem exact_score_prior_moment_budget {M d : ℕ} (hM : 0 < M) {δ B : ℝ}
    (hδ : δ ≤ 1) (hB : 0 < B) (u : Euc M) (hu : ∀ i, |u i| ≤ B)
    (zPlus zMinus : Fin M → Euc d)
    (hNorm : ∀ i : Fin M × Bool, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*d) :
    (∫ x, ‖x‖^2 ∂signedPairPrior zPlus zMinus B u.ofLp) ≤ d := by
  rw [exact_score_prior_second_moment hM hB u hu zPlus zMinus hNorm]
  exact (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans_eq (one_mul _)

end
end DiffusionLower.Revision20261203
