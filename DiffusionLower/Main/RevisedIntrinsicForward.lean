import DiffusionLower.Main.RevisedIntrinsicFullRate

/-! Same-class forward intrinsic assembly, separating the score-identifiability
certificate of Section 5 from the actual calibrated query lower bound. -/

open MeasureTheory
open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section

variable {d : ℕ} {D δ esc : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω]
variable (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω)

theorem count_mono {S T : Set (Input d D δ esc)} (hST : S ⊆ T) :
    positiveCountOn A μ S ≤ positiveCountOn A μ T := by
  apply iSup_le
  intro I
  exact positive_expectedCount_le_countOn A μ T ⟨I.val,hST I.property⟩

theorem term_mono {S T : Set (Input d D δ esc)} (hST : S ⊆ T)
    (hT : positiveTerminatesOn A μ T) : positiveTerminatesOn A μ S :=
  fun I => hT ⟨I.val,hST I.property⟩


theorem forward_mono {S T : Set (Input d D δ esc)} (hST : S ⊆ T) :
    positiveForwardKLOn A μ S ≤ positiveForwardKLOn A μ T := by
  apply iSup_le
  intro I
  exact positive_forwardKL_le_on A μ T ⟨I.val,hST I.property⟩

theorem reverse_mono {S T : Set (Input d D δ esc)} (hST : S ⊆ T) :
    positiveReverseKLOn A μ S ≤ positiveReverseKLOn A μ T := by
  apply iSup_le
  intro I
  exact positive_reverseKL_le_on A μ T ⟨I.val,hST I.property⟩

theorem intrinsicApprox_mono {C C' : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) (h : C ≤ C') :
    intrinsicApproxScoreClass d D δ esc C ⊆ intrinsicApproxScoreClass d D δ esc C' := by
  intro I hI
  refine ⟨hI.1,fun t ht x y => ?_⟩
  exact (hI.2 t ht x y).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hD) hδ.le) (norm_nonneg _))

theorem intrinsicBoth_mono {C C' : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) (h : C ≤ C') :
    intrinsicBothScoresClass d D δ esc C ⊆ intrinsicBothScoresClass d D δ esc C' := by
  intro I hI
  refine ⟨intrinsicApprox_mono hD hδ h hI.1,fun t ht x y => ?_⟩
  exact (hI.2 t ht x y).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hD) hδ.le) (norm_nonneg _))

universe u

theorem intrinsic_query_forward_of_feasible (K : ℝ) (hK : 0 < K) :
    ∃ d₀ : ℕ, ∃ C₀ : ℝ, 1 ≤ d₀ ∧ 1 ≤ C₀ ∧
      ∀ C, C₀ ≤ C → ∀ (d : ℕ) (D δ esc eps : ℝ),
        (d₀:ℝ) ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < eps → eps ≤ 1/16 →
        esc^2 ≤ K*eps^2/paperAccuracyLog d δ eps →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ],
          let S := intrinsicApproxScoreClass d D δ esc C
          positiveTerminatesOn A μ S → positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) →
          ENNReal.ofReal ((intrinsicQueryConstant/max 2 (6*K/Dense.Revised.tailRate))*max 1
            (max (windowTerm D esc) (D*esc^2/eps^2))) ≤ positiveCountOn A μ S := by
  obtain ⟨d₀,C₀,hC₀,hd₀,hq⟩ := intrinsic_query_both_kl
  refine ⟨d₀,C₀,hd₀,hC₀,?_⟩
  intro C hC d D δ esc eps hD hDd hδ hδ' he he' hp hp' hfeas Ω _ A μ _ S hterm hKL
  have hd₀R : (1:ℝ) ≤ (d₀:ℝ) := by exact_mod_cast hd₀
  have hdR : (1:ℝ) ≤ (d:ℝ) := (hd₀R.trans hD).trans hDd
  have hd : 1 ≤ d := by exact_mod_cast hdR
  have hD0 : 0 ≤ D := zero_le_one.trans (hd₀R.trans hD)
  let T := intrinsicBothScoresClass d D δ esc C₀
  have hTS : T ⊆ S := fun _ hI => intrinsicApprox_mono hD0 hδ hC hI.1
  have ht := term_mono A μ hTS hterm
  have hf := (forward_mono A μ hTS).trans hKL
  have hQ := (hq d D δ esc eps hD hDd hδ hδ' he he' hp hp' Ω A μ ht (Or.inl hf)).trans
    (count_mono A μ hTS)
  have hR := massTerm_remove_of_feasible hd hδ hδ' hp hp' hD0 hK hfeas
  exact remove_rate ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)) intrinsicQueryConstant_pos hR hQ

end
end DiffusionLower.RevisedPadding
