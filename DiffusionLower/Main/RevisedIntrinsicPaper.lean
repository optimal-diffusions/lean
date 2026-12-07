import DiffusionLower.Main.RevisedIntrinsicForward
import DiffusionLower.Ambiguity.RevisedTheorem51
import DiffusionLower.Model.RevisedPositiveOptimal

/-! Revised Theorem 6.1, unrestricted or under the actual intrinsic smooth cap. -/
open MeasureTheory
open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section

universe u

theorem intrinsic_forward_paper :
    ∃ d₀ : ℕ, ∃ CScore CLip eps₀ cQuery : ℝ,
      1 ≤ d₀ ∧ 0 < CScore ∧ 1 ≤ CLip ∧ 0 < eps₀ ∧ 0 < cQuery ∧
      ∀ (d : ℕ) (D δ esc eps : ℝ), 1 ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < eps → eps ≤ eps₀ →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc)),
          intrinsicApproxScoreClass d D δ esc CLip ⊆ S →
          positiveTerminatesOn A μ S → positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) →
          esc^2 ≤ CScore*eps^2/paperAccuracyLog d δ eps ∧
          ((d₀:ℝ) ≤ D →
            ENNReal.ofReal (cQuery*max 1 (max (windowTerm D esc) (D*esc^2/eps^2))) ≤
              positiveCountOn A μ S) := by
  obtain ⟨K,C₁,η,hK,hC₁,hη,_,hNecess⟩ := Ambiguity.Revised.revised_theorem_5_1
  obtain ⟨d₀,C₀,hD₀,hC₀,hQuery⟩ := intrinsic_query_forward_of_feasible K hK
  let C := max C₀ C₁
  let eps₀ := min η (1/16)
  let c := intrinsicQueryConstant / max 2 (6*K/Dense.Revised.tailRate)
  have hc : 0 < c := div_pos intrinsicQueryConstant_pos
    ((by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _))
  refine ⟨d₀,K,C,eps₀,c,hD₀,hK,hC₀.trans (le_max_left _ _),
    lt_min hη (by norm_num),hc,?_⟩
  intro d D δ esc eps hD hDd hδ hδ' he he' hp hp' Ω _ A μ _ S hS hExact hKL
  have hd1 : (1:ℝ) ≤ d := hD.trans hDd
  have hd : 0 < d := by exact_mod_cast hd1
  let T := intrinsicApproxScoreClass d D δ esc C
  have hClass : Ambiguity.Revised.commonApproxScoreClass d D δ esc C₁ ⊆ S := by
    intro I hI
    apply hS
    have hC : C₁ ≤ C*D :=
      (le_mul_of_one_le_right hC₁.le hD).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hD))
    refine ⟨hI.1,fun t ht x y => ?_⟩
    exact (hI.2 t ht x y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hC hδ.le) (norm_nonneg _))
  have hFeasible : esc^2 ≤ K*eps^2/paperAccuracyLog d δ eps :=
    hNecess d D δ eps esc Ω A μ S hd hD hδ hδ' hp (hp'.trans (min_le_left _ _)) hClass hKL
  refine ⟨hFeasible,fun hDD => ?_⟩
  have hT : positiveTerminatesOn A μ T := term_mono A μ hS hExact
  have hKLT : positiveForwardKLOn A μ T ≤ ENNReal.ofReal (eps^2) :=
    (forward_mono A μ hS).trans hKL
  exact (hQuery C (le_max_left _ _) d D δ esc eps hDD hDd hδ hδ' he he' hp
    (hp'.trans (min_le_right _ _)) hFeasible Ω A μ hT hKLT).trans (count_mono A μ hS)

end
end DiffusionLower.RevisedPadding
