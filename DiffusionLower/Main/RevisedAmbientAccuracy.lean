import DiffusionLower.Main.RevisedIntrinsicPaper
import DiffusionLower.Main.RevisedAmbientMain

/-! Ambient Theorem 5.4 and Proposition A.3 of the revised manuscript.
The dimension bound is the ambient dimension; no extra support restriction
is imposed. The positive-variance query type is unchanged. -/

open MeasureTheory
open scoped ENNReal
namespace DiffusionLower.RevisedPadding
noncomputable section
universe u

@[simp] theorem intrinsicApproxScoreClass_ambient (d : ℕ) (δ esc C : ℝ) :
    intrinsicApproxScoreClass d (d:ℝ) δ esc C = revisedApproxScoreClass d d δ esc C := rfl

@[simp] theorem intrinsicBothScoresClass_ambient (d : ℕ) (δ esc C : ℝ) :
    intrinsicBothScoresClass d (d:ℝ) δ esc C = revisedBothScoresClass d d δ esc C := rfl

/-- At positive ambient dimension the covering promise is automatic. -/
theorem admissiblePrior_ambient_iff {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (π : Measure (Euc d)) :
    IsAdmissiblePrior d (d:ℝ) δ π ↔
      IsProbabilityMeasure π ∧ (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ (d:ℝ≥0∞) :=
  ⟨fun h => ⟨h.isProbability,h.second_moment⟩,
    fun h => ⟨h.1,h.2,SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd δ π.support⟩⟩

theorem revised_theorem_5_4 :
    ∃ d₀ : ℕ, ∃ CScore CLip eps₀ cQuery : ℝ,
      1 ≤ d₀ ∧ 0 < CScore ∧ 1 ≤ CLip ∧ 0 < eps₀ ∧ 0 < cQuery ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < eps → eps ≤ eps₀ →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
          revisedApproxScoreClass d d δ esc CLip ⊆ S →
          positiveTerminatesOn A μ S → positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) →
          esc^2 ≤ CScore*eps^2/paperAccuracyLog d δ eps ∧
          ENNReal.ofReal (cQuery*max 1 (max (windowTerm d esc) ((d:ℝ)*esc^2/eps^2))) ≤
            positiveCountOn A μ S := by
  obtain ⟨d₀,K,C,η,c,hd₀,hK,hC,hη,hc,h⟩ := intrinsic_forward_paper
  refine ⟨d₀,K,C,η,c,hd₀,hK,hC,hη,hc,?_⟩
  intro d δ esc eps hd hδ hδ' hesc hesc' he he' Ω _ A μ _ S hS ht hKL
  have hd' : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (hd₀.trans hd)
  obtain ⟨hs,hq⟩ := h d d δ esc eps hd' le_rfl hδ hδ' hesc hesc' he he' Ω A μ S hS ht hKL
  exact ⟨hs,hq (Nat.cast_le.mpr hd)⟩

theorem revised_proposition_A_3 :
    ∃ d₀ : ℕ, ∃ C : ℝ, 1 ≤ d₀ ∧ 1 ≤ C ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 →
        0 < esc → esc ≤ 1 → 0 < eps → eps ≤ 1/16 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
          revisedBothScoresClass d d δ esc C ⊆ S →
          positiveTerminatesOn A μ S →
          (positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) ∨
            positiveReverseKLOn A μ S ≤ ENNReal.ofReal (eps^2)) →
          ENNReal.ofReal (intrinsicQueryConstant*max 1 (max (windowTerm d esc) (massTerm d esc eps)))
            ≤ positiveCountOn A μ S := by
  obtain ⟨d₀,C,hC,hd₀,h⟩ := intrinsic_query_both_kl
  refine ⟨d₀,C,hd₀,hC,?_⟩
  intro d δ esc eps hd hδ hδ' hesc hesc' he he' Ω _ A μ _ S hS ht hKL
  exact (h d d δ esc eps (Nat.cast_le.mpr hd) le_rfl hδ hδ' hesc.le hesc' he he' Ω A μ
    (term_mono A μ hS ht)
    (hKL.imp (fun hF => (forward_mono A μ hS).trans hF)
      (fun hR => (reverse_mono A μ hS).trans hR))).trans (count_mono A μ hS)

/-- Equation (5.9), for any finite upper bound on the actual same-class cost. -/
theorem revised_finite_budget_risk :
    ∃ d₀ : ℕ, ∃ CLip cRisk : ℝ, 1 ≤ d₀ ∧ 1 ≤ CLip ∧ 0 < cRisk ∧
      ∀ (d : ℕ) (δ esc Q : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 ≤ Q →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
          revisedApproxScoreClass d d δ esc CLip ⊆ S →
          positiveTerminatesOn A μ S → positiveCountOn A μ S ≤ ENNReal.ofReal Q →
          ENNReal.ofReal (cRisk*min 1 ((d:ℝ)*esc^2/(Q+1))) ≤ positiveForwardKLOn A μ S := by
  obtain ⟨d₀,K,C,η,c,hd₀,_,hC,hη,hc,h⟩ := revised_theorem_5_4
  let cRisk := min (η^2) c
  have hcRisk : 0 < cRisk := lt_min (sq_pos_of_pos hη) hc
  refine ⟨d₀,C,cRisk,hd₀,hC,hcRisk,?_⟩
  intro d δ esc Q hd hδ hδ' hesc hesc' hQ Ω _ A μ _ S hS ht hCost
  let N : ℝ := (d:ℝ)*esc^2
  let v := cRisk*min 1 (N/(Q+1))
  change ENNReal.ofReal v ≤ _
  by_contra! hBad
  have hv : 0 < v := ENNReal.ofReal_pos.mp (bot_le.trans_lt hBad)
  let e := Real.sqrt v
  have he : 0 < e := Real.sqrt_pos.2 hv
  have he2 : e^2 = v := Real.sq_sqrt hv.le
  have hev : e ≤ η := by
    apply (Real.sqrt_le_left hη.le).2
    exact (mul_le_of_le_one_right hcRisk.le (min_le_left _ _)).trans (min_le_left _ _)
  have hRisk : positiveForwardKLOn A μ S ≤ ENNReal.ofReal (e^2) := by
    rw [he2]
    exact hBad.le
  have hcount := (h d δ esc e hd hδ hδ' hesc hesc' he hev Ω A μ S hS ht hRisk).2
  have hLower : Q+1 ≤ c*(N/e^2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos he)).2
    rw [he2]
    dsimp [v]
    calc
      (Q+1) * (cRisk * min 1 (N/(Q+1)))
          ≤ (Q+1) * (cRisk * (N/(Q+1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hcRisk.le) (by linarith)
      _ = cRisk*N := by field_simp
      _ ≤ c*N := mul_le_mul_of_nonneg_right (min_le_right _ _) (by dsimp [N]; positivity)
  have hq : ENNReal.ofReal (Q+1) ≤ positiveCountOn A μ S := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hcount
    exact hLower.trans (mul_le_mul_of_nonneg_left
      ((le_max_right (windowTerm d esc) _).trans (le_max_right 1 _)) hc.le)
  exact (not_le_of_gt (show Q < Q+1 by linarith))
    (ENNReal.ofReal_le_ofReal_iff hQ |>.mp (hq.trans hCost))

/-- Equation (5.9) with (Q) instantiated to the actual finite worst-case
expected query count of the same execution. -/
theorem revised_actual_finite_budget_risk :
    ∃ d₀ : ℕ, ∃ CLip cRisk : ℝ, 1 ≤ d₀ ∧ 1 ≤ CLip ∧ 0 < cRisk ∧
      ∀ (d : ℕ) (δ esc : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
          revisedApproxScoreClass d d δ esc CLip ⊆ S →
          positiveTerminatesOn A μ S → positiveCountOn A μ S ≠ ⊤ →
          ENNReal.ofReal (cRisk*min 1 ((d:ℝ)*esc^2/((positiveCountOn A μ S).toReal+1))) ≤
            positiveForwardKLOn A μ S := by
  obtain ⟨d₀,C,c,hd₀,hC,hc,h⟩ := revised_finite_budget_risk
  refine ⟨d₀,C,c,hd₀,hC,hc,?_⟩
  intro d δ esc hd hδ hδ' hesc hesc' Ω _ A μ _ S hS ht hfinite
  exact h d δ esc (positiveCountOn A μ S).toReal hd hδ hδ' hesc hesc'
    ENNReal.toReal_nonneg Ω A μ S hS ht (ENNReal.ofReal_toReal hfinite).ge

end
end DiffusionLower.RevisedPadding
