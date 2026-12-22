import DiffusionLower.Main.RevisedIntrinsicPaper
import DiffusionLower.Revision20261203.FullRangeRemainder

/-! Section 5.1's original ambient logarithm with intrinsic covering budget,
requiring only smoothness of the supplied field. The altered two-score class
uses Lemma 5.2 for its query assembly, not this separate two-atom witness. -/

open MeasureTheory Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

open RevisedPadding Ambiguity.Revised
universe u

theorem ambient_log_le_twice_previous {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    log (d/(δ*ε)) ≤ 2*paperAccuracyLog d δ ε := by
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans_le hdR
  have hS : 0 < sqrt δ := sqrt_pos.2 hδ
  have hR : 0 < (d:ℝ)/(sqrt δ*ε) := by positivity
  have hEq : ((d:ℝ)/(sqrt δ*ε))^2 = d^2/(δ*ε^2) := by
    rw [div_pow,mul_pow,sq_sqrt hδ.le]
  have hcomp : (d:ℝ)/(δ*ε) ≤ ((d:ℝ)/(sqrt δ*ε))^2 := by
    rw [hEq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hde := hε1.trans hdR
    nlinarith [mul_le_mul_of_nonneg_left hde (show 0 ≤ (d:ℝ)*δ*ε from by positivity)]
  exact (log_le_log (by positivity) hcomp).trans_eq (by rw [log_pow]; rfl)

private theorem ambient_accuracy_factor_two {d : ℕ} (hd : 1 ≤ d) {δ ε K : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1/4) (hK : 0 ≤ K) :
    K*ε^2/paperAccuracyLog d δ ε ≤ 2*K*ε^2/log (d/(δ*ε)) := by
  have hOld : 0 < paperAccuracyLog d δ ε := by
    have he : 1 < (1:ℝ)/ε := (lt_div_iff₀ hε).2 (by linarith)
    have h := log_inv_eps_le_accuracyLog hd hδ hδ1 hε
    exact (log_pos he).trans_le (by simpa only [one_div] using h)
  have hNew := hOld.trans_le (ambient_log_dominates_previous hd hδ hδ1 hε)
  apply (div_le_div_iff₀ hOld hNew).2
  have h := mul_le_mul_of_nonneg_left (ambient_log_le_twice_previous hd hδ hε
    (hε1.trans (by norm_num))) (mul_nonneg hK (sq_nonneg ε))
  nlinarith

/-- The ambient logarithmic tolerance is already necessary for covering
budget `D ≥ 1`, even for arbitrary full-information output rules. -/
theorem intrinsic_forward_necessary_accuracy_entire_field :
    ∃ K C η : ℝ, 0 < K ∧ 0 < C ∧ 0 < η ∧
      ∀ (d : ℕ) (D δ esc ε : ℝ), 1 ≤ d → 1 ≤ D → 0 < δ → δ ≤ 1 →
        0 < ε → ε ≤ η →
        ∀ (out : Field d → Measure (Euc d)), (∀ f, IsProbabilityMeasure (out f)) →
          (∀ I : Input d D δ esc, I ∈ commonApproxScoreClass d D δ esc C →
            InformationTheory.klDiv I.target (out I.field) ≤ ENNReal.ofReal (ε^2)) →
          esc^2 < K*ε^2/log (d/(δ*ε)) := by
  obtain ⟨M,hM,hχ⟩ := Dense.exists_bound_deriv_cutoff
  refine ⟨2*accuracyCoefficient M,commonClassCoefficient M,allowedAccuracy,
    mul_pos (by norm_num) (accuracyCoefficient_pos M),commonClassCoefficient_pos hM,
    allowedAccuracy_pos,?_⟩
  intro d D δ esc ε hd hD hδ hδ1 hε hε0 out hProb hRisk
  by_contra! hBad
  have hε1 : ε ≤ 1/4 := hε0.trans ((min_le_left _ _).trans (by norm_num))
  have hFeas := (ambient_accuracy_factor_two hd hδ hδ1 hε hε1
    (accuracyCoefficient_pos M).le).trans hBad
  have hHard : accuracyCoefficient M*ε^2/targetRarity d δ ε ≤ esc^2 := by
    simpa only [targetRarity,paperAccuracyLog] using hFeas
  obtain ⟨s,_,_,hObs⟩ := entire_common_score_obstruction (zero_lt_one.trans_le hd)
    hD hδ hδ1 hε hε0 hM hχ hHard
  obtain ⟨I,hI,hMember,_,hKL⟩ := hObs (out s) (hProb s)
  exact (not_lt_of_ge (by simpa only [hI] using hRisk I hMember)) hKL

/-- Both forward-KL conclusions of §5.1 on the same approximate-score class,
with the physical log printed in the revised manuscript. -/
theorem intrinsic_forward_approx_full_range :
    ∃ d₀ : ℕ, ∃ K C η c : ℝ, 1 ≤ d₀ ∧ 0 < K ∧ 1 ≤ C ∧ 0 < η ∧ 0 < c ∧
      ∀ (d : ℕ) (D δ esc ε : ℝ), 1 ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 ≤ esc → esc ≤ 1 → 0 < ε → ε ≤ η →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc)),
          intrinsicApproxScoreClass d D δ esc C ⊆ S →
          positiveTerminatesOn A μ S → positiveForwardKLOn A μ S ≤ ENNReal.ofReal (ε^2) →
          esc^2 ≤ K*ε^2/log (d/(δ*ε)) ∧ ((d₀:ℝ) ≤ D →
            ENNReal.ofReal (c*max 1 (max (windowTerm D esc) (D*esc^2/ε^2))) ≤
              positiveCountOn A μ S) := by
  obtain ⟨d₀,K,C,η₀,c,hd₀,hK,hC,hη,hc,hProof⟩ := intrinsic_forward_paper
  let η := min η₀ (1/4)
  refine ⟨d₀,2*K,C,η,c,hd₀,by positivity,hC,lt_min hη (by norm_num),hc,?_⟩
  intro d D δ esc ε hD hDd hδ hδ1 he he1 hε hε0 Ω _ A μ _ S hSub hTerm hRisk
  have hd : 1 ≤ d := by exact_mod_cast hD.trans hDd
  obtain ⟨hFloor,hQuery⟩ := hProof d D δ esc ε hD hDd hδ hδ1 he he1 hε
    (hε0.trans (min_le_left _ _)) Ω A μ S hSub hTerm hRisk
  exact ⟨hFloor.trans (ambient_accuracy_factor_two hd hδ hδ1 hε
    (hε0.trans (min_le_right _ _)) hK.le),hQuery⟩

end
end DiffusionLower.Revision20261203
