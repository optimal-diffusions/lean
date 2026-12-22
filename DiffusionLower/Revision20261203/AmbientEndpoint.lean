import DiffusionLower.Revision20261203.AmbientInputPair
import DiffusionLower.Revision20261203.FullFieldCommonOutput

/-! Theorem 4.4 in the December 3 manuscript, including literal full
information about the score field, with no assumed query bound. -/

open MeasureTheory Set Real SqrtDiffusion

namespace DiffusionLower.Revision20261203

noncomputable section

private theorem ambient_beta_cap_quarter : exp (-(64:ℝ)) ≤ 1/4 := by
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (64:ℝ)]

private theorem hellinger_congr_second {α : Type*} [MeasurableSpace α]
    (P M N : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure M]
    [IsProbabilityMeasure N] (h : M = N) : squaredHellinger P M = squaredHellinger P N := by
  subst N
  rfl

private theorem tv_congr_second {α : Type*} [MeasurableSpace α]
    (P M N : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure M]
    [IsProbabilityMeasure N] (h : M = N) :
    totalVariationDistance P M = totalVariationDistance P N := by
  subst N
  rfl

variable {d : ℕ} {δ esc : ℝ}

private theorem ambient_hellinger_necessary_score_accuracy_extensional
    {ε : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/32) (hε1 : ε ≤ 1/1024)
    (out : Input d d δ esc → Measure (Euc d))
    (hProb : ∀ I, IsProbabilityMeasure (out I))
    (hExt : ∀ I J : Input d d δ esc, I.field = J.field → out I = out J)
    (hRisk : ∀ I : Input d d δ esc, I ∈ revisedBothScoresClass d d δ esc 3072 →
      @squaredHellinger (Euc d) _ I.target (out I) inferInstance (hProb I) ≤ ε^2) :
    esc^2 < 20480*ε^2/log (d/(δ*ε)) := by
  by_contra! hEsc
  let β := 1024*ε^2
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hβ0,hβ,hLoss⟩ := ambient_hellinger_loss_calibrated hdR hδ hδ1 hε hε0 hε1
  have hErr : 5*(1:ℝ)^2*(β/log (sqrt (d/(2*β))/(4*sqrt δ*log (1/β)))) ≤ esc^2 := by
    simp only [one_pow,mul_one]; exact hLoss.trans hEsc
  let W := ambient_manuscript_input_pair hd hδ hδ1 hβ0 hβ
    (hβ.trans ambient_beta_cap_quarter) zero_le_one le_rfl hErr
  let _ := hProb W.P
  let _ := hProb W.Q
  have h1 := hRisk W.P W.bothP
  have h2 := hRisk W.Q W.bothQ
  have hSame := hExt W.P W.Q W.same
  have h2' : squaredHellinger W.Q.target (out W.P) ≤ ε^2 := by
    rw [hellinger_congr_second W.Q.target (out W.P) (out W.Q) hSame]
    exact h2
  have H := hellinger_common_law_event W.P.target W.Q.target (out W.P) W.event_measurable
    hβ0 zero_le_one hε.le W.event_p_nonneg W.event_q_small W.event_gap h1 h2'
  change (1:ℝ)^2*(1024*ε^2) ≤ 432*ε^2 at H
  nlinarith [sq_pos_of_pos hε]

private theorem ambient_tv_necessary_score_accuracy_extensional
    {ε : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/12)
    (out : Input d d δ esc → Measure (Euc d))
    (hProb : ∀ I, IsProbabilityMeasure (out I))
    (hExt : ∀ I J : Input d d δ esc, I.field = J.field → out I = out J)
    (hRisk : ∀ I : Input d d δ esc, I ∈ revisedBothScoresClass d d δ esc 3072 →
      @totalVariationDistance (Euc d) _ I.target (out I) inferInstance (hProb I) ≤ ε) :
    esc^2 < (2880/exp (-64))*ε^2/log (exp 1*d/δ) := by
  by_contra! hEsc
  let β := exp (-(64:ℝ))
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hβ0,hh,hh1,hBad,hLoss⟩ := ambient_tv_loss_calibrated hdR hδ hδ1 hε hε0
  let W := ambient_manuscript_input_pair hd hδ hδ1 hβ0 (show β ≤ exp (-64) from le_rfl)
    ambient_beta_cap_quarter hh hh1 (hLoss.trans hEsc)
  let _ := hProb W.P
  let _ := hProb W.Q
  have h1 := hRisk W.P W.bothP
  have h2 := hRisk W.Q W.bothQ
  have hSame := hExt W.P W.Q W.same
  have h2' : totalVariationDistance W.Q.target (out W.P) ≤ ε := by
    rw [tv_congr_second W.Q.target (out W.P) (out W.Q) hSame]
    exact h2
  have H := tv_common_law_event W.P.target W.Q.target (out W.P)
    W.event_measurable W.event_gap h1 h2'
  linarith

/-- Ambient Hellinger necessity even for an arbitrary map from the
entire supplied score field to an output probability law. -/
theorem ambient_hellinger_necessary_score_accuracy_entire_field
    {ε : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/32) (hε1 : ε ≤ 1/1024)
    (out : Field d → Measure (Euc d)) (hProb : ∀ s, IsProbabilityMeasure (out s))
    (hRisk : ∀ I : Input d d δ esc, I ∈ revisedBothScoresClass d d δ esc 3072 →
      @squaredHellinger (Euc d) _ I.target (out I.field) inferInstance (hProb I.field) ≤ ε^2) :
    esc^2 < 20480*ε^2/log (d/(δ*ε)) :=
  ambient_hellinger_necessary_score_accuracy_extensional hd hδ hδ1 hε hε0 hε1
    (fun I => out I.field) (fun I => hProb I.field) (fun _ _ h => congrArg out h) hRisk

/-- Ambient TV necessity even for an arbitrary map from the entire
supplied score field to an output probability law. -/
theorem ambient_tv_necessary_score_accuracy_entire_field
    {ε : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/12)
    (out : Field d → Measure (Euc d)) (hProb : ∀ s, IsProbabilityMeasure (out s))
    (hRisk : ∀ I : Input d d δ esc, I ∈ revisedBothScoresClass d d δ esc 3072 →
      @totalVariationDistance (Euc d) _ I.target (out I.field) inferInstance (hProb I.field) ≤ ε) :
    esc^2 < (2880/exp (-64))*ε^2/log (exp 1*d/δ) :=
  ambient_tv_necessary_score_accuracy_extensional hd hδ hδ1 hε hε0
    (fun I => out I.field) (fun I => hProb I.field) (fun _ _ h => congrArg out h) hRisk

variable {Ω : Type*} [MeasurableSpace Ω]
  (alg : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
  (ω : Measure Ω) [IsProbabilityMeasure ω]

theorem ambient_hellinger_necessary_score_accuracy {ε : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/32) (hε1 : ε ≤ 1/1024)
    (hRisk : positiveSquaredHellingerOn alg ω
      (revisedBothScoresClass d d δ esc 3072) ≤ ε^2) :
    esc^2 < 20480*ε^2/log (d/(δ*ε)) := by
  refine ambient_hellinger_necessary_score_accuracy_extensional hd hδ hδ1 hε hε0 hε1
    (positiveOutput alg ω) (fun I => inferInstance) ?_ ?_
  · intro I J h
    simp only [positiveOutput, Input.positiveOracle, Input.oracle, h]
  · intro I hI
    exact (positive_squaredHellinger_le_on alg ω _ ⟨I,hI⟩).trans hRisk

theorem ambient_tv_necessary_score_accuracy {ε : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/12)
    (hRisk : positiveTVOn alg ω (revisedBothScoresClass d d δ esc 3072) ≤ ε) :
    esc^2 < (2880/exp (-64))*ε^2/log (exp 1*d/δ) := by
  refine ambient_tv_necessary_score_accuracy_extensional hd hδ hδ1 hε hε0
    (positiveOutput alg ω) (fun I => inferInstance) ?_ ?_
  · intro I J h
    simp only [positiveOutput, Input.positiveOracle, Input.oracle, h]
  · intro I hI
    exact (positive_tv_le_on alg ω _ ⟨I,hI⟩).trans hRisk

end
end DiffusionLower.Revision20261203
