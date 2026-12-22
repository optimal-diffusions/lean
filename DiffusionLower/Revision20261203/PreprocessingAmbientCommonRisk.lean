import DiffusionLower.Revision20261203.PreprocessingAmbientInputPairData
import DiffusionLower.Revision20261203.PreprocessingConditionalMetricKernels
import DiffusionLower.Revision20261203.FullFieldCommonOutput

/-! Tiny accuracy: an actual admissible common-score pair, with
identical full conditional outputs on matching data and offline seeds.
No query bound is imposed on either stage of the sampler. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4000000

variable {d N : ℕ} {δ esc β h : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

abbrev PairData (d N : ℕ) := Fin N → Euc d

def ambientConditionalOutput
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (fresh : Measure Λ) (s : Field d) (x : PairData d N × Ω) : Measure (Euc d) :=
  let oracle := fun q : PositiveQuery d => s q.val.1 q.val.2
  fresh.map (fun l => F.result oracle ((x.1,A.result oracle x),l))

theorem ambientConditionalOutput_probability
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (s : Field d)
    (hs : Measurable (Function.uncurry s)) (x : PairData d N × Ω) :
    IsProbabilityMeasure (ambientConditionalOutput A F fresh s x) := by
  let o := fun q : PositiveQuery d => s q.val.1 q.val.2
  have ho : Measurable o := hs.comp measurable_subtype_coe
  let f : Λ → Euc d := fun l => F.result o ((x.1,A.result o x),l)
  have hf : Measurable f := (F.measurable_result' ho).comp measurable_prodMk_left
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

theorem checked_ambient_pair_tiny_conditional_incompatible
    (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (hβ0 : 0<β) (hβ : β≤exp (-64)) (hβ1 : β≤1/4)
    (hh : 0≤h) (hh1 : h≤1)
    (hErr : 5*h^2*(β/log (sqrt (d/(2*β))/(4*sqrt δ*log (1/β))))≤esc^2)
    (kind : TrainingKind) (offline : Measure Ω) [IsProbabilityMeasure offline]
    (hSmall : (N:ℝ)*(h*β)≤1/2)
    (u v : (PairData d N × Ω) → ℝ) (hu : ∀ x, 0≤u x) (hv : ∀ x, 0≤v x)
    {α Δ : ℝ} (hα : 0≤α) (hSep : 4*α<Δ) (hMatch : ∀ x, Δ≤u x+v x) :
    let W := ambient_manuscript_input_pair hd hδ hδ1 hβ0 hβ hβ1 hh hh1 hErr
    let P := (Measure.pi (fun _ : Fin N => diffusionObservation kind δ W.P.prior)).prod offline
    let Q := (Measure.pi (fun _ : Fin N => diffusionObservation kind δ W.Q.prior)).prod offline
    Integrable u P → Integrable v Q →
    (∫ x, u x ∂P)≤α → (∫ x, v x ∂Q)≤α → False := by
  intro W P Q hUP hVQ hU hV
  obtain ⟨C,D,hC,hD,hP,hQ⟩ :=
    ambient_checked_pair_original_training_mixtures hd hδ hδ1 hβ0 hβ hβ1 hh hh1 hErr kind
  let _ (i : Fin N) : IsProbabilityMeasure ((fun _ : Fin N => C) i) := hC
  let _ (i : Fin N) : IsProbabilityMeasure ((fun _ : Fin N => D) i) := hD
  have hpq : β≤(1+h)*β := by nlinarith only [mul_nonneg hh hβ0.le]
  have hq : (1+h)*β≤1 := by nlinarith only [mul_le_mul_of_nonneg_right hh1 hβ0.le,hβ1]
  have hN : (N:ℝ)*((1+h)*β-β)≤1/2 := by
    rw [show (1+h)*β-β=h*β by ring]
    exact hSmall
  have h₂ := commonSeededTraining_expected_conditional_risk_incompatible
    (fun _ : Fin N => C) (fun _ : Fin N => D) hβ0.le hpq hq hN offline u v hu hv hα hSep
    (fun D ω => hMatch (D,ω))
  change diffusionObservation kind δ W.P.prior = commonTrainingMixture C D β at hP
  change diffusionObservation kind δ W.Q.prior = commonTrainingMixture C D ((1+h)*β) at hQ
  have hPe : P=(Measure.pi (fun _ : Fin N => commonTrainingMixture C D β)).prod offline := by
    unfold P
    rw [hP]
  have hQe : Q=(Measure.pi (fun _ : Fin N => commonTrainingMixture C D ((1+h)*β))).prod offline := by
    unfold Q
    rw [hQ]
  rw [← hPe,← hQe] at h₂
  exact h₂ hUP hVQ hU hV

theorem ambient_pair_event_TV_common_lower (W : AmbientInputPair d δ esc β h)
    (R : Measure (Euc d)) [IsProbabilityMeasure R] :
    h*β/3 ≤ totalVariationDistance W.P.target R+totalVariationDistance W.Q.target R := by
  have hP := abs_measureReal_sub_le_totalVariationDistance W.P.target R W.event W.event_measurable
  have hQ := abs_measureReal_sub_le_totalVariationDistance W.Q.target R W.event W.event_measurable
  linarith only [hP,hQ,W.event_gap,neg_le_abs (W.P.target.real W.event-R.real W.event),
    le_abs_self (W.Q.target.real W.event-R.real W.event)]

theorem ambient_pair_event_H_common_lower (W : AmbientInputPair d δ esc β h)
    (hβ0 : 0<β) (hh : 0≤h) (R : Measure (Euc d)) [IsProbabilityMeasure R] :
    h*sqrt β/(6*sqrt 3)≤sqrt (squaredHellinger W.P.target R)+sqrt (squaredHellinger W.Q.target R) := by
  let P := W.P.target.real W.event
  let Q := W.Q.target.real W.event
  let Z := R.real W.event
  have hP : 0≤P := W.event_p_nonneg
  have hPQ : P≤Q := by
    have H := W.event_gap
    change h*β/3≤Q-P at H
    linarith only [H,div_nonneg (mul_nonneg hh hβ0.le) (by norm_num : (0:ℝ)≤3)]
  have hQ : Q≤3*β := W.event_q_small
  have hS : sqrt P+sqrt Q≤2*(sqrt 3*sqrt β) := by
    have H := sqrt_le_sqrt hQ
    rw [sqrt_mul (by norm_num : (0:ℝ)≤3)] at H
    linarith only [H, sqrt_le_sqrt hPQ]
  have he : (sqrt Q-sqrt P)*(sqrt P+sqrt Q)=Q-P := by
    nlinarith only [sq_sqrt hP,sq_sqrt (hP.trans hPQ)]
  have hBd := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr (sqrt_le_sqrt hPQ))
  rw [he] at hBd
  have hroot : h*sqrt β/(6*sqrt 3)≤sqrt Q-sqrt P := by
    have hPos : 0<6*sqrt (3:ℝ) := by positivity
    apply (div_le_iff₀ hPos).2
    have hTmp : h*β/3≤(sqrt Q-sqrt P)*(2*(sqrt 3*sqrt β)) := W.event_gap.trans hBd
    have hrp : 0<sqrt β := sqrt_pos.2 hβ0
    apply (mul_le_mul_iff_right₀ hrp).1
    have hSqr : h*(sqrt β)^2=h*β := by rw [sq_sqrt hβ0.le]
    nlinarith only [hTmp,hSqr]
  have hp := sqrt_le_sqrt (ConditionalHellinger.event_root_gap_le W.P.target R W.event_measurable)
  have hq := sqrt_le_sqrt (ConditionalHellinger.event_root_gap_le W.Q.target R W.event_measurable)
  rw [sqrt_sq_eq_abs] at hp hq
  change |sqrt P-sqrt Z|≤_ at hp
  change |sqrt Q-sqrt Z|≤_ at hq
  linarith only [hroot,hp,hq,neg_le_abs (sqrt P-sqrt Z),le_abs_self (sqrt Q-sqrt Z)]

end
end DiffusionLower.Revision20261203
