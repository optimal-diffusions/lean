import DiffusionLower.Revision20261203.CompactIntrinsicEndpoint
import DiffusionLower.Revision20261203.FullFieldCommonOutput

/-! Full score field form of both December 3 Lemma 5.2 obstructions. -/

open MeasureTheory Set Real SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

open RevisedPadding (intrinsicBothScoresClass)

variable {d : ℕ} {k δ esc β R b h : ℝ}

private theorem CompactInputPair.intrinsic_both {i : Fin d} (hδ : 0 < δ)
    (W : CompactInputPair d k δ esc (4*sqrt (log (1/β))) R b β h i) :
    W.P ∈ intrinsicBothScoresClass d k δ esc 19 ∧
      W.Q ∈ intrinsicBothScoresClass d k δ esc 19 := by
  refine ⟨⟨⟨W.smooth_P, W.lip_P δ le_rfl⟩, ?_⟩,
    ⟨⟨W.smooth_Q, ?_⟩, W.lip_Q δ le_rfl⟩⟩
  · intro t ht x y
    rw [W.exact_P t (hδ.trans_le ht), W.exact_P t (hδ.trans_le ht)]
    exact W.lip_P δ le_rfl t ht x y
  · rw [← W.same]
    exact W.lip_P δ le_rfl

private theorem CompactInputPair.event_target {i : Fin d}
    (W : CompactInputPair d k δ esc (4*sqrt (log (1/β))) R b β h i)
    {E : Set ℝ} (hE : MeasurableSet E) :
    let f := fun x : Euc d => x i/sqrt δ
    W.P.target.real (f ⁻¹' E) =
      (compactBaseLaw (4*sqrt (log (1/β))) R b β).real E ∧
    W.Q.target.real (f ⁻¹' E) =
      (compactChangedLaw (4*sqrt (log (1/β))) R b β h).real E := by
  intro f
  have hf : Measurable f := by unfold f; fun_prop
  exact ⟨by rw [measureReal_def, ← Measure.map_apply hf hE, W.project_P, measureReal_def],
    by rw [measureReal_def, ← Measure.map_apply hf hE, W.project_Q, measureReal_def]⟩

private theorem field_hellinger_congr {X : Type*} [MeasurableSpace X]
    (P M N : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure M]
    [IsProbabilityMeasure N] (h : M = N) : squaredHellinger P M = squaredHellinger P N := by
  subst N
  rfl

private theorem field_tv_congr {X : Type*} [MeasurableSpace X]
    (P M N : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure M]
    [IsProbabilityMeasure N] (h : M = N) :
    totalVariationDistance P M = totalVariationDistance P N := by
  subst N
  rfl

/-- December 3 Lemma 5.2, Hellinger: true arbitrary real-valued accuracy
below the absolute cap, with no e^(-ck) exception. A guarantee over
entire smooth fields also applies to the exact-common-field witness. -/
theorem intrinsic_hellinger_necessary_score_accuracy_entire_field {ε : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 512 ≤ k)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/32) (hε1 : ε ≤ 1/1024)
    (out : Field d → Measure (Euc d)) (hProb : ∀ s, IsProbabilityMeasure (out s))
    (hRisk : ∀ I : Input d k δ esc, I ∈ intrinsicBothScoresClass d k δ esc 19 →
      @squaredHellinger (Euc d) _ I.target (out I.field) inferInstance (hProb I.field) ≤ ε^2) :
    esc^2 < 65536*ε^2/min k (log (d/(δ*ε))) := by
  by_contra! hEsc
  let β := max (1024*ε^2) (exp (-k/8))
  let r := 4*sqrt (log (1/β))
  let R := min (exp (k/4)) (sqrt (d/(δ*β)))
  let b := β/log (R/r)
  let h := 32*ε/sqrt β
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hβmin : exp (-k/8) ≤ β := le_max_right _ _
  have hβmax : β ≤ exp (-64) := by
    refine max_le ?_ (exp_le_exp.mpr (by linarith))
    have H : (32*ε)^2 ≤ (exp (-64))^2 :=
      (sq_le_sq₀ (by positivity) (exp_pos _).le).2 (by linarith)
    have hE : exp (-(64:ℝ)) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    nlinarith [mul_nonneg (exp_pos (-(64:ℝ))).le (sub_nonneg.mpr hE)]
  obtain ⟨hβ0,hβ1,hh,hh1,hBad,hb,hLoss⟩ :=
    compact_hellinger_loss_calibrated hdR hδ hδ1 hk hε hε0 hε1
  obtain ⟨_,hrR,_,_,_,hMass,_,_,_⟩ :=
    compact_parameters_calibrated hdR hδ hδ1 hβ0 hβmin hβmax
  let W := compact_manuscript_input_pair hd hδ hδ1 hk hβ0 hβmin hβmax hh hh1
    (hLoss.trans hEsc)
  obtain ⟨hP,hQ⟩ := W.intrinsic_both hδ
  let E := (fun x : Euc d => x (Fin.castLE hd 0)/sqrt δ) ⁻¹' Ici (r/2)
  have hEvent : MeasurableSet E := (show Measurable
    (fun x : Euc d => x (Fin.castLE hd 0)/sqrt δ) from by fun_prop) measurableSet_Ici
  obtain ⟨hp,hq⟩ := W.event_target (E := Ici (r/2)) measurableSet_Ici
  obtain ⟨hN,hU,hGap⟩ := compact_actual_event_separation hβ0 hβ1 hh hh1
    ((exp_pos _).le.trans hb) hrR hMass
  let _ := hProb W.P.field
  let _ := hProb W.Q.field
  have hPr := hRisk W.P hP
  have hQr := hRisk W.Q hQ
  have hQ' : squaredHellinger W.Q.target (out W.P.field) ≤ ε^2 := by
    rw [field_hellinger_congr W.Q.target (out W.P.field) (out W.Q.field) (congrArg out W.same)]
    exact hQr
  have hOb := hellinger_common_law_event W.P.target W.Q.target (out W.P.field)
    hEvent hβ0 hh hε.le (by rw [hp]; exact hN) (by rw [hq]; exact hU)
    (by rw [hp,hq]; exact hGap) hPr hQ'
  nlinarith [hBad,hOb,sq_pos_of_pos hε]

/-- December 3 Lemma 5.2, TV: the rare mass can be held fixed and the
logarithm depends on d/δ, not on the requested TV accuracy. -/
theorem intrinsic_tv_necessary_score_accuracy_entire_field {ε : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 512 ≤ k)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/12)
    (out : Field d → Measure (Euc d)) (hProb : ∀ s, IsProbabilityMeasure (out s))
    (hRisk : ∀ I : Input d k δ esc, I ∈ intrinsicBothScoresClass d k δ esc 19 →
      @totalVariationDistance (Euc d) _ I.target (out I.field) inferInstance (hProb I.field) ≤ ε) :
    esc^2 < (1152/exp (-64))*ε^2/min k (log (exp 1*d/δ)) := by
  by_contra! hEsc
  let β := exp (-(64:ℝ))
  let r := 4*sqrt (log (1/β))
  let R := min (exp (k/4)) (sqrt (d/(δ*β)))
  let b := β/log (R/r)
  let h := 12*ε/β
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hβmin : exp (-k/8) ≤ β := exp_le_exp.mpr (by linarith)
  have hβmax : β ≤ exp (-64) := le_rfl
  obtain ⟨hβ0,hβ1,hh,hh1,hBad,hb,hLoss⟩ := compact_tv_loss_calibrated hdR hδ hδ1 hk hε hε0
  obtain ⟨_,hrR,_,_,_,hMass,_,_,_⟩ :=
    compact_parameters_calibrated hdR hδ hδ1 hβ0 hβmin hβmax
  let W := compact_manuscript_input_pair hd hδ hδ1 hk hβ0 hβmin hβmax hh hh1
    (hLoss.trans hEsc)
  obtain ⟨hP,hQ⟩ := W.intrinsic_both hδ
  let E := (fun x : Euc d => x (Fin.castLE hd 0)/sqrt δ) ⁻¹' Ici (r/2)
  have hEvent : MeasurableSet E := (show Measurable
    (fun x : Euc d => x (Fin.castLE hd 0)/sqrt δ) from by fun_prop) measurableSet_Ici
  obtain ⟨hp,hq⟩ := W.event_target (E := Ici (r/2)) measurableSet_Ici
  obtain ⟨_,_,hGap⟩ := compact_actual_event_separation hβ0 hβ1 hh hh1
    ((exp_pos _).le.trans hb) hrR hMass
  let _ := hProb W.P.field
  let _ := hProb W.Q.field
  have hPr := hRisk W.P hP
  have hQr := hRisk W.Q hQ
  have hQ' : totalVariationDistance W.Q.target (out W.P.field) ≤ ε := by
    rw [field_tv_congr W.Q.target (out W.P.field) (out W.Q.field) (congrArg out W.same)]
    exact hQr
  have hOb := tv_common_law_event W.P.target W.Q.target (out W.P.field)
    hEvent (h := h) (β := β) (by rw [hp,hq]; exact hGap) hPr hQ'
  linarith


end
end DiffusionLower.Revision20261203
