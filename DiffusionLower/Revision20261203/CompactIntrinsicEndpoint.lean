import DiffusionLower.Revision20261203.CompactInputPair
import DiffusionLower.Revision20261203.CompactLossCalibration
import DiffusionLower.Revision20261203.CompactGaussianDivergences

/-! The two directions of Lemma 5.2 on the original ambient positivity-
addressed model. The common field is smooth; both scores satisfy 19k/t. -/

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

variable {Ω : Type*} [MeasurableSpace Ω]
  (alg : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
  (ω : Measure Ω) [IsProbabilityMeasure ω]

omit [IsProbabilityMeasure ω] in
private theorem CompactInputPair.same_output {i : Fin d}
    (W : CompactInputPair d k δ esc (4*sqrt (log (1/β))) R b β h i) :
    positiveOutput alg ω W.P = positiveOutput alg ω W.Q := by
  have he : W.P.positiveOracle = W.Q.positiveOracle := by
    simp only [Input.positiveOracle, Input.oracle, W.same]
  rw [positiveOutput, positiveOutput, he]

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

private theorem CompactInputPair.hellinger_obstruction {i : Fin d} {ε : ℝ}
    (W : CompactInputPair d k δ esc (4*sqrt (log (1/β))) R b β h i)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1/4) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hb : 0 ≤ b)
    (hrR : 4*sqrt (log (1/β)) < R) (hMass : b*log (R/(4*sqrt (log (1/β))))=β)
    (hε : 0 ≤ ε)
    (hP : squaredHellinger W.P.target (positiveOutput alg ω W.P) ≤ ε^2)
    (hQ : squaredHellinger W.Q.target (positiveOutput alg ω W.Q) ≤ ε^2) :
    h^2*β ≤ 432*ε^2 := by
  let E := Ici ((4*sqrt (log (1/β)))/2)
  let E' := (fun x : Euc d => x i/sqrt δ) ⁻¹' E
  have hE' : MeasurableSet E' := (show Measurable
    (fun x : Euc d => x i/sqrt δ) from by fun_prop) measurableSet_Ici
  obtain ⟨hN,hU,hGap⟩ := compact_actual_event_separation hβ0 hβ1 hh hh1 hb hrR hMass
  obtain ⟨hp,hq⟩ := W.event_target (E := E) measurableSet_Ici
  have h1 := (DiffusionLower.ConditionalHellinger.event_root_gap_le
    W.P.target (positiveOutput alg ω W.P) (E := E') hE').trans hP
  have h2 := (DiffusionLower.ConditionalHellinger.event_root_gap_le
    W.Q.target (positiveOutput alg ω W.Q) (E := E') hE').trans hQ
  rw [hp, ← sq_abs] at h1
  rw [hq, ← W.same_output alg ω, ← sq_abs] at h2
  exact hellinger_common_output_from_event hβ0 hh hN hU hGap
    ((sq_le_sq₀ (abs_nonneg _) hε).1 h1) ((sq_le_sq₀ (abs_nonneg _) hε).1 h2)

private theorem CompactInputPair.tv_obstruction {i : Fin d} {ε : ℝ}
    (W : CompactInputPair d k δ esc (4*sqrt (log (1/β))) R b β h i)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1/4) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hb : 0 ≤ b)
    (hrR : 4*sqrt (log (1/β)) < R) (hMass : b*log (R/(4*sqrt (log (1/β))))=β)
    (hP : totalVariationDistance W.P.target (positiveOutput alg ω W.P) ≤ ε)
    (hQ : totalVariationDistance W.Q.target (positiveOutput alg ω W.Q) ≤ ε) :
    h*β ≤ 6*ε := by
  let E := Ici ((4*sqrt (log (1/β)))/2)
  let E' := (fun x : Euc d => x i/sqrt δ) ⁻¹' E
  have hE' : MeasurableSet E' := (show Measurable
    (fun x : Euc d => x i/sqrt δ) from by fun_prop) measurableSet_Ici
  obtain ⟨_,_,hGap⟩ := compact_actual_event_separation hβ0 hβ1 hh hh1 hb hrR hMass
  obtain ⟨hp,hq⟩ := W.event_target (E := E) measurableSet_Ici
  have h1 := (abs_measureReal_sub_le_totalVariationDistance W.P.target
    (positiveOutput alg ω W.P) E' hE').trans hP
  have h2 := (abs_measureReal_sub_le_totalVariationDistance W.Q.target
    (positiveOutput alg ω W.Q) E' hE').trans hQ
  rw [hp] at h1
  rw [hq, ← W.same_output alg ω] at h2
  exact tv_common_output_from_event hGap h1 h2

/-- December 3 Lemma 5.2, Hellinger: true arbitrary real-valued accuracy
below the absolute cap, with no e^(-ck) exception. A guarantee over
entire smooth fields also applies to the exact-common-field witness. -/
theorem intrinsic_hellinger_necessary_score_accuracy {ε : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 512 ≤ k)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/32) (hε1 : ε ≤ 1/1024)
    (hRisk : positiveSquaredHellingerOn alg ω
      (intrinsicBothScoresClass d k δ esc 19) ≤ ε^2) :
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
  have hOb := W.hellinger_obstruction alg ω hβ0 hβ1 hh hh1 ((exp_pos _).le.trans hb)
    hrR hMass hε.le
    ((positive_squaredHellinger_le_on alg ω _ ⟨W.P,hP⟩).trans hRisk)
    ((positive_squaredHellinger_le_on alg ω _ ⟨W.Q,hQ⟩).trans hRisk)
  nlinarith [hBad,hOb,sq_pos_of_pos hε]

/-- December 3 Lemma 5.2, TV: the rare mass can be held fixed and the
logarithm depends on d/δ, not on the requested TV accuracy. -/
theorem intrinsic_tv_necessary_score_accuracy {ε : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 512 ≤ k)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/12)
    (hRisk : positiveTVOn alg ω (intrinsicBothScoresClass d k δ esc 19) ≤ ε) :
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
  have hOb := W.tv_obstruction alg ω hβ0 hβ1 hh hh1 ((exp_pos _).le.trans hb) hrR hMass
    ((positive_tv_le_on alg ω _ ⟨W.P,hP⟩).trans hRisk)
    ((positive_tv_le_on alg ω _ ⟨W.Q,hQ⟩).trans hRisk)
  linarith

end
end DiffusionLower.Revision20261203
