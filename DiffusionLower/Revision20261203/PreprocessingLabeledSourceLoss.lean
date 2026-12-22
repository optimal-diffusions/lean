import DiffusionLower.Revision20261203.PreprocessingLabeledSourceScores

/-! Exact conditional Jensen after integration against the actual
terminal density, not an average over incorrect auxiliary weights. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1900000

variable {I : Type*} [Fintype I] [Nonempty I] {r m : ℕ}

def ambientLabeledSource (c : I → Euc r) (ν : I → Measure (Euc m)) (i : I) :
    Measure (Euc (r+m)) :=
  ((Measure.dirac (c i)).prod (ν i)).map (physicalBlockSplit r m).symm

omit [Fintype I] [Nonempty I] in
theorem ambientLabeledSource_probability (c : I → Euc r) (ν : I → Measure (Euc m)) (i : I)
    (hν : IsProbabilityMeasure (ν i)) : IsProbabilityMeasure (ambientLabeledSource c ν i) := by
  let _ := hν
  exact (Measure.isProbabilityMeasure_map_iff
    (physicalBlockSplit r m).symm.continuous.measurable.aemeasurable).2 inferInstance

omit [Nonempty I] in
theorem nativePrivateLabelWeight_eq_prior_ratio (c : I → Euc r) (ν : I → Measure (Euc m))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) {t : ℝ} (ht : 0<t)
    (i : I) (y : Euc (r+m)) :
    nativePrivateLabelWeight c ν t y i = (Fintype.card I:ℝ)⁻¹ *
      nativeDensityRatio (ambientLabeledPrior c ν) (ambientLabeledSource c ν i) t y := by
  let _ := hν i
  unfold nativePrivateLabelWeight nativeDensityRatio ambientLabeledSource
  rw [physical_split_smoothed_refProd_density _ _ ht,smoothedDensity_dirac]
  ring

theorem actual_labeled_private_weight_integral (c : I → Euc r) (ν : I → Measure (Euc m))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) {t : ℝ} (ht : 0<t)
    (F : I → Euc (r+m) → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ y, ∑ i, ENNReal.ofReal (nativePrivateLabelWeight c ν t y i) * F i y
      ∂smoothed (ambientLabeledPrior c ν) t) =
      (Fintype.card I:ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y, F i y ∂smoothed (ambientLabeledSource c ν i) t := by
  let A := ambientLabeledPrior c ν
  let P := ambientLabeledSource c ν
  let _ := ambientLabeledPrior_probability c ν hν
  let _ : ∀ i, IsProbabilityMeasure (P i) := fun i => ambientLabeledSource_probability c ν i (hν i)
  let W := (Fintype.card I:ℝ≥0∞)⁻¹
  let w := (Fintype.card I:ℝ)⁻¹
  have hN : 0<(Fintype.card I:ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.mpr ‹Nonempty I›)
  have he : ENNReal.ofReal w=W := by
    unfold w W
    rw [ENNReal.ofReal_inv_of_pos hN,ENNReal.ofReal_natCast]
  let R := fun i => nativeDensityRatio A (P i) t
  have hR (i : I) : Measurable (R i) := nativeDensityRatio_measurable A (P i) t
  have h₀ (i : I) (y : Euc (r+m)) : nativePrivateLabelWeight c ν t y i = w*R i y :=
    nativePrivateLabelWeight_eq_prior_ratio c ν hν ht i y
  have hPoint (i : I) (y : Euc (r+m)) : ENNReal.ofReal (nativePrivateLabelWeight c ν t y i)*F i y=
      W*(ENNReal.ofReal (R i y)*F i y) := by
    rw [h₀,ENNReal.ofReal_mul (show 0≤w from inv_nonneg.2 hN.le),he,mul_assoc]
  simp_rw [hPoint]
  have hX (i : I) : Measurable (fun y => ENNReal.ofReal (R i y)*F i y) :=
    ((hR i).ennreal_ofReal).mul (hF i)
  have hWX (i : I) : Measurable (fun y => W*(ENNReal.ofReal (R i y)*F i y)) :=
    measurable_const.mul (hX i)
  change (∫⁻ y, ∑ i, W*(ENNReal.ofReal (R i y)*F i y) ∂smoothed A t)=_
  rw [lintegral_finsetSum _ (fun i _ => hWX i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_const_mul W (hX i)]
  change W*(∫⁻ y, ENNReal.ofReal (R i y)*F i y ∂smoothed A t)=W*(∫⁻ y, F i y ∂smoothed (P i) t)
  congr 1
  rw [← actual_smoothed_change_density A (P i) ht,
    lintegral_withDensity_eq_lintegral_mul _ (hR i).ennreal_ofReal (hF i)]
  rfl

theorem actual_labeled_integrated_conditional_score_loss (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (hN : ∀ i, MemLp id 2 (ν i)) {t : ℝ} (ht : 0<t) (s : Euc (r+m) → Euc (r+m))
    (hs : Measurable s) :
    (∫⁻ y, ENNReal.ofReal (‖s y-exactScore (ambientLabeledPrior c ν) t y‖^2)
      ∂smoothed (ambientLabeledPrior c ν) t) ≤
      (Fintype.card I:ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y, ENNReal.ofReal (‖s y-
        physical_score_join
          (exactScore (Measure.dirac (c i)) t (physicalBlockSplit r m y).1)
          (exactScore (ν i) t (physicalBlockSplit r m y).2)‖^2) ∂smoothed (ambientLabeledSource c ν i) t := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  let e := physicalBlockSplit r m
  let V := fun i y => physical_score_join (exactScore (Measure.dirac (c i)) t (e y).1)
    (exactScore (ν i) t (e y).2)
  let F := fun i y => ENNReal.ofReal (‖s y-V i y‖^2)
  have hm (i : I) : Measurable (F i) := by
    have hd : MemLp id 2 (Measure.dirac (c i)) := by
      apply MemLp.of_bound (p:=2) measurable_id.aestronglyMeasurable ‖c i‖
      simp
    have ha : Measurable (fun y => exactScore (Measure.dirac (c i)) t (e y).1) :=
      (nativeScore_measurable _ hd ht).comp (measurable_fst.comp e.continuous.measurable)
    have hb : Measurable (fun y => exactScore (ν i) t (e y).2) :=
      (nativeScore_measurable _ (hN i) ht).comp (measurable_snd.comp e.continuous.measurable)
    have hJ : Measurable (V i) := by
      unfold V physical_score_join
      exact ((physicalBlockSplitIsometry r m).symm.continuous.measurable.comp
        ((MeasurableEquiv.toLp 2 _).measurable.comp (ha.prodMk hb)))
    exact ((hs.sub hJ).norm.pow_const 2).ennreal_ofReal
  refine (lintegral_mono (fun y => ?_)).trans_eq (actual_labeled_private_weight_integral c ν hν ht F hm)
  refine (ENNReal.ofReal_le_ofReal (actual_labeled_pointwise_conditional_error_bound c ν hν hN ht y (s y))).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (positive_nativePrivateLabelWeight c ν hν ht y i).le (sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_mul (positive_nativePrivateLabelWeight c ν hν ht y i).le]

end
end DiffusionLower.Revision20261203
