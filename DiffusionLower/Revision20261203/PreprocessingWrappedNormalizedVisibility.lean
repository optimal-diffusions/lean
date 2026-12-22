import DiffusionLower.Revision20261203.PreprocessingWrappedVisibility

/-! The true normalized positive-time wrapped density ratio, with its
spatial derivative computed through the actual empirical first moment.
These are branchwise implications on the retained normalizer event. -/

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m n : ℕ}

theorem weightedAverage_wrappedNorm_le {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (U : Fin n → Fin m → ℝ) :
    ‖weightedAverage (wrappedWordReal ell s p) (wrappedUnitGradient ell s p) n U‖ ≤
      likelihoodAverage (wrappedWordReal ell s p) n U := by
  unfold weightedAverage likelihoodAverage
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg n))
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_of_nonneg (wrappedWordReal_pos hL hs p _).le]
  exact mul_le_of_le_one_right (wrappedWordReal_pos hL hs p _).le
    (wrappedUnitGradient_norm_le hL hs p (U i))


theorem weighted_average_wrapped_scale {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (U : Fin n → Fin m → ℝ) :
    (1+wrappedLogGradientUpper m ell s) •
      weightedAverage (wrappedWordReal ell s p) (wrappedUnitGradient ell s p) n U =
      weightedAverage (wrappedWordReal ell s p) (wrappedLogGradient ell s p) n U := by
  let W := wrappedWordReal ell s p
  let G := wrappedLogGradient ell s p
  let C := 1+wrappedLogGradientUpper m ell s
  have hC : 0 < C := by unfold C; linarith [wrappedLogGradientUpper_nonneg (m:=m) hL hs]
  unfold weightedAverage wrappedUnitGradient
  change C • ((n:ℝ)⁻¹ • ∑ i, W (U i) • (C⁻¹ • G (U i))) = _
  rw [smul_comm C ((n:ℝ)⁻¹)]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change C • (W (U i) • (C⁻¹ • G (U i))) = _
  calc
    _ = W (U i) • (C • (C⁻¹ • G (U i))) := smul_comm C (W (U i)) _
    _ = _ := by
      have he : C • (C⁻¹ • G (U i)) = G (U i) := by
        rw [smul_smul,mul_inv_cancel₀ hC.ne',one_smul]
      rw [he]

theorem empirical_wrapped_hasFDerivAt_weightedAverage {ell : ℝ} (hL : 0 < ell)
    {s : ℝ≥0} (hs : 0 < s) (hn : 0 < n) (U : Fin n → Fin m → ℝ) (p : Euc m) :
    HasFDerivAt (empiricalWrappedReal (wrappedPhaseCloud U) ell (s:ℝ))
      ((1+wrappedLogGradientUpper m ell s) • (toDual ℝ (Euc m))
        (weightedAverage (wrappedWordReal ell s p) (wrappedUnitGradient ell s p) n U)) p := by
  let W := wrappedWordReal ell s p
  let G := wrappedLogGradient ell s p
  let C := 1+wrappedLogGradientUpper m ell s
  have hC : 0 < C := by unfold C; linarith [wrappedLogGradientUpper_nonneg (m:=m) hL hs]
  have hF (q : Euc m) : empiricalWrappedReal (wrappedPhaseCloud U) ell (s:ℝ) q =
      (n:ℝ)⁻¹*∑ i, wrappedWordReal ell s q (U i) := empirical_wrapped_average_real hL hs hn q
  have hfs := (HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => wrappedWord_hasFDerivAt hL hs p (U i))).const_mul ((n:ℝ)⁻¹)
  have hWeighted := weighted_average_wrapped_scale hL hs p U
  have hAll := congrArg (toDual ℝ (Euc m)) hWeighted
  rw [map_smul] at hAll
  change HasFDerivAt _ (C • (toDual ℝ (Euc m))
    (weightedAverage W (wrappedUnitGradient ell s p) n U)) p
  rw [hAll]
  rw [show empiricalWrappedReal (wrappedPhaseCloud U) ell (s:ℝ) =
      (fun q => (n:ℝ)⁻¹*∑ i, wrappedWordReal ell s q (U i)) from funext hF]
  convert hfs using 1
  unfold weightedAverage
  rw [map_smul,map_sum]
  simp only [map_smul]

theorem wrapped_ratio_phaseDerivative_norm_exact {ell v t : ℝ} (hL : 0 < ell) (hv : 0 < v)
    (ht : 0 < t) (hn : 0 < n) (U : Fin n → Fin m → ℝ) (x : Euc m)
    (hZ : 0 < empiricalWrappedReal (wrappedPhaseCloud U) ell v 0) :
    let s := Real.toNNReal (wrappedBridgeVariance v t)
    let p := wrappedBridgeCenter v t x
    let W := wrappedWordReal ell s p
    ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖ =
      (v/(v+t))/empiricalWrappedReal (wrappedPhaseCloud U) ell v 0 *
        ‖weightedAverage W (wrappedLogGradient ell s p) n U‖ := by
  intro s p W
  let V := wrappedUnitGradient ell s p
  let Z := empiricalWrappedReal (wrappedPhaseCloud U) ell v 0
  let c := v/(v+t)
  let C := 1+wrappedLogGradientUpper m ell s
  have hs0 := wrappedBridgeVariance_pos hv ht
  have hE : (s:ℝ)=wrappedBridgeVariance v t := Real.coe_toNNReal _ hs0.le
  have hs : 0 < s := by exact_mod_cast hE ▸ hs0
  have hC : 0 < C := by unfold C; linarith [wrappedLogGradientUpper_nonneg (m:=m) hL hs]
  have hc0 : 0 < c := div_pos hv (add_pos hv ht)
  let L := (toDual ℝ (Euc m)) (weightedAverage W V n U)
  have hd := empirical_wrapped_hasFDerivAt_weightedAverage hL hs hn U p
  rw [hE] at hd
  have hcomp := hd.comp x (c • ContinuousLinearMap.id ℝ (Euc m)).hasFDerivAt
  have hscaled := hcomp.const_smul Z⁻¹
  have hFinal : HasFDerivAt (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t)
      ((Z⁻¹*c*C) • L) x := by
    have heq : wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t =
        (fun y => Z⁻¹ * empiricalWrappedReal (wrappedPhaseCloud U) ell
          (wrappedBridgeVariance v t) (c • y)) := by
      funext y
      unfold wrappedPayloadRatioReal wrappedBridgeCenter
      change empiricalWrappedReal (wrappedPhaseCloud U) ell (wrappedBridgeVariance v t) (c • y)/Z = _
      ring
    rw [heq]
    have hcompEq : Z⁻¹ • (((C • L).comp (c • ContinuousLinearMap.id ℝ (Euc m)))) =
        (Z⁻¹*c*C) • L := by
      ext y
      change Z⁻¹*(C*L (c • y)) = (Z⁻¹*c*C)*L y
      rw [L.map_smul]
      simp only [smul_eq_mul]
      ring
    rw [← hcompEq]
    exact hscaled
  rw [hFinal.fderiv,norm_smul,Real.norm_of_nonneg (by positivity),(toDual ℝ (Euc m)).norm_map]
  change (Z⁻¹*c*C)*‖weightedAverage W V n U‖ =
    c/Z*‖weightedAverage W (wrappedLogGradient ell s p) n U‖
  rw [← weighted_average_wrapped_scale hL hs p U,norm_smul,Real.norm_of_nonneg hC.le]
  ring


theorem wrapped_ratio_phaseDerivative_norm {ell v t : ℝ} (hL : 0 < ell) (hv : 0 < v)
    (ht : 0 < t) (hn : 0 < n) (U : Fin n → Fin m → ℝ) (x : Euc m)
    (hZ : 0 < empiricalWrappedReal (wrappedPhaseCloud U) ell v 0) :
    let s := Real.toNNReal (wrappedBridgeVariance v t)
    let p := wrappedBridgeCenter v t x
    let W := wrappedWordReal ell s p
    let V := wrappedUnitGradient ell s p
    ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖
      ≤ (1+wrappedLogGradientUpper m ell s) * ‖weightedAverage W V n U‖ /
        empiricalWrappedReal (wrappedPhaseCloud U) ell v 0 := by
  intro s p W V
  have hS := wrappedBridgeVariance_pos hv ht
  have hs : 0 < s := by exact_mod_cast (Real.coe_toNNReal _ hS.le) ▸ hS
  have hC : 0 ≤ 1+wrappedLogGradientUpper m ell s := by
    linarith [wrappedLogGradientUpper_nonneg (m:=m) hL hs]
  have hc1 : v/(v+t) ≤ 1 := (div_le_one (add_pos hv ht)).2 (by linarith)
  rw [wrapped_ratio_phaseDerivative_norm_exact hL hv ht hn U x hZ]
  change (v/(v+t))/empiricalWrappedReal (wrappedPhaseCloud U) ell v 0 *
      ‖weightedAverage W (wrappedLogGradient ell s p) n U‖ ≤ _
  rw [← weighted_average_wrapped_scale hL hs p U, norm_smul,Real.norm_of_nonneg hC]
  have H := div_le_div_of_nonneg_right hc1 hZ.le
  exact (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by ring)

theorem actual_wrapped_A20_normalized_good {ell v t rho : ℝ} (hL : 0 < ell) (hv : 0 < v)
    (ht : 0 < t) (hR0 : 0 < rho) (hR1 : rho ≤ 1) (hn : 0 < n) (U : Fin n → Fin m → ℝ) (x : Euc m)
    (hRet : |empiricalWrappedReal (wrappedPhaseCloud U) ell v 0-1| ≤ rho/4) :
    let s := Real.toNNReal (wrappedBridgeVariance v t)
    let p := wrappedBridgeCenter v t x
    let H := likelihoodAverage (wrappedWordReal ell s p) n U
    let G := weightedAverage (wrappedWordReal ell s p) (wrappedUnitGradient ell s p) n U
    let eta := rho/(4*(1+wrappedLogGradientUpper m ell s))
    (H ≤ eta ∨ (|H-1| ≤ eta ∧ ‖G‖ ≤ eta)) →
    (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x ≤ rho ∨
      |wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x-1| ≤ rho) ∧
    ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖ ≤ rho := by
  intro s p H G eta hGood
  let Z := empiricalWrappedReal (wrappedPhaseCloud U) ell v 0
  let C := 1+wrappedLogGradientUpper m ell s
  have hS := wrappedBridgeVariance_pos hv ht
  have hE : (s:ℝ)=wrappedBridgeVariance v t := Real.coe_toNNReal _ hS.le
  have hs : 0 < s := by exact_mod_cast hE ▸ hS
  have hC : 1 ≤ C := by unfold C; linarith [wrappedLogGradientUpper_nonneg (m:=m) hL hs]
  have hCP : 0 < C := by linarith
  have hZL : (1/2:ℝ) ≤ Z := by
    have H0 := (abs_le.1 hRet).1
    change -(rho/4) ≤ Z-1 at H0
    linarith
  have hZP : 0 < Z := by linarith
  have hRat : wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x=H/Z := by
    change empiricalWrappedReal (wrappedPhaseCloud U) ell (wrappedBridgeVariance v t) p/Z=H/Z
    rw [← hE,empirical_wrapped_average_real hL hs hn]
    rfl
  have hEta : 0 ≤ eta := div_nonneg hR0.le (by positivity)
  have hEtale : eta ≤ rho/4 := by
    change rho/(4*C) ≤ rho/4
    exact div_le_div_of_nonneg_left hR0.le (by norm_num) (by linarith)
  have hG : ‖G‖ ≤ eta := by
    rcases hGood with hl | hh
    · exact (weightedAverage_wrappedNorm_le hL hs p U).trans hl
    · exact hh.2
  have hProd : 2*C*eta = rho/2 := by
    change 2*C*(rho/(4*C))=rho/2
    field_simp
    ring
  refine ⟨?_,?_⟩
  · rw [hRat]
    rcases hGood with hl | hh
    · left
      calc
        _ ≤ eta/Z := div_le_div_of_nonneg_right hl hZP.le
        _ ≤ eta/(1/2) := div_le_div_of_nonneg_left hEta (by norm_num) hZL
        _ ≤ rho := by linarith
    · right
      have heq : H/Z-1=(H-Z)/Z := by field_simp
      rw [heq,abs_div,abs_of_pos hZP]
      have hd : |H-Z| ≤ rho/2 := by
        rw [show H-Z=(H-1)+(1-Z) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_sub_comm 1 Z]
        change |H-1|+|Z-1| ≤ rho/2
        have hR : |Z-1| ≤ rho/4 := hRet
        linarith [hh.1]
      exact (div_le_div_of_nonneg_right hd hZP.le).trans
        ((div_le_div_of_nonneg_left (by positivity : 0≤rho/2) (by norm_num) hZL).trans_eq (by ring))
  · have H0 := wrapped_ratio_phaseDerivative_norm hL hv ht hn U x hZP
    change ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖ ≤ C*‖G‖/Z at H0
    refine H0.trans ?_
    calc
      _ ≤ C*eta/Z := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG hCP.le) hZP.le
      _ ≤ C*eta/(1/2) := div_le_div_of_nonneg_left (mul_nonneg hCP.le hEta) (by norm_num) hZL
      _ = rho/2 := by rw [show C*eta/(1/2)=2*C*eta by ring,hProd]
      _ ≤ rho := by linarith

end
end DiffusionLower.Revision20261203
