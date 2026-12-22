import DiffusionLower.Revision20261203.PreprocessingExactRegularity
import DiffusionLower.Revision20261203.PreprocessingExactScoreFloor

/-! Package the physical signed-family witness as a genuine exact-score
input, for any promised nonnegative score budget and both regularity
conditions used in Remark 3.8. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ContDiff
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1200000
variable {M d : ℕ} {B δ esc : ℝ}

def exactFloorOriginalInput (hd : 1≤d) (hM : 0<M) (hB : 0<B) (hδ : 0<δ) (hδ1 : δ≤1)
    (zPlus zMinus : Fin M → Euc d)
    (hNorm : ∀ i : Fin M × Bool, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*d)
    (u : Euc M) (hu : ∀ i, |u i|≤B) : Input d d δ esc := by
  let P := signedPairPrior zPlus zMinus B u.ofLp
  let f := trueSignedScore zPlus zMinus B u
  let _ : IsProbabilityMeasure P := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  refine ⟨P,Field.ofPositive f,⟨inferInstance,?_,SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd δ P.support⟩,?_⟩
  · have hAE : ∀ᵐ x ∂P, ‖x‖^2=δ*d := by
      change ∀ᵐ x ∂signedPairPrior zPlus zMinus B u.ofLp, ‖x‖^2=δ*d
      rw [signedPairPrior,ae_finsetSum_measure_iff]
      intro i hi
      apply ae_add_measure_iff.2
      constructor <;> apply Measure.ae_smul_measure _ _ <;> rw [ae_dirac_eq]
      · exact hNorm (i,true)
      · exact hNorm (i,false)
    rw [show (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂P)=(∫⁻ x : Euc d, ENNReal.ofReal (δ*d) ∂P) by
      apply lintegral_congr_ae
      filter_upwards [hAE] with x hx
      rw [hx],
      lintegral_const,measure_univ,mul_one,← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg d)).trans_eq (one_mul _))
  · have hErr (t : ℝ) (ht : δ≤t) :
        ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal (‖f ⟨(t,x),hδ.trans_le ht⟩-exactScore P t x‖^2) ∂smoothed P t)
          ≤ ENNReal.ofReal (esc^2) := by
      have hE (x : Euc d) : f ⟨(t,x),hδ.trans_le ht⟩=exactScore P t x := rfl
      simp only [hE,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),ENNReal.ofReal_zero,
        lintegral_zero,mul_zero,zero_le]
    exact IsAdmissibleField.ofPositive hδ (trueSignedScore_measurable hM hB zPlus zMinus u hu) hErr

theorem exactFloorOriginalInput_positive_eq (hd : 1≤d) (hM : 0<M) (hB : 0<B)
    (hδ : 0<δ) (hδ1 : δ≤1) (zPlus zMinus : Fin M → Euc d)
    (hNorm : ∀ i : Fin M × Bool, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*d)
    (u : Euc M) (hu : ∀ i, |u i|≤B) :
    (exactFloorOriginalInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu).positiveOracle=
      trueSignedScore zPlus zMinus B u := by
  funext q
  exact Field.ofPositive_apply _ q

theorem exactFloorOriginalInput_regular (hd : 1≤d) (hM : 0<M) (hB : 0<B)
    (hδ : 0<δ) (hδ1 : δ≤1) (zPlus zMinus : Fin M → Euc d)
    (hNorm : ∀ i : Fin M × Bool, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*d)
    (u : Euc M) (hu : ∀ i, |u i|≤B) :
    exactFloorOriginalInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu∈
      revisedBothScoresClass d d δ esc 3072 := by
  let I := exactFloorOriginalInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu
  let P := signedPairPrior zPlus zMinus B u.ofLp
  let f := trueSignedScore zPlus zMinus B u
  have hF (t : ℝ) (ht : 0<t) (x : Euc d) : I.field t x=exactScore P t x :=
    Field.ofPositive_apply f ⟨(t,x),ht⟩
  have hSmooth : IsSmoothField d I.field :=
    (signedPairExact_smooth hM hB zPlus zMinus u hu).congr (fun p hp => hF p.1 hp p.2)
  have hLip := signedPairExact_spatial hM hδ hB zPlus zMinus u hu hNorm
  have hC : ((1+4*(d:ℝ))/δ)≤3072*d/δ := by
    apply div_le_div_of_nonneg_right _ hδ.le
    have hR : (1:ℝ)≤d := by exact_mod_cast hd
    linarith only [hR]
  have H : SpatialLipschitzOn δ (3072*d/δ) (exactScore P) := fun t ht x y =>
    (hLip t ht x y).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have hG : SpatialLipschitzOn δ (3072*d/δ) I.field := by
    intro t ht x y
    rw [hF t (hδ.trans_le ht),hF t (hδ.trans_le ht)]
    exact H t ht x y
  exact ⟨⟨hSmooth,hG⟩,H⟩

end
end DiffusionLower.Revision20261203
