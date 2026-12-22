import DiffusionLower.Revision20261203.PreprocessingLabeledActualScore
import DiffusionLower.Revision20261203.PreprocessingSinePosteriorProduct

/-! The true score of the ambient labeled mixture is the conditional
mean of the original source scores. This is the actual finite mixture,
with exact density responsibilities under the private payloads. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal BigOperators RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2400000

variable {r m : ℕ}

def physical_score_join (a : Euc r) (b : Euc m) : Euc (r+m) :=
  (physicalBlockSplitIsometry r m).symm (WithLp.toLp 2 (a,b))

theorem physical_score_join_norm_sq (a : Euc r) (b : Euc m) :
    ‖physical_score_join a b‖^2=‖a‖^2+‖b‖^2 := by
  unfold physical_score_join
  rw [(physicalBlockSplitIsometry r m).symm.norm_map,WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem physical_split_score_join (a : Euc r) (b : Euc m) :
    physicalBlockSplit r m (physical_score_join a b)=(a,b) :=
  congrArg (@WithLp.ofLp 2 (Euc r × Euc m))
    ((physicalBlockSplitIsometry r m).apply_symm_apply (WithLp.toLp 2 (a,b)))

theorem physical_refProd_density_derivative (A : Measure (Euc r)) (B : Measure (Euc m))
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hA : MemLp id 2 A) (hB : MemLp id 2 B)
    {t : ℝ} (ht : 0<t) (y : Euc (r+m)) :
    HasFDerivAt
      (fun z => smoothedDensity A t (physicalBlockSplit r m z).1 *
        smoothedDensity B t (physicalBlockSplit r m z).2)
      (innerSL ℝ
        ((smoothedDensity A t (physicalBlockSplit r m y).1*smoothedDensity B t (physicalBlockSplit r m y).2) •
          physical_score_join (exactScore A t (physicalBlockSplit r m y).1)
            (exactScore B t (physicalBlockSplit r m y).2))) y := by
  let e := physicalBlockSplit r m
  let p := e y
  let U := ContinuousLinearMap.fst ℝ (Euc r) (Euc m) ∘L e.toContinuousLinearMap
  let V := ContinuousLinearMap.snd ℝ (Euc r) (Euc m) ∘L e.toContinuousLinearMap
  let a := smoothedDensity A t p.1
  let b := smoothedDensity B t p.2
  let s := exactScore A t p.1
  let v := exactScore B t p.2
  have hA' : HasFDerivAt (smoothedDensity A t) (innerSL ℝ (a • s)) (U y) := by
    unfold s
    rw [Dense.PhysicalChannel.exactScore_eq A hA ht,smul_smul,← div_eq_mul_inv]
    exact Dense.PhysicalChannel.hasFDerivAt_smoothedDensity A hA ht (U y)
  have hB' : HasFDerivAt (smoothedDensity B t) (innerSL ℝ (b • v)) (V y) := by
    unfold v
    rw [Dense.PhysicalChannel.exactScore_eq B hB ht,smul_smul,← div_eq_mul_inv]
    exact Dense.PhysicalChannel.hasFDerivAt_smoothedDensity B hB ht (V y)
  have h := (hA'.comp y U.hasFDerivAt).mul (hB'.comp y V.hasFDerivAt)
  convert h using 1
  · funext y'
    rfl
  · apply ContinuousLinearMap.ext
    intro w
    let E := physicalBlockSplitIsometry r m
    change ⟪(a*b) • E.symm (WithLp.toLp 2 (s,v)),w⟫ =
      a*⟪b • v,(e w).2⟫+b*⟪a • s,(e w).1⟫
    rw [real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
    rw [← E.inner_map_map,E.apply_symm_apply,WithLp.prod_inner_apply]
    change (a*b)*(⟪s,(e w).1⟫+⟪v,(e w).2⟫)=_
    ring

theorem actual_reference_joined_score (A : Measure (Euc r)) (B : Measure (Euc m))
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hA : MemLp id 2 A) (hB : MemLp id 2 B)
    {t : ℝ} (ht : 0<t) (y : Euc (r+m)) :
    exactScore ((A.prod B).map (physicalBlockSplit r m).symm) t y =
      physical_score_join (exactScore A t (physicalBlockSplit r m y).1)
        (exactScore B t (physicalBlockSplit r m y).2) := by
  let a := smoothedDensity A t (physicalBlockSplit r m y).1
  let b := smoothedDensity B t (physicalBlockSplit r m y).2
  let V := physical_score_join (exactScore A t (physicalBlockSplit r m y).1)
        (exactScore B t (physicalBlockSplit r m y).2)
  have H : smoothedDensity ((A.prod B).map (physicalBlockSplit r m).symm) t =
       fun z => smoothedDensity A t (physicalBlockSplit r m z).1 *
        smoothedDensity B t (physicalBlockSplit r m z).2 :=
    funext (physical_split_smoothed_refProd_density A B ht)
  have ha : 0<a := Dense.PhysicalChannel.smoothedDensity_pos A ht _
  have hb : 0<b := Dense.PhysicalChannel.smoothedDensity_pos B ht _
  have hd : HasGradientAt (smoothedDensity ((A.prod B).map (physicalBlockSplit r m).symm) t)
      ((a*b) • V) y := by
    rw [H]
    exact physical_refProd_density_derivative A B hA hB ht y
  rw [exactScore,hd.gradient,H]
  change (a*b)⁻¹ • ((a*b) • V)=V
  rw [smul_smul,inv_mul_cancel₀ (mul_pos ha hb).ne',one_smul]

variable {I : Type*} [Fintype I] [Nonempty I]

def nativePrivateLabelWeight (c : I → Euc r) (ν : I → Measure (Euc m))
    (t : ℝ) (y : Euc (r+m)) (i : I) : ℝ :=
  (Fintype.card I:ℝ)⁻¹ *
    (gaussianKernel r t ((physicalBlockSplit r m y).1-c i) *
      smoothedDensity (ν i) t (physicalBlockSplit r m y).2) /
        smoothedDensity (ambientLabeledPrior c ν) t y

theorem positive_nativePrivateLabelWeight (c : I → Euc r) (ν : I → Measure (Euc m))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) {t : ℝ} (ht : 0<t)
    (y : Euc (r+m)) (i : I) : 0<nativePrivateLabelWeight c ν t y i := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  let _ := ambientLabeledPrior_probability c ν hν
  unfold nativePrivateLabelWeight
  exact div_pos (mul_pos (inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos_iff.mpr ‹Nonempty I›)))
    (mul_pos (gaussianKernel_pos ht _) (Dense.PhysicalChannel.smoothedDensity_pos (ν i) ht _)))
    (Dense.PhysicalChannel.smoothedDensity_pos _ ht _)

theorem sum_nativePrivateLabelWeight (c : I → Euc r) (ν : I → Measure (Euc m))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) {t : ℝ} (ht : 0<t)
    (y : Euc (r+m)) : (∑ i, nativePrivateLabelWeight c ν t y i)=1 := by
  let _ := ambientLabeledPrior_probability c ν hν
  unfold nativePrivateLabelWeight
  rw [← Finset.sum_div,← Finset.mul_sum,← ambientLabeledPrior_density c ν hν ht,
    div_self (Dense.PhysicalChannel.smoothedDensity_pos _ ht _).ne']

theorem actual_labeled_true_score_conditional_mean (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (hN : ∀ i, MemLp id 2 (ν i)) {t : ℝ} (ht : 0<t) (y : Euc (r+m)) :
    exactScore (ambientLabeledPrior c ν) t y =
      ∑ i, nativePrivateLabelWeight c ν t y i •
        physical_score_join (exactScore (Measure.dirac (c i)) t (physicalBlockSplit r m y).1)
          (exactScore (ν i) t (physicalBlockSplit r m y).2) := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  let _ := ambientLabeledPrior_probability c ν hν
  let e := physicalBlockSplit r m
  let W := (Fintype.card I:ℝ)⁻¹
  let F := fun (i : I) (z : Euc (r+m)) =>
    smoothedDensity (Measure.dirac (c i)) t (e z).1*smoothedDensity (ν i) t (e z).2
  let V := fun (i : I) =>
    physical_score_join (exactScore (Measure.dirac (c i)) t (e y).1) (exactScore (ν i) t (e y).2)
  have hDirac (i : I) : MemLp id 2 (Measure.dirac (c i)) := by
    apply MemLp.of_bound (p:=2) measurable_id.aestronglyMeasurable ‖c i‖
    simp
  have hF (i : I) : HasFDerivAt (F i) (innerSL ℝ (F i y • V i)) y :=
    physical_refProd_density_derivative _ _ (hDirac i) (hN i) ht y
  have hSum : smoothedDensity (ambientLabeledPrior c ν) t = fun z => W*∑ i, F i z := by
    funext z
    rw [ambientLabeledPrior_density c ν hν ht]
    simp only [F,smoothedDensity_dirac,W,e]
  have hD₀ := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hF i)).const_mul W
  have hd : HasGradientAt (smoothedDensity (ambientLabeledPrior c ν) t)
      (W • ∑ i, F i y • V i) y := by
    rw [hSum]
    change HasFDerivAt (fun z => W*∑ i, F i z) (innerSL ℝ (W • ∑ i, F i y • V i)) y
    have hEq : innerSL ℝ (W • ∑ i, F i y • V i)=W • ∑ i, innerSL ℝ (F i y • V i) := by
      apply ContinuousLinearMap.ext
      intro w
      simp only [innerSL_apply_apply,smul_apply,sum_apply,
        smul_eq_mul,real_inner_smul_left,sum_inner]
    rw [hEq]
    exact hD₀
  rw [exactScore,hd.gradient,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  unfold nativePrivateLabelWeight F W
  rw [smoothedDensity_dirac]
  ring

theorem actual_labeled_pointwise_conditional_error_bound (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (hN : ∀ i, MemLp id 2 (ν i)) {t : ℝ} (ht : 0<t) (y : Euc (r+m))
    (s : Euc (r+m)) :
    ‖s-exactScore (ambientLabeledPrior c ν) t y‖^2 ≤
      ∑ i, nativePrivateLabelWeight c ν t y i *
        ‖s-physical_score_join (exactScore (Measure.dirac (c i)) t (physicalBlockSplit r m y).1)
          (exactScore (ν i) t (physicalBlockSplit r m y).2)‖^2 := by
  let p := physicalBlockSplit r m y
  let w := nativePrivateLabelWeight c ν t y
  let v := fun i => physical_score_join (exactScore (Measure.dirac (c i)) t p.1) (exactScore (ν i) t p.2)
  have h1 : (∑ i, w i)=1 := sum_nativePrivateLabelWeight c ν hν ht y
  have hb : s-exactScore (ambientLabeledPrior c ν) t y=∑ i, w i • (s-v i) := by
    rw [actual_labeled_true_score_conditional_mean c ν hν hN ht y]
    change s-(∑ i, w i • v i)=_
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,one_smul]
  rw [hb]
  exact weighted_score_Jensen w (fun i => s-v i) (positive_nativePrivateLabelWeight c ν hν ht y) h1

end
end DiffusionLower.Revision20261203
