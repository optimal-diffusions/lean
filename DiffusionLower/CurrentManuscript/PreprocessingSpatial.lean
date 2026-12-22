import DiffusionLower.CurrentManuscript.PreprocessingUnitInput
import DiffusionLower.CurrentManuscript.SharpSpatial
import DiffusionLower.Revision20261203.PreprocessingLabeledCalibratedBoth

/-! Both routed true and approximate score fields satisfy the current spatial modulus at all positive variances. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}
set_option maxHeartbeats 1300000

theorem current_labeled_allTime_paired (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) {T β K E : ℝ}
    (hb : 0≤β) (hb' : β≤1/2) (hK : 0<K) (hT : 1≤T)
    (hc : ∀ i, ‖c i‖≤Real.sqrt r/2) (hD : ∀ i j, ‖c i-c j‖≤Real.sqrt r) :
    AllTimePairedLipschitz (r+m) 1 labeledBothScoreC
      (exactScore (ambientLabeledDensePrior c books β)) (fixedGateDenseRawField c books T β K E) := by
  let D : ℝ := (r+m:ℕ)
  have hd : 1≤D := by dsimp [D]; exact_mod_cast (show 1≤r+m by omega)
  have hT0 : 0<T := by linarith
  have hLip := labeledFixedLip_spec.1
  have hX := Dense.Revised.correctionDerivativeConstant_pos
  have hC := labeledBothScoreC_ge
  have hDim : D=(r:ℝ)+m := by dsimp [D]; push_cast; rfl
  let _ : IsProbabilityMeasure (ambientLabeledDensePrior c books β) := ambientLabeledPrior_probability c
    (fun i => Dense.Revised.prior (books i) β)
    (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb (by linarith))
  intro t ht y z
  have hmod0 : 0 ≤ D/t+D/t^2 := by positivity
  have hL : 1 ≤ labeledBothScoreC := by linarith
  constructor
  · have hh := norm_sub_exactPhysicalScore_le_sharp (ambientLabeledDensePrior c books β)
      (Real.sqrt_nonneg D) ht (actual_labeled_dense_full_radius c books hm hM hb (by linarith) hc) y z
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.sq_sqrt (by linarith : 0≤D)]
    have hi : t⁻¹ ≤ D/t := by rw [← one_div]; exact div_le_div_of_nonneg_right hd ht.le
    change _ ≤ labeledBothScoreC*(D/t+D*1/t^2)
    simp only [mul_one] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) hmod0]
  · have heq (y : Euc (r+m)) : fixedGateDenseRawField c books T β K E t y=
        actualLabeledDenseField books c T β K E concreteLabeledSpatialGate (concreteLabeledTimeGate T) t y :=
      actualLabeledDenseBorel_eq_at hm books c T β K E concreteLabeledSpatialGate (concreteLabeledTimeGate T) ht y
    rw [heq y,heq z]
    apply (actual_labeled_raw_spatial_bound hm hM books c hb hb' hK hT0 ht (Real.sqrt_nonneg r)
      (by positivity) (by positivity) hc hD _ _ (fun _ => concreteLabeledSpatialGate_zero)
      concreteLabeledSpatialGate_unit concreteLabeledSpatialGate_abs_lip (concreteLabeledTimeGate_unit T t) y z).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hcenter : 4*(Real.sqrt (r:ℝ)/2)^2=(r:ℝ) := by rw [div_pow,Real.sq_sqrt (by positivity : (0:ℝ)≤r)]; ring
    have hCross : 2*Real.sqrt (r:ℝ)*Real.sqrt (m:ℝ) ≤ D := by
      rw [hDim]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg r),Real.sq_sqrt (Nat.cast_nonneg m),
        sq_nonneg (Real.sqrt (r:ℝ)-Real.sqrt (m:ℝ))]
    have hTinv : Real.sqrt (r:ℝ)/T ≤ Real.sqrt r := div_le_self (Real.sqrt_nonneg _) hT
    have hCross' : 2*((4*labeledFixedLip)*(Real.sqrt r/T))*(2*Real.sqrt m/t) ≤ 8*labeledFixedLip*D/t := by
      have hh := mul_le_mul_of_nonneg_right hTinv (by positivity : 0≤16*labeledFixedLip*Real.sqrt (m:ℝ)/t)
      have hh' := mul_le_mul_of_nonneg_left hCross (by positivity : 0≤8*labeledFixedLip/t)
      ring_nf at hh hh' ⊢
      nlinarith
    rw [hcenter]
    change _ ≤ labeledBothScoreC*(D/t+D*1/t^2)
    have hDimt := div_le_div_of_nonneg_right hd ht.le
    have hr : (r:ℝ) ≤ D := by rw [hDim]; exact le_add_of_nonneg_right (Nat.cast_nonneg m)
    have hmt : (m:ℝ) ≤ D := by rw [hDim]; exact le_add_of_nonneg_left (Nat.cast_nonneg r)
    have hr2 := div_le_div_of_nonneg_right hr (sq_nonneg t)
    have hm2 := div_le_div_of_nonneg_right hmt (sq_nonneg t)
    have hX2 := mul_le_mul_of_nonneg_left hm2 (by linarith : 0≤4+Dense.Revised.correctionDerivativeConstant)
    have hDt : 0≤D/t := by positivity
    have hDt2 : 0≤D/t^2 := by positivity
    unfold labeledBothScoreC
    simp only [mul_one] at *
    rw [← one_div] at *
    ring_nf at hDimt hr2 hX2 hCross' hDt hDt2 ⊢
    nlinarith [mul_nonneg hX.le hDt,mul_nonneg hLip hDt2]

end DiffusionLower.CurrentManuscript
