import DiffusionLower.Revision20261203.PreprocessingLabeledSourceScores
import DiffusionLower.Revision20261203.PreprocessingLabeledLowGate
import DiffusionLower.Model.PointMass

/-! Pointwise low-time comparison to the conditional source score of
the actual labeled mechanism. The one incorrect-label term pays only
its physical support radius, not the number of bits or codewords. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

def actualLabeledDenseField (books : I → Dense.Revised.Book m M)
    (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ) : Field (r+m) :=
  fun t y =>
    let q := physicalBlockSplit r m y
    let a := actualLabeledDenseApprox books c T β K E ψ ζ t q.1 q.2
    physical_score_join a.1 a.2

theorem physical_score_join_sub (a a' : Euc r) (b b' : Euc m) :
    physical_score_join a b-physical_score_join a' b'=
      physical_score_join (a-a') (b-b') := by
  unfold physical_score_join
  rw [← map_sub]
  rfl

theorem center_error_to_actual_label_score (c : I → Euc r) (z : Euc r) (j : I)
    {t R : ℝ} (ht : 0<t) (hR : 0≤R) (hC : ∀ i, ‖c i-c j‖≤R) :
    ‖denseLabelReferenceScore c t z-exactScore (Measure.dirac (c j)) t z‖ ≤
      (R/t)*(1-denseLabelWeight c t z j) := by
  have hE := congrFun (exactScore_dirac ht (c j)) z
  rw [hE,denseLabelReferenceScore]
  let a := ∑ i, denseLabelWeight c t z i • c i
  change ‖t⁻¹ • (a-z)-t⁻¹ • (c j-z)‖≤_
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht)]
  calc
    _ ≤ t⁻¹ * (R*(1-denseLabelWeight c t z j)) :=
      mul_le_mul_of_nonneg_left (dense_conditional_center_label_error c z j t R hR hC) (inv_nonneg.2 ht.le)
    _ = _ := by ring

omit [Nonempty I] in
theorem actual_labeled_payload_difference_bound (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) (T : ℝ)
    {β : ℝ} (hb : 0≤β) (hb' : β≤1/2) (K E : ℝ) (ψ ζ : ℝ → ℝ)
    (hψ0 : ∀ w≤1/2, ψ w=0) (hψ : ∀ w, ψ w ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : 0<t) (hζ : ζ t∈Icc (0:ℝ) 1)
    (z : Euc r) (x : Euc m) (j : I) :
    ‖(actualLabeledDenseApprox books c T β K E ψ ζ t z x).2 -
        exactScore (Dense.Revised.prior (books j) β) t x‖≤2*Real.sqrt m/t := by
  let μ := Dense.Revised.prior (books j) β
  let _ := Dense.Revised.isProbabilityMeasure_prior hm hM (books j) hb (by linarith)
  have hSupp : ∀ᵐ y ∂μ, ‖y‖≤Real.sqrt m := Dense.Revised.ae_norm_prior_le (books j) β
  have hM' : MemLp id 2 μ := MemLp.of_bound (by fun_prop) _ hSupp
  have hTrue : ‖exactScore μ t x+t⁻¹ • x‖≤Real.sqrt m/t := by
    rw [Dense.PhysicalChannel.exactScore_eq μ hM' ht,← smul_add,sub_add_cancel,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 ht),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (Dense.PhysicalChannel.norm_posteriorMean_le μ t x hSupp) (inv_nonneg.2 ht.le)
  let A := (actualLabeledDenseApprox books c T β K E ψ ζ t z x).2
  let B := exactScore μ t x
  let s := t⁻¹ • x
  change ‖A-B‖≤_
  rw [← add_sub_add_right_eq_sub A B s]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ Real.sqrt m/t+Real.sqrt m/t :=
      add_le_add (actualLabeledDenseApprox_global_payload_radius hm hM books c T hb hb' K E ψ ζ
        hψ0 hψ ht hζ z x) hTrue
    _ = _ := by ring

theorem actual_labeled_low_pointwise_source_loss (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) (T : ℝ)
    {β : ℝ} (hb : 0≤β) (hb' : β≤1/2) (K E : ℝ) (ψ ζ : ℝ → ℝ)
    (hψ0 : ∀ w≤1/2, ψ w=0) (hψ1 : ∀ w≥3/4, ψ w=1)
    (hψ : ∀ w, ψ w ∈ Icc (0:ℝ) 1) {t R : ℝ} (ht : 0<t) (hζ : ζ t=1)
    (hR : 0≤R) (y : Euc (r+m)) (j : I) (hC : ∀ i, ‖c i-c j‖≤R) :
    let z := (physicalBlockSplit r m y).1
    let x := (physicalBlockSplit r m y).2
    ‖actualLabeledDenseField books c T β K E ψ ζ t y-
      physical_score_join (exactScore (Measure.dirac (c j)) t z)
        (exactScore (Dense.Revised.prior (books j) β) t x)‖^2 ≤
        ((R/t)*(1-denseLabelWeight c t z j))^2+
        ‖Dense.Revised.oracle (books j) β K E t x-
          exactScore (Dense.Revised.prior (books j) β) t x‖^2+
        (if 3/4≤denseLabelWeight c T z j then 0 else (2*Real.sqrt m/t)^2) := by
  dsimp only
  let z := (physicalBlockSplit r m y).1
  let x := (physicalBlockSplit r m y).2
  let S := exactScore (Dense.Revised.prior (books j) β) t x
  let A := actualLabeledDenseApprox books c T β K E ψ ζ t z x
  let p := exactScore (Measure.dirac (c j)) t z
  have hζI : ζ t∈Icc (0:ℝ) 1 := by rw [hζ]; exact ⟨by norm_num,le_rfl⟩
  have hOne : denseLabelWeight c t z j≤1 := by
    rw [← sum_denseLabelWeight c t z]
    exact Finset.single_le_sum (fun i _ => denseLabelWeight_nonneg c t z i) (Finset.mem_univ _)
  have hS := center_error_to_actual_label_score c z j ht hR hC
  have hS' : ‖A.1-p‖^2 ≤ ((R/t)*(1-denseLabelWeight c t z j))^2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg hR ht.le) (sub_nonneg.2 hOne))).2 hS
  change ‖physical_score_join A.1 A.2-physical_score_join p S‖^2≤_
  rw [physical_score_join_sub,physical_score_join_norm_sq]
  by_cases H : 3/4≤denseLabelWeight c T z j
  · have hG := actualLabeledDenseApprox_good_gate books c T β K E ψ ζ hψ0 hψ1 t z x j hζ H
    change A.2=Dense.Revised.oracle (books j) β K E t x at hG
    rw [hG,ite_eq_left H,add_zero]
    exact add_le_add hS' le_rfl
  · have hBad := actual_labeled_payload_difference_bound hm hM books c T hb hb' K E ψ ζ
      hψ0 hψ ht hζI z x j
    have hBad' : ‖A.2-S‖^2≤(2*Real.sqrt m/t)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hBad
    rw [ite_eq_right H]
    linarith only [hS',hBad',sq_nonneg ‖Dense.Revised.oracle (books j) β K E t x-S‖]

end
end DiffusionLower.Revision20261203
