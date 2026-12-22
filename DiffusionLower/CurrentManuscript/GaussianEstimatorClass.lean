import DiffusionLower.CurrentManuscript.EstimatorClass
import DiffusionLower.CurrentManuscript.GaussianCommonOutput
import DiffusionLower.CurrentManuscript.CommonFieldRisk

/-! Smooth shift-one witnesses in the literal all-positive estimated-score Lipschitz class. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DiffusionLower.CurrentManuscript
open SqrtDiffusion.CurrentMatching.GaussianShift
open DiffusionLower.Revision20261203 SqrtDiffusion.CurrentMatching.GaussianHeat

theorem gaussian_field_smooth {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0) :
    IsSmoothField d (field hd m v) := by
  have hP (t : ℝ) (ht : 0 < t) (x : ℝ) :
      0 < compactHeatDensity (gaussianReal m v) 1 t x := by
    rw [← density_eq_compact,density_gaussianReal m v ht]
    apply gaussianPDFReal_pos
    have : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    positivity
  exact RevisedPadding.isSmoothField_embeddedField hd zero_lt_one (actual_model_field_smooth _ 1 hP)

theorem sharpGaussianInput_estimator {d : ℕ} (hd : 1 ≤ d) {δ m esc C : ℝ} (v : ℝ≥0)
    (hδ : 0 < δ) (he : 0 ≤ esc) (hm : m^2 ≤ 4*esc^2*(v:ℝ))
    (hmom : (v:ℝ)+m^2 ≤ d) (hC : 1 ≤ C) :
    sharpGaussianInput hd v hδ he hm hmom ∈ allTimeEstimatorClass d d δ esc C := by
  refine ⟨allTimePointwise_implies_scoreError _ he (sharpGaussianInput_pointwise hd v hδ he hm hmom),?_,?_⟩
  · rw [sharpGaussianInput_field]
    exact gaussian_field_smooth hd 0 v
  · rw [sharpGaussianInput_field]
    intro t ht x y
    apply (field_lipschitz hd 0 v ht x y).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hdT : t⁻¹ ≤ (d:ℝ)/t := by rw [← one_div]; exact div_le_div_of_nonneg_right hdR ht.le
    have hsum : 0 ≤ (d:ℝ)/t+(d:ℝ)*δ/t^2+1/δ := by positivity
    have hh : (d:ℝ)/t ≤ (d:ℝ)/t+(d:ℝ)*δ/t^2+1/δ := by
      have hp : 0 ≤ (d:ℝ)*δ/t^2+1/δ := by positivity
      linarith
    exact hdT.trans (hh.trans (le_mul_of_one_le_left hsum hC))

theorem exists_current_gaussian_estimator_pair {d : ℕ} (hd : 1 ≤ d) {δ esc C : ℝ}
    (v : ℝ≥0) (hmomentBound : 2*(v:ℝ) ≤ d)
    (hδ : 0 < δ) (hehalf : 1/2 ≤ esc) (hC : 1 ≤ C) :
    ∃ P Q : Input d d δ esc,
      P.field=Q.field ∧ P ∈ allTimeEstimatorClass d d δ esc C ∧
      Q ∈ allTimeEstimatorClass d d δ esc C ∧
      P.target=smoothed (prior hd (Real.sqrt (v:ℝ)) v) δ ∧
      Q.target=smoothed (prior hd (-(Real.sqrt (v:ℝ))) v) δ := by
  let m := Real.sqrt (v:ℝ)
  have he : 0 ≤ esc := by linarith
  have hm : m^2=(v:ℝ) := Real.sq_sqrt v.2
  have he4 : 1 ≤ 4*esc^2 := by nlinarith
  have hbound : m^2 ≤ 4*esc^2*(v:ℝ) := by rw [hm]; exact le_mul_of_one_le_left v.2 he4
  have hneg : (-m)^2 ≤ 4*esc^2*(v:ℝ) := by simpa only [neg_sq] using hbound
  have hmoment : (v:ℝ)+m^2 ≤ d := by rw [hm]; linarith
  have hmomentNeg : (v:ℝ)+(-m)^2 ≤ d := by simpa only [neg_sq] using hmoment
  let P := sharpGaussianInput hd v hδ he hbound hmoment
  let Q := sharpGaussianInput hd v hδ he hneg hmomentNeg
  exact ⟨P,Q,(sharpGaussianInput_field hd v hδ he hbound hmoment).trans
    (sharpGaussianInput_field hd v hδ he hneg hmomentNeg).symm,
    sharpGaussianInput_estimator hd v hδ he hbound hmoment hC,
    sharpGaussianInput_estimator hd v hδ he hneg hmomentNeg hC,
    sharpGaussianInput_target hd v hδ he hbound hmoment,
    sharpGaussianInput_target hd v hδ he hneg hmomentNeg⟩

theorem necessary_accuracy_pair_constant {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hC : 1 ≤ C) (hε : ε ≤ 1/10)
    (S : Set (Input d d δ esc)) (hClass : allTimeEstimatorClass d d δ esc C ⊆ S)
    (hG : PairTVGuarantee S ε) : esc < 1/2 := by
  by_contra hn
  let v : ℝ≥0 := ⟨δ/2,by positivity⟩
  have hv : 0 < v := by change 0 < δ/2; positivity
  have htime : 2*(v:ℝ)=δ := by change 2*(δ/2)=δ; ring
  have hmom : 2*(v:ℝ) ≤ d := by rw [htime]; exact hδ'.trans (by exact_mod_cast hd)
  obtain ⟨P,Q,hsame,hP,hQ,hPt,hQt⟩ := exists_current_gaussian_estimator_pair hd v hmom hδ (le_of_not_gt hn) hC
  obtain ⟨M,hp,hq⟩ := hG P Q (hClass hP) (hClass hQ) hsame
  simp only [hPt] at hp
  simp only [hQt] at hq
  have hh := common_output_linear_bound hd (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) ≤ 1 by rfl)
    v hv (M : Measure (Euc d))
  simp only [one_mul,mul_one,htime] at hh
  exact (not_le_of_gt gaussian_shift_one_common_constant) (hh.trans ((max_le hp hq).trans hε))

end DiffusionLower.CurrentManuscript
