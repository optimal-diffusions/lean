import SqrtDiffusion.CurrentMatching.GaussianShiftTargets

/-! Literal Gaussian priors and a common full field for the pointwise remark. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
namespace SqrtDiffusion.CurrentMatching.GaussianShift
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
open DiffusionLower.TwoGaussians

theorem prior_law {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0) :
    prior hd m v = (gaussianReal m v).map
      (fun y => y • EuclideanSpace.single (Fin.castLE hd 0) (1:ℝ)) := by
  rw [prior,compact_model_padding_eq]
  congr 1
  funext y
  simp [compactLineMap]

theorem pointwise_entire_field_obstruction :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 1 ≤ d) (δ esc : ℝ),
      0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
      let v := (δ/2).toNNReal
      let m := esc*sqrt (v:ℝ)
      ∃ P Q : Input d d δ esc,
        P.prior = prior hd m v ∧ Q.prior = prior hd (-m) v ∧
        P.field = field hd 0 v ∧ Q.field = field hd 0 v ∧
        AllTimePointwiseScore P ∧ AllTimePointwiseScore Q ∧
        (∀ t > 0, ∀ x,
          t*‖P.field t x-exactScore P.prior t x‖^2 ≤ esc^2/4 ∧
          t*‖Q.field t x-exactScore Q.prior t x‖^2 ≤ esc^2/4) ∧
        (∀ (ν : Measure (Euc d)) (hν : IsProbabilityMeasure ν), let := hν;
          c*esc ≤ max (SqrtDiffusion.totalVariationDistance P.target ν)
            (SqrtDiffusion.totalVariationDistance Q.target ν)) := by
  refine ⟨centralDensity/sqrt 3,div_pos centralDensity_pos (by positivity),?_⟩
  intro d hd δ esc hδ hδ1 he he1 v m
  have hvR : (v:ℝ) = δ/2 := Real.coe_toNNReal _ (by positivity)
  have hv : 0 < v := by exact_mod_cast (show (0:ℝ) < v by rw [hvR]; positivity)
  have htwo : 2*(v:ℝ) = δ := by rw [hvR]; ring
  have hm : m^2 = esc^2*(v:ℝ) := by
    dsimp [m]
    rw [mul_pow,sq_sqrt (show 0 ≤ (v:ℝ) from v.2)]
  have hneg : (-m)^2 ≤ esc^2*(v:ℝ) := by rw [neg_sq,hm]
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hmom : (v:ℝ)+m^2 ≤ d := by
    rw [hm]
    have he2 : esc^2 ≤ 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right he2 v.2
    nlinarith
  have hnegmom : (v:ℝ)+(-m)^2 ≤ d := by simpa only [neg_sq] using hmom
  let P := input hd v hδ he.le hm.le hmom
  let Q := input hd v hδ he.le hneg hnegmom
  refine ⟨P,Q,rfl,rfl,rfl,rfl,input_allTimePointwise hd v hδ he.le hm.le hmom,
    input_allTimePointwise hd v hδ he.le hneg hnegmom,?_,?_⟩
  · intro t ht x
    exact ⟨normalized_error_bound hd m esc v hm.le ht x,
      normalized_error_bound hd (-m) esc v hneg ht x⟩
  · intro ν hν
    let := hν
    have h := common_output_linear_bound hd he.le he1 v hv ν
    rw [htwo] at h
    exact h

end SqrtDiffusion.CurrentMatching.GaussianShift
