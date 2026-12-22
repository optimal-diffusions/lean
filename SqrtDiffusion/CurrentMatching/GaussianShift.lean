import SqrtDiffusion.CurrentMatching.GaussianHeat
import DiffusionLower.Revision20261203.AmbientTrueRegularity
import DiffusionLower.CurrentManuscript.Classes

/-! Actual Gaussian-shift witnesses for the pointwise-error remark. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
namespace SqrtDiffusion.CurrentMatching.GaussianShift
open DiffusionLower DiffusionLower.Revision20261203
open _root_.DiffusionLower.Dense (embeddedPrior embeddedField padding projection)
open GaussianHeat

theorem gaussian_second_moment (m : ℝ) (v : ℝ≥0) :
    (∫ y, y^2 ∂gaussianReal m v) = (v:ℝ)+m^2 := by
  have h := variance_eq_sub (μ:=gaussianReal m v) (memLp_id_gaussianReal 2)
  change Var[fun y => y; gaussianReal m v] = (∫ y, y^2 ∂gaussianReal m v)-(∫ y, y ∂gaussianReal m v)^2 at h
  rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at h
  linarith

theorem gaussian_square_integrable (m : ℝ) (v : ℝ≥0) :
    Integrable (fun y => y^2) (gaussianReal m v) := by
  simpa only [id_eq,Real.norm_eq_abs,sq_abs] using
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 (memLp_id_gaussianReal (μ:=m) (v:=v) 2)

def prior {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0) : Measure (Euc d) :=
  embeddedPrior hd 1 (compactModelPrior (gaussianReal m v) 1)

instance prior_probability {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (prior hd m v) := by
  let := compactModelPrior_probability (gaussianReal m v) 1
  exact DiffusionLower.Dense.isProbabilityMeasure_embeddedPrior hd 1 _

instance target_probability {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    IsProbabilityMeasure (smoothed (prior hd m v) δ) := isProbabilityMeasure_smoothed _ _

def field {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0) : Field d :=
  embeddedField hd 1 (compactModelField (gaussianReal m v) 1)

theorem scalar_score (m : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 0 < t) (x : Euc 1) :
    compactModelField (gaussianReal m v) 1 t x =
      compactScalarCoord.symm ((m-compactScalarCoord x)/(t+v)) := by
  rw [compactModelField,ite_eq_left ht]
  have he : compactHeatDensity (gaussianReal m v) 1 t = density (gaussianReal m v) t :=
    (funext (density_eq_compact _ _)).symm
  rw [he,(density_gaussianReal_log_derivative m v ht _).deriv]

theorem exactScore_prior {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    exactScore (prior hd m v) t x = field hd m v t x := by
  have h2 := gaussian_square_integrable m v
  let := compactModelPrior_probability (gaussianReal m v) 1
  have he : compactHeatDensity (gaussianReal m v) 1 t = gaussianPDFReal m (v+t.toNNReal) :=
    (funext (density_eq_compact _ _)).symm.trans (density_gaussianReal m v ht)
  have hv : v+t.toNNReal ≠ 0 := by
    have : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    positivity
  have hD : Differentiable ℝ (compactHeatDensity (gaussianReal m v) 1 t) := by
    rw [he]
    intro z
    exact (SqrtDiffusion.Channel.hasDerivAt_gaussianPDFReal m hv z).differentiableAt
  have hP (z : ℝ) : 0 < compactHeatDensity (gaussianReal m v) 1 t z := by
    rw [he]
    exact gaussianPDFReal_pos m _ z hv
  rw [prior,field,DiffusionLower.Dense.exactScore_embeddedPrior hd zero_lt_one ht _ (actual_model_memLp _ 1 h2),
    embeddedField,ite_eq_left ht]
  have htime : DiffusionLower.Dense.localVariance (1:ℝ) t = t := by simp [DiffusionLower.Dense.localVariance]
  rw [htime,compact_model_score ht hD hP,compactModelField,ite_eq_left ht]

theorem error_norm {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    ‖field hd 0 v t x - exactScore (prior hd m v) t x‖ = |m|/(t+v) := by
  have hden : 0 < t+(v:ℝ) := add_pos_of_pos_of_nonneg ht v.2
  rw [exactScore_prior hd m v ht,field,field,embeddedField,embeddedField,ite_eq_left ht,ite_eq_left ht]
  simp only [inv_one,one_smul,sub_sub_sub_cancel_right]
  rw [← map_sub,DiffusionLower.Dense.norm_padding]
  have htime : DiffusionLower.Dense.localVariance (1:ℝ) t = t := by simp [DiffusionLower.Dense.localVariance]
  rw [htime,scalar_score _ _ ht,scalar_score _ _ ht,← map_sub,LinearIsometryEquiv.norm_map]
  have hsub (z : ℝ) : (0-z)/(t+v)-(m-z)/(t+v) = -m/(t+v) := by ring
  rw [hsub,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hden]

theorem normalized_error_sq {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    t*‖field hd 0 v t x-exactScore (prior hd m v) t x‖^2 = t*m^2/(t+v)^2 := by
  rw [error_norm hd m v ht x,div_pow,sq_abs,mul_div_assoc]

theorem normalized_shift_error_sq {d : ℕ} (hd : 1 ≤ d) (esc : ℝ)
    (v : ℝ≥0) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    t*‖field hd 0 v t x-exactScore (prior hd (esc*sqrt v) v) t x‖^2 ≤ esc^2/4 := by
  rw [normalized_error_sq hd _ v ht x,mul_pow,Real.sq_sqrt (show 0 ≤ (v:ℝ) from v.2)]
  have hden : 0 < t+(v:ℝ) := add_pos_of_pos_of_nonneg ht v.2
  apply (div_le_iff₀ (sq_pos_of_pos hden)).2
  nlinarith [sq_nonneg (t-(v:ℝ)),sq_nonneg esc,mul_nonneg (sq_nonneg esc) (sq_nonneg (t-(v:ℝ)))]

theorem field_measurable {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0) :
    Measurable (field hd m v).onQueries := by
  have hP (t : ℝ) (ht : 0 < t) (x : ℝ) :
      0 < compactHeatDensity (gaussianReal m v) 1 t x := by
    rw [← density_eq_compact,density_gaussianReal m v ht]
    apply gaussianPDFReal_pos
    have : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    positivity
  exact DiffusionLower.Dense.measurable_embeddedField hd 1 _
    (compact_model_field_measurable (actual_model_field_smooth _ 1 hP))

theorem prior_second_moment {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0) :
    (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior hd m v) = ENNReal.ofReal ((v:ℝ)+m^2) := by
  rw [prior,compact_model_padding_eq hd]
  rw [lintegral_map (by fun_prop) (by unfold compactLineMap; fun_prop)]
  have he (y : ℝ) : ‖compactLineMap (EuclideanSpace.single (Fin.castLE hd 0) (1:ℝ)) 1 y‖^2 = y^2 := by
    simp [compactLineMap,norm_smul,Real.norm_eq_abs,sq_abs]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (gaussian_square_integrable m v)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),gaussian_second_moment]

theorem prior_admissible {d : ℕ} (hd : 1 ≤ d) (δ m : ℝ) (v : ℝ≥0)
    (hm : (v:ℝ)+m^2 ≤ d) : IsAdmissiblePrior d d δ (prior hd m v) := by
  refine ⟨inferInstance,?_,SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd δ _⟩
  rw [prior_second_moment]
  exact (ENNReal.ofReal_le_ofReal hm).trans_eq (ENNReal.ofReal_natCast d)

theorem normalized_error_bound {d : ℕ} (hd : 1 ≤ d) (m esc : ℝ) (v : ℝ≥0)
    (hm : m^2 ≤ esc^2*(v:ℝ)) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    t*‖field hd 0 v t x-exactScore (prior hd m v) t x‖^2 ≤ esc^2/4 := by
  rw [normalized_error_sq hd m v ht x]
  have hden : 0 < t+(v:ℝ) := add_pos_of_pos_of_nonneg ht v.2
  apply (div_le_iff₀ (sq_pos_of_pos hden)).2
  have hmul := mul_le_mul_of_nonneg_left hm ht.le
  have hsq := mul_nonneg (sq_nonneg esc) (sq_nonneg (t-(v:ℝ)))
  nlinarith

theorem pointwise_error {d : ℕ} (hd : 1 ≤ d) (m esc : ℝ) (v : ℝ≥0)
    (hesc : 0 ≤ esc) (hm : m^2 ≤ esc^2*(v:ℝ)) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    sqrt t*‖field hd 0 v t x-exactScore (prior hd m v) t x‖ ≤ esc := by
  apply (sq_le_sq₀ (by positivity) hesc).1
  rw [mul_pow,sq_sqrt ht.le]
  have h := normalized_error_bound hd m esc v hm ht x
  nlinarith [sq_nonneg esc]

def input {d : ℕ} (hd : 1 ≤ d) {δ m esc : ℝ} (v : ℝ≥0)
    (hδ : 0 < δ) (_hesc : 0 ≤ esc) (hm : m^2 ≤ esc^2*(v:ℝ))
    (hmom : (v:ℝ)+m^2 ≤ d) : Input d d δ esc where
  prior := prior hd m v
  field := field hd 0 v
  prior_ok := prior_admissible hd δ m v hmom
  field_ok := by
    refine ⟨field_measurable hd 0 v,fun t ht => ?_⟩
    let := isProbabilityMeasure_smoothed (prior hd m v) t
    have ht0 := hδ.trans_le ht
    have hmono : (∫⁻ x, ENNReal.ofReal (‖field hd 0 v t x-exactScore (prior hd m v) t x‖^2)
        ∂smoothed (prior hd m v) t) ≤ ENNReal.ofReal (esc^2/t) := by
      calc
        _ ≤ ∫⁻ _ : Euc d, ENNReal.ofReal (esc^2/t) ∂smoothed (prior hd m v) t := by
          apply lintegral_mono
          intro x
          apply ENNReal.ofReal_le_ofReal
          apply (le_div_iff₀ ht0).2
          have h := normalized_error_bound hd m esc v hm ht0 x
          nlinarith [sq_nonneg esc]
        _ = _ := by simp
    exact (mul_le_mul' le_rfl hmono).trans_eq (by
      rw [← ENNReal.ofReal_mul ht0.le]
      congr 1
      field_simp)

theorem input_allTimePointwise {d : ℕ} (hd : 1 ≤ d) {δ m esc : ℝ} (v : ℝ≥0)
    (hδ : 0 < δ) (hesc : 0 ≤ esc) (hm : m^2 ≤ esc^2*(v:ℝ))
    (hmom : (v:ℝ)+m^2 ≤ d) :
    DiffusionLower.CurrentManuscript.AllTimePointwiseScore (input hd v hδ hesc hm hmom) := by
  intro t ht x
  exact pointwise_error hd m esc v hesc hm ht x

end SqrtDiffusion.CurrentMatching.GaussianShift
