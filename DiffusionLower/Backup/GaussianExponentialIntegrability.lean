import DiffusionLower.Backup.IdealPath
import DiffusionLower.Backup.TiltedRNSquare
import SqrtDiffusion.Channel.GaussianNormSquareMGF

/-!
# Qualitative Gaussian exponential and RN-square integrability

F1/F2 of the exact ideal finiteness contract: independently reviewed by
`backup_source` and released by the coordinator on 2026-10-17. Constants here
establish finiteness only and are not accuracy or complexity constants.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup
variable {d : ℕ}

/-- A linear norm term is absorbed into any strictly negative quadratic. -/
theorem integrable_exp_quadratic_norm_volume (a b c : ℝ) (ha : 0 < a) :
    Integrable (fun x : Euc d => Real.exp (-a*‖x‖^2+b*‖x‖+c)) volume := by
  have hi := (SqrtDiffusion.Channel.integrable_exp_neg_norm_sq (ι := Fin d)
    (a/2) (by positivity)).const_mul (Real.exp (c+b^2/(2*a)))
  apply hi.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hY : b*‖x‖ ≤ (a/2)*‖x‖^2+b^2/(2*a) := by
    rw [show (a/2)*‖x‖^2+b^2/(2*a)=(a^2*‖x‖^2+b^2)/(2*a) by field_simp]
    apply (le_div_iff₀ (by positivity : 0 < 2*a)).mpr
    nlinarith [sq_nonneg (a*‖x‖-b)]
  linarith

/-- Exact positive-variance Gaussian quadratic gate, with arbitrary center. -/
theorem integrable_arcGaussian_exp_quadratic_norm (m : Euc d) {v c : ℝ}
    (hv : 0 < v) (hgate : 2*c*v < 1) (b k : ℝ) :
    Integrable (fun x => Real.exp (c*‖x‖^2+b*‖x‖+k)) (arcGaussian m v) := by
  let a := 1/(2*v)-c
  have ha : 0 < a := by
    apply sub_pos.mpr
    exact (lt_div_iff₀ (by positivity : 0 < 2*v)).mpr (by nlinarith)
  have hi := (integrable_exp_quadratic_norm_volume (d := d) a
    (b+‖m‖/v) (k-‖m‖^2/(2*v)) ha).const_mul ((2*Real.pi*v)^(-(d:ℝ)/2))
  have hd : Measurable (fun x : Euc d => ENNReal.ofReal (gaussianKernel d v (x-m))) := by
    unfold gaussianKernel
    fun_prop
  rw [arcGaussian_eq_density hv]
  rw [integrable_withDensity_iff_integrable_smul' hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gaussianKernel_pos hv _).le,smul_eq_mul]
  apply hi.mono' (by unfold gaussianKernel; fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianKernel_pos hv _).le (Real.exp_pos _).le)]
  unfold gaussianKernel
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (by positivity) _).le
  apply Real.exp_le_exp.mpr
  have he : -‖x-m‖^2/(2*v)+(c*‖x‖^2+b*‖x‖+k) =
      -a*‖x‖^2+inner ℝ x m/v+b*‖x‖+k-‖m‖^2/(2*v) := by
    rw [norm_sub_sq_real]
    dsimp [a]
    field_simp
    ring
  rw [he]
  have hinner := div_le_div_of_nonneg_right (real_inner_le_norm x m) hv.le
  rw [show (b+‖m‖/v)*‖x‖=b*‖x‖+‖x‖*‖m‖/v by ring]
  linarith

/-- Base versus exponential tilt: exponential cancellation precedes RN conversion. -/
theorem rnSquare_base_tilt_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D : Ω → ℝ} (_hD : Measurable D)
    (hp : Integrable (fun x => Real.exp (D x)) μ)
    (hn : Integrable (fun x => Real.exp (-D x)) μ) :
    Integrable (fun x => (μ.rnDeriv (μ.tilted D) x).toReal^2) (μ.tilted D) ∧
      rnSquare μ (μ.tilted D) ≠ ∞ := by
  let := isProbabilityMeasure_tilted hp
  have hr : (fun x => (μ.rnDeriv (μ.tilted D) x).toReal) =ᵐ[μ.tilted D]
      fun x => Real.exp (-D x)*(∫ y, Real.exp (D y) ∂μ) := by
    apply (tilted_absolutelyContinuous μ D).ae_eq
    filter_upwards [toReal_rnDeriv_tilted_right μ μ hp,Measure.rnDeriv_self μ] with x hx hs
    simpa only [hs,ENNReal.toReal_one,mul_one] using hx
  have hi : Integrable (fun x => Real.exp (-2*D x)) (μ.tilted D) := by
    apply (integrable_tilted_iff hp _).mpr
    convert hn using 1
    funext x
    simp only [smul_eq_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  have hiRN : Integrable (fun x => (μ.rnDeriv (μ.tilted D) x).toReal^2) (μ.tilted D) := by
    apply (hi.mul_const ((∫ y, Real.exp (D y) ∂μ)^2)).congr
    filter_upwards [hr] with x hx
    rw [hx,mul_pow,← Real.exp_nat_mul]
    congr 1
    congr 1
    ring
  exact ⟨hiRN,rnSquare_ne_top_of_integrable μ (μ.tilted D) hiRN⟩

end DiffusionLower.Backup
