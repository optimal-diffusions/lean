import DiffusionLower.Backup.TiltedRNSquare
import DiffusionLower.Backup.GaussianArc
import SqrtDiffusion.Posterior.GaussianTranslationDensity
import SqrtDiffusion.Probability.FiniteHistoryRenyi

/-!
# Exact RN-square comparison of actual isotropic Gaussians

G2 of the independently reviewed and released Gaussian tilt contract.
The Gaussian translation density and linear MGF are proved existing suppliers;
RN-square invariance transports their actual laws through an affine embedding.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Exact square integral for the genuine translated standard Gaussian. -/
theorem rnSquare_map_add_stdGaussian (h : E) :
    rnSquare ((stdGaussian E).map (fun g => h+g)) (stdGaussian E) =
      ENNReal.ofReal (Real.exp (‖h‖^2)) := by
  have hm : Measurable (fun g : E => ENNReal.ofReal
      (SqrtDiffusion.Posterior.gaussianExponential 1 g h)) := by
    unfold SqrtDiffusion.Posterior.gaussianExponential
    fun_prop
  have he (g : E) : (SqrtDiffusion.Posterior.gaussianExponential 1 g h)^2 =
      Real.exp (-‖h‖^2)*Real.exp (2*⟪h,g⟫) := by
    unfold SqrtDiffusion.Posterior.gaussianExponential
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    norm_num
    ring
  have hi : Integrable (fun g : E =>
      (SqrtDiffusion.Posterior.gaussianExponential 1 g h)^2) (stdGaussian E) := by
    simp_rw [he]
    exact (SqrtDiffusion.Posterior.integrable_exp_inner_stdGaussian h 2).const_mul _
  have hv : (∫ g : E, (SqrtDiffusion.Posterior.gaussianExponential 1 g h)^2
      ∂stdGaussian E) = Real.exp (‖h‖^2) := by
    simp_rw [he]
    rw [integral_const_mul,SqrtDiffusion.Posterior.integral_exp_inner_stdGaussian,
      ← Real.exp_add]
    congr 1
    ring
  unfold rnSquare
  rw [SqrtDiffusion.Posterior.map_add_stdGaussian_eq_withDensity]
  calc
    _ = ∫⁻ g : E, ENNReal.ofReal
        ((SqrtDiffusion.Posterior.gaussianExponential 1 g h)^2) ∂stdGaussian E := by
      apply lintegral_congr_ae
      filter_upwards [Measure.rnDeriv_withDensity (stdGaussian E) hm] with g hg
      rw [hg,ENNReal.ofReal_pow (by unfold SqrtDiffusion.Posterior.gaussianExponential; positivity)]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun g => sq_nonneg _),hv]

/-- The affine standard-Gaussian representation preserves exact RN squares. -/
theorem arcGaussian_rnSquare (m0 m1 : E) {v : ℝ} (hv : 0 < v) :
    rnSquare (arcGaussian m0 v) (arcGaussian m1 v) =
      ENNReal.ofReal (Real.exp (‖m0-m1‖^2/v)) := by
  let h : E := (Real.sqrt v)⁻¹ • (m0-m1)
  let e : E ≃ᵐ E := (MeasurableEquiv.smul₀ (Real.sqrt v)
    (Real.sqrt_pos.mpr hv).ne').trans (MeasurableEquiv.addLeft m1)
  have he (g : E) : e g=m1+Real.sqrt v • g := rfl
  have hmap : ((stdGaussian E).map (fun g => h+g)).map e = arcGaussian m0 v := by
    rw [Measure.map_map e.measurable (by fun_prop)]
    congr 1
    funext g
    rw [Function.comp_apply,he,smul_add]
    have hh : Real.sqrt v • h=m0-m1 := by
      dsimp [h]
      rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hv).ne',one_smul]
    rw [hh]
    abel
  have hmapq : (stdGaussian E).map e=arcGaussian m1 v := rfl
  rw [← hmap,← hmapq]
  change (∫⁻ x, (((((stdGaussian E).map (fun g => h+g)).map e).rnDeriv
    ((stdGaussian E).map e) x)^2) ∂(stdGaussian E).map e)=_
  rw [SqrtDiffusion.Simulation.OneCoin.likelihoodSquare_map_eq _ _ e e.measurableEmbedding]
  change rnSquare ((stdGaussian E).map (fun g => h+g)) (stdGaussian E)=_
  rw [rnSquare_map_add_stdGaussian]
  congr 2
  dsimp [h]
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (Real.sqrt_pos.mpr hv),mul_pow,
    inv_pow,Real.sq_sqrt hv.le]
  ring

/-- Positive-variance isotropic Gaussian laws are mutually absolutely continuous. -/
theorem arcGaussian_mutually_ac (m0 m1 : E) {v : ℝ} (hv : 0 < v) :
    arcGaussian m0 v ≪ arcGaussian m1 v ∧ arcGaussian m1 v ≪ arcGaussian m0 v := by
  have hac (a b : E) : arcGaussian a v ≪ arcGaussian b v := by
    let h : E := (Real.sqrt v)⁻¹ • (a-b)
    let e : E ≃ᵐ E := (MeasurableEquiv.smul₀ (Real.sqrt v)
      (Real.sqrt_pos.mpr hv).ne').trans (MeasurableEquiv.addLeft b)
    have hp : ((stdGaussian E).map (fun g => h+g)).map e = arcGaussian a v := by
      rw [Measure.map_map e.measurable (by fun_prop)]
      congr 1
      funext g
      change b+Real.sqrt v • (h+g)=a+Real.sqrt v • g
      dsimp [h]
      rw [smul_add,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hv).ne',one_smul]
      abel
    have hq : (stdGaussian E).map e=arcGaussian b v := rfl
    rw [← hp,← hq]
    exact e.measurableEmbedding.absolutelyContinuous_map
      (SqrtDiffusion.Posterior.map_add_stdGaussian_absolutelyContinuous h)
  exact ⟨hac m0 m1,hac m1 m0⟩

end DiffusionLower.Backup
