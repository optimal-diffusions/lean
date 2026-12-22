import DiffusionLower.CurrentManuscript.TailPosterior
import DiffusionLower.Revision20261203.CompactModelPadding
import DiffusionLower.Model.RevisedScoreDerivative

/-! Transport the actual scalar posterior through the physical coordinate isometry. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.CurrentManuscript

private theorem tilted_map_continuous {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) {e : E → F} (he : Continuous e) {f : F → ℝ} (hf : Continuous f) :
    (μ.map e).tilted f = (μ.tilted (fun y => f (e y))).map e := by
  have hN : (∫ y, Real.exp (f y) ∂μ.map e) = ∫ y, Real.exp (f (e y)) ∂μ :=
    integral_map he.measurable.aemeasurable (Real.continuous_exp.comp hf).aestronglyMeasurable
  ext s hs
  rw [Measure.tilted, withDensity_apply _ hs, Measure.map_apply he.measurable hs,
    Measure.tilted, withDensity_apply _ (he.measurable hs),
    setLIntegral_map hs (by fun_prop) he.measurable, hN]

open Revision20261203

theorem compactModelPosterior_map (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) (x : Euc 1) :
    Dense.PhysicalChannel.posterior (compactModelPrior μ 1) t x =
      (μ.tilted (fun u => -(compactScalarCoord x-u)^2/(2*t))).map compactScalarCoord.symm := by
  have hprior : compactModelPrior μ 1 = μ.map compactScalarCoord.symm := by
    simp only [compactModelPrior, Real.sqrt_one, one_mul]
  rw [Dense.PhysicalChannel.posterior, SqrtDiffusion.Channel.quadraticTilt,
    hprior, tilted_map_continuous μ compactScalarCoord.symm.continuous (by fun_prop)]
  congr 2
  funext u
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)),
    mul_pow, inv_pow, Real.sq_sqrt ht.le, ← compactScalarCoord.norm_map,
    map_sub, LinearIsometryEquiv.apply_symm_apply, Real.norm_eq_abs, sq_abs]
  ring

theorem currentTailModelPosterior_map {a R ell β w t : ℝ}
    (ht : 0 < t) (x : Euc 1) :
    Dense.PhysicalChannel.posterior (compactModelPrior (currentTailScalarLaw a R ell β w) 1) t x =
      (currentTailPosterior a R ell β w t (compactScalarCoord x)).map compactScalarCoord.symm :=
  compactModelPosterior_map _ ht x

theorem norm_physicalCovariance_compactModelPrior_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (compactModelPrior μ 1)]
    {t : ℝ} (ht : 0 < t) (x : Euc 1)
    [IsProbabilityMeasure (μ.tilted (fun u => -(compactScalarCoord x-u)^2/(2*t)))] :
    ‖physicalCovariance (compactModelPrior μ 1) t x‖ ≤
      variance id (μ.tilted (fun u => -(compactScalarCoord x-u)^2/(2*t))) / t := by
  let := compactModelPrior_probability μ 1
  let a := (Real.sqrt t)⁻¹
  let u := Real.log a
  let π := compactModelPrior μ 1
  let P := μ.tilted (fun y => -(compactScalarCoord x-y)^2/(2*t))
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hpost : SqrtDiffusion.Channel.posterior π u (a • x) = P.map compactScalarCoord.symm :=
    (channelPosterior_eq_physical π ht x).trans (compactModelPosterior_map μ ht x)
  have hm : SqrtDiffusion.Channel.posteriorMean π u (a • x) =
      a • compactScalarCoord.symm (∫ y, y ∂P) := by
    rw [SqrtDiffusion.Channel.posteriorMean_eq_smul_integral, Real.exp_log ha, hpost,
      integral_map (by fun_prop) (by fun_prop)]
    congr 1
    exact compactScalarCoord.symm.toLinearIsometry.integral_comp_comm (fun y : ℝ => y)
  calc
    _ ≤ SqrtDiffusion.Channel.operatorTrace (SqrtDiffusion.Channel.posteriorCovariance π u (a • x)) :=
      SqrtDiffusion.Channel.norm_posteriorCovariance_le_trace π u (a • x)
    _ = variance id P / t := by
      rw [← SqrtDiffusion.Channel.integral_posteriorFluctuation_norm_sq, hpost,
        integral_map (by fun_prop) (by unfold SqrtDiffusion.Channel.posteriorFluctuation; fun_prop)]
      simp only [SqrtDiffusion.Channel.posteriorFluctuation, hm]
      rw [show Real.exp u = a from Real.exp_log ha]
      simp only [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
        LinearIsometryEquiv.norm_map, mul_pow, sq_abs]
      have hv := variance_eq_integral (by fun_prop : AEMeasurable id P)
      simp only [id_eq] at hv
      rw [integral_const_mul, ← hv]
      dsimp [a]
      rw [inv_pow, Real.sq_sqrt ht.le]
      ring

end DiffusionLower.CurrentManuscript
