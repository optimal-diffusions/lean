import DiffusionLower.Dense.PhysicalChannel
import SqrtDiffusion.Channel.PhysicalMMSE
import SqrtDiffusion.Channel.PosteriorCentering
import SqrtDiffusion.Channel.CenteredMomentBounds
import SqrtDiffusion.Posterior.GaussianKernel
import SqrtDiffusion.Posterior.GaussianHypercontractivity

/-!
# The actual forward Gaussian pair and its posterior mean moment

CCDR arXiv:2602.01338v2, `cor:MGF-intrinsic` part (3).
The exact physical-pair statement was reviewed by `backup_reuse` and released
by the coordinator on 2026-10-17; see BACKUP-SOURCE-DEPENDENCIES.md Section 9.
All averaging uses actual Gaussian product measures and proved posterior
disintegration. No tower or exponential-moment conclusion is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Backup


variable {d : ℕ}

def forwardPairLaw (π : Measure (Euc d)) (t delta : ℝ) : Measure (Euc d × Euc d) :=
  (π.prod ((stdGaussian (Euc d)).prod (stdGaussian (Euc d)))).map
    (fun p => (p.1+Real.sqrt t • p.2.1,
      p.1+Real.sqrt t • p.2.1+Real.sqrt delta • p.2.2))

theorem physicalPosterior_eq (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    SqrtDiffusion.Channel.dataNoisePosterior π (SqrtDiffusion.Channel.varianceToLogSNR t) x = Dense.PhysicalChannel.posterior π t x := by
  have hs := SqrtDiffusion.Channel.exp_neg_varianceToLogSNR ht
  have he : Real.exp (SqrtDiffusion.Channel.varianceToLogSNR t) = (Real.sqrt t)⁻¹ := by
    rw [← hs, ← Real.exp_neg, neg_neg]
  simp only [SqrtDiffusion.Channel.dataNoisePosterior, Kernel.comap_apply, SqrtDiffusion.Channel.noiseScaleEquiv,
    MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
  change SqrtDiffusion.Channel.quadraticTilt π (Real.exp (SqrtDiffusion.Channel.varianceToLogSNR t))
    (Real.exp (SqrtDiffusion.Channel.varianceToLogSNR t) • x) = _
  rw [he]
  rfl

theorem lintegral_physicalPosterior (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) (f : Euc d × Euc d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f (x,y) ∂Dense.PhysicalChannel.posterior π t x ∂smoothed π t) =
      ∫⁻ p, f (p.1+Real.sqrt t • p.2,p.1) ∂π.prod (stdGaussian (Euc d)) := by
  let := isProbabilityMeasure_smoothed π t
  have hj := SqrtDiffusion.Channel.physical_posterior_disintegration π ht
  change smoothed π t ⊗ₘ SqrtDiffusion.Channel.dataNoisePosterior π (SqrtDiffusion.Channel.varianceToLogSNR t) = _ at hj
  simp_rw [← physicalPosterior_eq π ht]
  rw [← Measure.lintegral_compProd hf, hj, lintegral_map hf (by fun_prop)]

theorem physicalPosterior_memLp (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) (x : Euc d) (n : ℕ) :
    MemLp id n (Dense.PhysicalChannel.posterior π t x) := by
  rw [← physicalPosterior_eq π ht]
  exact SqrtDiffusion.Channel.memLp_posterior_nat π (SqrtDiffusion.Channel.varianceToLogSNR t)
    (Real.exp (SqrtDiffusion.Channel.varianceToLogSNR t) • x) n

/-- Pointwise Jensen, in nonnegative extended-integral form. -/
theorem physicalPosterior_mean_exp_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (x m : Euc d) :
    ENNReal.ofReal (Real.exp (‖Dense.PhysicalChannel.posteriorMean π t x-m‖^2/c)) ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (‖y-m‖^2/c)) ∂Dense.PhysicalChannel.posterior π t x := by
  let := Dense.PhysicalChannel.isProbabilityMeasure_posterior π t x
  have h2 : MemLp (fun y : Euc d => y-m) 2 (Dense.PhysicalChannel.posterior π t x) :=
    (physicalPosterior_memLp π ht x 2).sub (memLp_const m)
  have hi : Integrable (fun y : Euc d => y-m) (Dense.PhysicalChannel.posterior π t x) :=
    h2.integrable (by norm_num)
  have hsq := SqrtDiffusion.Channel.norm_integral_pow_le (Dense.PhysicalChannel.posterior π t x) 2 hi h2.integrable_norm_pow'
  have he : (∫ y, y-m ∂Dense.PhysicalChannel.posterior π t x) = Dense.PhysicalChannel.posteriorMean π t x-m := by
    change (∫ y, id y-m ∂Dense.PhysicalChannel.posterior π t x) = _
    rw [integral_sub ((physicalPosterior_memLp π ht x 2).integrable (by norm_num))
      (integrable_const m), integral_const]
    simp [Dense.PhysicalChannel.posteriorMean]
  rw [he] at hsq
  have hsq' : ‖Dense.PhysicalChannel.posteriorMean π t x-m‖^2/c ≤
      ∫ y, ‖y-m‖^2/c ∂Dense.PhysicalChannel.posterior π t x := by
    rw [integral_div]
    exact div_le_div_of_nonneg_right hsq hc.le
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hsq')).trans
    (SqrtDiffusion.Channel.ofReal_exp_integral_le_lintegral_exp (Dense.PhysicalChannel.posterior π t x)
      (fun y => ‖y-m‖^2/c) (by fun_prop) (h2.integrable_norm_pow'.div_const c))

theorem physicalMean_normalized (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) (z : Euc d) :
    Dense.PhysicalChannel.posteriorMean π t (Real.sqrt t • z) =
      Real.sqrt t • SqrtDiffusion.Channel.posteriorMean π
        (SqrtDiffusion.Channel.varianceToLogSNR t) z := by
  rw [Dense.PhysicalChannel.posteriorMean, ← physicalPosterior_eq π ht,
    ← SqrtDiffusion.Channel.exp_neg_varianceToLogSNR ht,
    SqrtDiffusion.Channel.posteriorMean_eq_smul_integral]
  change (∫ y, y ∂SqrtDiffusion.Channel.posterior π
    (SqrtDiffusion.Channel.varianceToLogSNR t)
    (Real.exp (SqrtDiffusion.Channel.varianceToLogSNR t) •
      (Real.exp (-SqrtDiffusion.Channel.varianceToLogSNR t) • z))) = _
  simp only [smul_smul, ← Real.exp_add, add_neg_cancel, neg_add_cancel,
    Real.exp_zero, one_smul]

/-- The one-time physical posterior fluctuation inherits the actual intrinsic moment. -/
theorem physical_fluctuation_exp_bound (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ p, ENNReal.ofReal (Real.exp
      (‖p.1-Dense.PhysicalChannel.posteriorMean π t
        (p.1+Real.sqrt t • p.2)‖^2/(32*t))) ∂π.prod (stdGaussian (Euc d))) ≤
      ENNReal.ofReal (Real.exp
        (16*SqrtDiffusion.Channel.intrinsicDimension d t π.support)) := by
  let u := SqrtDiffusion.Channel.varianceToLogSNR t
  let f : Euc d × Euc d → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp
    (‖p.2-Dense.PhysicalChannel.posteriorMean π t p.1‖^2/(32*t)))
  have hf : Measurable f := by
    have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
      (show Measurable (fun p : Euc d × Euc d => (t,p.1)) by fun_prop)
    dsimp [f]
    fun_prop
  have hj := SqrtDiffusion.Channel.physical_jointLaw_eq π ht
  rw [SqrtDiffusion.Channel.dataNoiseJointLaw_eq_map] at hj
  have he : (∫⁻ p, f (p.1+Real.sqrt t • p.2,p.1) ∂π.prod (stdGaussian (Euc d))) =
      ∫⁻ p, f (Real.sqrt t • p.1,p.2) ∂SqrtDiffusion.Channel.jointLaw π u := by
    rw [← lintegral_map hf (by fun_prop), ← hj,
      lintegral_map hf (by fun_prop)]
    simp only [SqrtDiffusion.Channel.noiseScaleEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, SqrtDiffusion.Channel.exp_neg_varianceToLogSNR ht]
    rfl
  change (∫⁻ p, f (p.1+Real.sqrt t • p.2,p.1) ∂π.prod (stdGaussian (Euc d))) ≤ _
  rw [he]
  have hpoint (p : Euc d × Euc d) :
      f (Real.sqrt t • p.1,p.2) ≤ ENNReal.ofReal (Real.exp
        ((1/32:ℝ)*SqrtDiffusion.Channel.posteriorTheta π u p.1 p.2)) := by
    have hx : p.2-Dense.PhysicalChannel.posteriorMean π t (Real.sqrt t • p.1) =
        Real.sqrt t • SqrtDiffusion.Channel.posteriorFluctuation π u p.1 p.2 := by
      rw [physicalMean_normalized π ht]
      unfold SqrtDiffusion.Channel.posteriorFluctuation
      rw [smul_sub, smul_smul,
        ← SqrtDiffusion.Channel.exp_neg_varianceToLogSNR ht, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_smul]
    dsimp [f]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt ht.le]
    unfold SqrtDiffusion.Channel.posteriorTheta
    have ha := abs_nonneg (inner ℝ
      (p.1-SqrtDiffusion.Channel.posteriorMean π u p.1)
      (SqrtDiffusion.Channel.posteriorFluctuation π u p.1 p.2))
    have hc : t*‖SqrtDiffusion.Channel.posteriorFluctuation π u p.1 p.2‖^2/(32*t) =
        ‖SqrtDiffusion.Channel.posteriorFluctuation π u p.1 p.2‖^2/32 := by field_simp
    rw [hc]
    linarith
  refine (lintegral_mono hpoint).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (SqrtDiffusion.Channel.joint_theta_exp_integrable_and_bound π u).1
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Fintype.card_fin] using SqrtDiffusion.Channel.joint_theta_exp_le_intrinsic
    π ht (show u ≤ -Real.log t/2 from le_rfl)

theorem lintegral_forward_noise_addition (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (f : Euc d × Euc d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (p.1,p.1+Real.sqrt t • p.2.1+Real.sqrt delta • p.2.2)
      ∂π.prod ((stdGaussian (Euc d)).prod (stdGaussian (Euc d)))) =
      ∫⁻ p, f (p.1,p.1+Real.sqrt (t+delta) • p.2) ∂π.prod (stdGaussian (Euc d)) := by
  have hT : 0 < t+delta := add_pos ht hd
  have hs : 0 < Real.sqrt (t+delta) := Real.sqrt_pos.mpr hT
  let mix : Euc d × Euc d → Euc d := fun p =>
    (Real.sqrt t/Real.sqrt (t+delta)) • p.1 +
      (Real.sqrt delta/Real.sqrt (t+delta)) • p.2
  have hr : (Real.sqrt t/Real.sqrt (t+delta))^2+
      (Real.sqrt delta/Real.sqrt (t+delta))^2=1 := by
    rw [div_pow,div_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hd.le,Real.sq_sqrt hT.le]
    field_simp
  have hm : MeasurePreserving mix ((stdGaussian (Euc d)).prod (stdGaussian (Euc d)))
      (stdGaussian (Euc d)) := SqrtDiffusion.Posterior.measurePreserving_gaussianMix _ _ hr
  have hp := ((MeasurePreserving.id π).prod hm).map_eq
  have he := congrArg (fun m : Measure (Euc d × Euc d) =>
    ∫⁻ p, f (p.1,p.1+Real.sqrt (t+delta) • p.2) ∂m) hp
  rw [lintegral_map (f := fun p : Euc d × Euc d =>
    f (p.1,p.1+Real.sqrt (t+delta) • p.2))
    (hf.comp (by fun_prop)) (by dsimp [mix]; fun_prop)] at he
  convert he using 1
  congr 1
  funext p
  dsimp [mix]
  apply congrArg f
  apply Prod.ext
  · rfl
  simp only [smul_add,smul_smul]
  have h₀ : Real.sqrt (t+delta)*(Real.sqrt t/Real.sqrt (t+delta))=Real.sqrt t := by
    field_simp
  have h₁ : Real.sqrt (t+delta)*(Real.sqrt delta/Real.sqrt (t+delta))=Real.sqrt delta := by
    field_simp
  rw [h₀,h₁]
  module

theorem forwardPairLaw_eq (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) :
    forwardPairLaw π t delta = ((smoothed π t).prod (stdGaussian (Euc d))).map
      (fun p => (p.1,p.1+Real.sqrt delta • p.2)) := by
  unfold forwardPairLaw smoothed
  have hp := Measure.map_prod_map (π.prod (stdGaussian (Euc d))) (stdGaussian (Euc d))
    (f := fun p => p.1+Real.sqrt t • p.2) (g := id) (by fun_prop) measurable_id
  rw [Measure.map_id] at hp
  rw [hp,Measure.map_map (by fun_prop) (by fun_prop),← Measure.prodAssoc_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem lintegral_forward_posterior (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t : ℝ} (ht : 0 < t) (delta : ℝ)
    (f : Euc d × Euc d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ g, ∫⁻ y, f (y,x+Real.sqrt delta • g)
      ∂Dense.PhysicalChannel.posterior π t x ∂stdGaussian (Euc d) ∂smoothed π t) =
      ∫⁻ p, f (p.1,p.1+Real.sqrt t • p.2.1+Real.sqrt delta • p.2.2)
        ∂π.prod ((stdGaussian (Euc d)).prod (stdGaussian (Euc d))) := by
  let f₀ : Euc d × Euc d → ℝ≥0∞ := fun p =>
    ∫⁻ g, f (p.2,p.1+Real.sqrt delta • g) ∂stdGaussian (Euc d)
  have hf₀ : Measurable f₀ := (hf.comp
    (show Measurable (fun p : (Euc d × Euc d) × Euc d =>
      (p.1.2,p.1.1+Real.sqrt delta • p.2)) by fun_prop)).lintegral_prod_right'
  calc
    _ = ∫⁻ x, ∫⁻ y, f₀ (x,y) ∂Dense.PhysicalChannel.posterior π t x ∂smoothed π t := by
      apply lintegral_congr
      intro x
      let := Dense.PhysicalChannel.isProbabilityMeasure_posterior π t x
      exact lintegral_lintegral_swap (hf.comp (show Measurable
        (fun p : Euc d × Euc d => (p.2,x+Real.sqrt delta • p.1)) by fun_prop)).aemeasurable
    _ = ∫⁻ p, f₀ (p.1+Real.sqrt t • p.2,p.1) ∂π.prod (stdGaussian (Euc d)) :=
      lintegral_physicalPosterior π ht f₀ hf₀
    _ = _ := by
      rw [lintegral_prod (fun p : Euc d × Euc d => f₀ (p.1+Real.sqrt t • p.2,p.1))
        (hf₀.comp (by fun_prop)).aemeasurable]
      rw [lintegral_prod (fun p : Euc d × (Euc d × Euc d) =>
        f (p.1,p.1+Real.sqrt t • p.2.1+Real.sqrt delta • p.2.2)) (hf.comp (show Measurable
        (fun p : Euc d × (Euc d × Euc d) =>
          (p.1,p.1+Real.sqrt t • p.2.1+Real.sqrt delta • p.2.2)) by fun_prop)).aemeasurable]
      apply lintegral_congr
      intro x
      rw [lintegral_prod (fun p : Euc d × Euc d =>
        f (x,x+Real.sqrt t • p.1+Real.sqrt delta • p.2)) (hf.comp (by fun_prop)).aemeasurable]

/-- CCDR's genuine two-time posterior mean exponential moment. -/
theorem forward_mean_exp_lintegral_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    (∫⁻ p, ENNReal.ofReal (Real.exp
      (‖Dense.PhysicalChannel.posteriorMean π t p.1-
        Dense.PhysicalChannel.posteriorMean π (t+delta) p.2‖^2/(32*(t+delta))))
        ∂forwardPairLaw π t delta) ≤
      ENNReal.ofReal (Real.exp
        (16*SqrtDiffusion.Channel.intrinsicDimension d (t+delta) π.support)) := by
  let := isProbabilityMeasure_smoothed π t
  let f : Euc d × Euc d → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp
    (‖p.1-Dense.PhysicalChannel.posteriorMean π (t+delta) p.2‖^2/(32*(t+delta))))
  have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : Euc d × Euc d => (t+delta,p.2)) by fun_prop)
  have hf : Measurable f := by
    exact (((measurable_fst.sub hm).norm.pow_const 2).div_const _).exp.ennreal_ofReal
  have hH : Measurable (fun p : Euc d × Euc d => ENNReal.ofReal (Real.exp
      (‖Dense.PhysicalChannel.posteriorMean π t p.1-
        Dense.PhysicalChannel.posteriorMean π (t+delta) p.2‖^2/(32*(t+delta))))) := by
    have hm₀ := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
      (show Measurable (fun p : Euc d × Euc d => (t,p.1)) by fun_prop)
    exact (((hm₀.sub hm).norm.pow_const 2).div_const _).exp.ennreal_ofReal
  rw [forwardPairLaw_eq,lintegral_map hH (by fun_prop),
    lintegral_prod (fun p : Euc d × Euc d => ENNReal.ofReal (Real.exp
      (‖Dense.PhysicalChannel.posteriorMean π t p.1-
        Dense.PhysicalChannel.posteriorMean π (t+delta)
          (p.1+Real.sqrt delta • p.2)‖^2/(32*(t+delta)))))
      (hH.comp (show Measurable (fun p : Euc d × Euc d =>
        (p.1,p.1+Real.sqrt delta • p.2)) by fun_prop)).aemeasurable]
  calc
    _ ≤ ∫⁻ x, ∫⁻ g, ∫⁻ y, f (y,x+Real.sqrt delta • g)
        ∂Dense.PhysicalChannel.posterior π t x ∂stdGaussian (Euc d) ∂smoothed π t := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro g
      exact physicalPosterior_mean_exp_le π (c := 32*(t+delta)) ht
        (mul_pos (by norm_num) (add_pos ht hd)) x
        (Dense.PhysicalChannel.posteriorMean π (t+delta) (x+Real.sqrt delta • g))
    _ = ∫⁻ p, f (p.1,p.1+Real.sqrt t • p.2.1+Real.sqrt delta • p.2.2)
        ∂π.prod ((stdGaussian (Euc d)).prod (stdGaussian (Euc d))) :=
      lintegral_forward_posterior π ht delta f hf
    _ = ∫⁻ p, f (p.1,p.1+Real.sqrt (t+delta) • p.2) ∂π.prod (stdGaussian (Euc d)) :=
      lintegral_forward_noise_addition π ht hd f hf
    _ ≤ _ := physical_fluctuation_exp_bound π (add_pos ht hd)

/-- The actual forward-pair exponential integrand. -/
def forwardMeanExp (π : Measure (Euc d)) (t delta : ℝ) (p : Euc d × Euc d) : ℝ :=
  Real.exp (‖Dense.PhysicalChannel.posteriorMean π t p.1-
    Dense.PhysicalChannel.posteriorMean π (t+delta) p.2‖^2/(32*(t+delta)))

theorem measurable_forwardMeanExp (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) : Measurable (forwardMeanExp π t delta) := by
  have hm₀ := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : Euc d × Euc d => (t,p.1)) by fun_prop)
  have hm₁ := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : Euc d × Euc d => (t+delta,p.2)) by fun_prop)
  unfold forwardMeanExp
  exact (((hm₀.sub hm₁).norm.pow_const 2).div_const _).exp

/-- Integrability is proved from the finite nonnegative bound before taking real integrals. -/
theorem forward_mean_exp_integrable_and_bound (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    Integrable (forwardMeanExp π t delta) (forwardPairLaw π t delta) ∧
    (∫ p, forwardMeanExp π t delta p ∂forwardPairLaw π t delta) ≤
      Real.exp (16*SqrtDiffusion.Channel.intrinsicDimension d (t+delta) π.support) := by
  have hm := measurable_forwardMeanExp π t delta
  have hn (p : Euc d × Euc d) : 0 ≤ forwardMeanExp π t delta p := (Real.exp_pos _).le
  have hb := forward_mean_exp_lintegral_le π ht hd
  change (∫⁻ p, ENNReal.ofReal (forwardMeanExp π t delta p) ∂forwardPairLaw π t delta) ≤ _ at hb
  have hi : Integrable (forwardMeanExp π t delta) (forwardPairLaw π t delta) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hn)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hb

end DiffusionLower.Backup
