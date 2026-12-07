import SqrtDiffusion.Complexity.V3Mmse.Estimator
import SqrtDiffusion.Complexity.V3Mmse.Reflection
import SqrtDiffusion.Channel.IntegratedEnergy
import SqrtDiffusion.Channel.Averaging
import SqrtDiffusion.Channel.GaussianCell
import SqrtDiffusion.Channel.DataCovariance
/-! # The key inequality of the finite MMSE decrement

The observation at time `u + h` is the observation `z = e^u x + g` at time `u` together with an
independent observation `w = s e^u x + g'` (`s² = e^{2h} - 1`): the orthogonal reflection
`(z, w) = (a z' + b n, b z' - a n)` of the time-`(u+h)` observation `z'` and an independent
Gaussian `n` (`a = e^{-h}`, `b = √(1 - e^{-2h})`). The linear estimator of `e^u x` from `(z, w)`
has mean square error `E tr C (I + tC)⁻¹`; an estimator built from `(z', n)` cannot beat the
posterior mean at time `u + h`, whose error is `e^{-2h} 𝒞₁(u+h)`.
`exp_mul_averagedCovarianceTrace_le` is the resulting inequality. The proof works with lower
integrals (`∫⁻`) so that no integrability of the estimator error is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Complexity.V3Mmse
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

omit [DecidableEq ι] in
lemma lintegral_triple_posterior (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (f : (E × E) × E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω : E × (E × E), f ((Real.exp u • ω.1 + ω.2.1, ω.1), ω.2.2) ∂μ.prod ((stdGaussian E).prod (stdGaussian E)) =
      ∫⁻ z, ∫⁻ x, ∫⁻ g, f ((z, x), g) ∂stdGaussian E ∂Channel.posterior μ u z ∂Channel.outputLaw μ u := by
  have hassoc := (MeasureTheory.measurePreserving_prodAssoc μ (stdGaussian E) (stdGaussian E))
  have hG : Measurable (fun ω : E × (E × E) => f ((Real.exp u • ω.1 + ω.2.1, ω.1), ω.2.2)) := by
    apply hf.comp
    fun_prop
  rw [← hassoc.lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding
    (fun ω : E × (E × E) => f ((Real.exp u • ω.1 + ω.2.1, ω.1), ω.2.2))]
  have hG2 : Measurable (fun q : (E × E) × E =>
      f ((Real.exp u • (MeasurableEquiv.prodAssoc q).1 + (MeasurableEquiv.prodAssoc q).2.1,
        (MeasurableEquiv.prodAssoc q).1), (MeasurableEquiv.prodAssoc q).2.2)) :=
    hG.comp MeasurableEquiv.prodAssoc.measurable
  rw [lintegral_prod _ hG2.aemeasurable]
  change ∫⁻ p : E × E, ∫⁻ g, f ((Real.exp u • p.1 + p.2, p.1), g) ∂stdGaussian E ∂μ.prod (stdGaussian E) = _
  have hK : Measurable (fun zx : E × E => ∫⁻ g, f (zx, g) ∂stdGaussian E) :=
    hf.lintegral_prod_right'
  have hφ : Measurable (fun p : E × E => (Real.exp u • p.1 + p.2, p.1)) := by fun_prop
  have h1 : ∫⁻ p : E × E, ∫⁻ g, f ((Real.exp u • p.1 + p.2, p.1), g) ∂stdGaussian E ∂μ.prod (stdGaussian E) =
      ∫⁻ zx, ∫⁻ g, f (zx, g) ∂stdGaussian E ∂Channel.jointLaw μ u := by
    rw [Channel.jointLaw_eq_map, lintegral_map hK hφ]
  rw [h1, ← Channel.posterior_disintegration, Measure.lintegral_compProd hK]


omit [DecidableEq ι] in
/-- Conditional variance bound: any estimator `c` of the scaled signal `e^u x` under the
posterior at time `u + h` has mean square error at least `e^{-2h} tr C_{u+h}`. -/
lemma ofReal_mul_trace_le_lintegral (μ : Measure E) [IsProbabilityMeasure μ] (u h : ℝ) (z c : E) :
    ENNReal.ofReal (Real.exp (-2 * h) * Channel.operatorTrace (Channel.posteriorCovariance μ (u + h) z)) ≤
      ∫⁻ x, ENNReal.ofReal (‖Real.exp u • x - c‖ ^ 2) ∂Channel.posterior μ (u + h) z := by
  set ν := Channel.posterior μ (u + h) z with hνdef
  have hν : MemLp id 2 ν := by simpa using Channel.memLp_posterior_nat μ (u + h) z 2
  have hint : Integrable (fun x : E => ‖Real.exp u • x - c‖ ^ 2) ν := by
    have h1 : MemLp (fun x : E => Real.exp u • x - c) 2 ν := (hν.const_smul (Real.exp u)).sub (memLp_const c)
    exact h1.integrable_norm_pow'
  have hpt : ∀ x : E, ‖Real.exp u • x - c‖ ^ 2 = Real.exp u ^ 2 * ‖Real.exp (-u) • c - x‖ ^ 2 := by
    intro x
    have : Real.exp u • x - c = -(Real.exp u • (Real.exp (-u) • c - x)) := by
      rw [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      abel
    rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u), mul_pow]
  have hdec := Channel.integral_dist_sq_decomposition ν hν (Real.exp (-u) • c)
  have hvar := Channel.trace_dataPosteriorCovariance_eq_centered_error μ (u + h) z
  rw [Channel.trace_dataPosteriorCovariance_eq_rescaled] at hvar
  have hscale : Real.exp u ^ 2 * Real.exp (-(u + h)) ^ 2 = Real.exp (-2 * h) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hge : Real.exp (-2 * h) * Channel.operatorTrace (Channel.posteriorCovariance μ (u + h) z) ≤
      ∫ x, ‖Real.exp u • x - c‖ ^ 2 ∂ν := by
    simp_rw [hpt]
    rw [integral_const_mul, hdec, ← hscale, mul_assoc, hvar]
    have : 0 ≤ ‖Real.exp (-u) • c - ∫ x, x ∂ν‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ Real.exp u ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg h2 this]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hge


omit [DecidableEq ι] in
lemma posteriorCovariance_inner_nat (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) (v w : E) :
    ∫ y, ⟪v, y - Channel.posteriorMean μ u z⟫ * ⟪w, y - Channel.posteriorMean μ u z⟫
        ∂Channel.signalPosterior μ u z =
      ⟪Channel.posteriorCovariance μ u z v, w⟫ := by
  rw [Channel.posteriorCovariance, InnerProductSpace.continuousLinearMapOfBilin_apply,
    covarianceBilin_apply (Channel.memLp_signalPosterior_nat μ u z 2)]
  rfl

/-- The error integrand of the linear estimator at the starting point `z`, posterior draw `x`,
and independent Gaussian `g`. -/
noncomputable def errIntegrand (μ : Measure E) [IsProbabilityMeasure μ] (u s : ℝ) (z x g : E) : ℝ :=
  ‖(Real.exp u • x - Channel.posteriorMean μ u z) -
    Posterior.matrixCLM (gain s (s ^ 2) (Posterior.channelCovMat μ u z))
      (s • (Real.exp u • x - Channel.posteriorMean μ u z) + g)‖ ^ 2

lemma lintegral_errIntegrand (μ : Measure E) [IsProbabilityMeasure μ] (u s : ℝ) (z : E) :
    ∫⁻ x, ∫⁻ g, ENNReal.ofReal (errIntegrand μ u s z x g) ∂stdGaussian E ∂Channel.posterior μ u z =
      ENNReal.ofReal (Matrix.trace (Posterior.channelCovMat μ u z *
        (1 + (s ^ 2) • Posterior.channelCovMat μ u z)⁻¹)) := by
  set ν := Channel.posterior μ u z with hν
  set ρ := Channel.signalPosterior μ u z with hρ
  have hρ2 : MemLp id 2 ρ := by simpa using Channel.memLp_signalPosterior_nat μ u z 2
  have hm : ∀ v w : E, ∫ y, ⟪v, y - Channel.posteriorMean μ u z⟫ * ⟪w, y - Channel.posteriorMean μ u z⟫ ∂ρ =
      ⟪Posterior.matrixCLM (Posterior.channelCovMat μ u z) v, w⟫ := by
    intro v w
    rw [posteriorCovariance_inner_nat, Posterior.posteriorCovariance_eq_matrixCLM]
  obtain ⟨hint, hval⟩ := linear_estimator_error ρ hρ2 (Posterior.channelCovMat_posSemidef μ u z)
    (Channel.posteriorMean μ u z) hm (s := s)
  set e : E × E → ℝ := fun p => ‖(p.1 - Channel.posteriorMean μ u z) -
        Posterior.matrixCLM (gain s (s ^ 2) (Posterior.channelCovMat μ u z))
          (s • (p.1 - Channel.posteriorMean μ u z) + p.2)‖ ^ 2 with he
  have hem : Measurable e := by
    simp only [he]
    fun_prop
  have hmapprod : ρ.prod (stdGaussian E) = (ν.prod (stdGaussian E)).map (Prod.map (fun x : E => Real.exp u • x) id) := by
    rw [hρ, Channel.signalPosterior, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  have h1 : ∫⁻ p, ENNReal.ofReal (e p) ∂ρ.prod (stdGaussian E) =
      ENNReal.ofReal (Matrix.trace (Posterior.channelCovMat μ u z *
        (1 + (s ^ 2) • Posterior.channelCovMat μ u z)⁻¹)) := by
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun p => sq_nonneg _)]
  rw [hmapprod, lintegral_map (hem.ennreal_ofReal) (by fun_prop)] at h1
  rw [← h1]
  exact (lintegral_prod (fun a : E × E => ENNReal.ofReal (e (Prod.map (fun x : E => Real.exp u • x) id a)))
    ((hem.ennreal_ofReal.comp (by fun_prop)).aemeasurable)).symm


/-- `a = e^{-h}`: the weight of the time-`u` observation inside the time-`u+h` observation. -/
noncomputable def shiftA (h : ℝ) : ℝ := Real.exp (-h)
/-- `b = √(1 - e^{-2h})`. -/
noncomputable def shiftB (h : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-2 * h))
/-- `s = e^h b = √(e^{2h} - 1)`: the signal strength of the independent additional observation. -/
noncomputable def shiftS (h : ℝ) : ℝ := Real.exp h * shiftB h

lemma shiftA_sq_add_shiftB_sq {h : ℝ} (hh : 0 ≤ h) : shiftA h ^ 2 + shiftB h ^ 2 = 1 := by
  have h1 : Real.exp (-2 * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : shiftB h ^ 2 = 1 - Real.exp (-2 * h) := Real.sq_sqrt (by linarith)
  have h3 : shiftA h ^ 2 = Real.exp (-2 * h) := by
    unfold shiftA
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h2, h3]
  ring

lemma shiftS_sq {h : ℝ} (hh : 0 ≤ h) : shiftS h ^ 2 = Real.exp (2 * h) - 1 := by
  have h1 : Real.exp (-2 * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : shiftB h ^ 2 = 1 - Real.exp (-2 * h) := Real.sq_sqrt (by linarith)
  have h3 : Real.exp h ^ 2 = Real.exp (2 * h) := by
    rw [← Real.exp_nat_mul]
    congr 1
  have h4 : Real.exp (2 * h) * Real.exp (-2 * h) = 1 := by
    rw [← Real.exp_add]
    simp
  unfold shiftS
  rw [mul_pow, h2, h3]
  nlinarith [h4]

lemma shiftA_mul_exp (h u : ℝ) : shiftA h * Real.exp (u + h) = Real.exp u := by
  unfold shiftA
  rw [← Real.exp_add]
  congr 1
  ring

lemma shiftB_mul_exp (h u : ℝ) : shiftB h * Real.exp (u + h) = shiftS h * Real.exp u := by
  unfold shiftS
  rw [Real.exp_add]
  ring


omit [DecidableEq ι] in
lemma measurable_channelCovMat (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Measurable (fun z : E => Posterior.channelCovMat μ u z) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact Tests.measurable_historyChannelCovarianceEntry μ (fun _ => u) id measurable_const measurable_id i j

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_matrix_entry {α : Type*} [MeasurableSpace α] {f : α → Matrix ι ι ℝ}
    (hf : Measurable f) (i j : ι) : Measurable (fun a => f a i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_matrix_of_entries {α : Type*} [MeasurableSpace α] {f : α → Matrix ι ι ℝ}
    (hf : ∀ i j, Measurable (fun a => f a i j)) : Measurable f := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact hf i j

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_matrix_add {α : Type*} [MeasurableSpace α] {f g : α → Matrix ι ι ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => f a + g a) :=
  measurable_matrix_of_entries fun i j => (measurable_matrix_entry hf i j).add (measurable_matrix_entry hg i j)

omit [DecidableEq ι] in
lemma measurable_matrix_mul {α : Type*} [MeasurableSpace α] {f g : α → Matrix ι ι ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a => f a * g a) := by
  apply measurable_matrix_of_entries
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (measurable_matrix_entry hf i k).mul (measurable_matrix_entry hg k j)

lemma measurable_gain_channelCovMat (μ : Measure E) [IsProbabilityMeasure μ] (u s t : ℝ) :
    Measurable (fun z : E => gain s t (Posterior.channelCovMat μ u z)) := by
  have hA := measurable_channelCovMat μ u
  have h1 : Measurable (fun z : E => (1 : Matrix ι ι ℝ) + t • Posterior.channelCovMat μ u z) :=
    measurable_matrix_add measurable_const (hA.const_smul t)
  have h2 := measurable_matrix_inv h1
  have h3 : Measurable (fun z : E => Posterior.channelCovMat μ u z *
      (1 + t • Posterior.channelCovMat μ u z)⁻¹) := measurable_matrix_mul hA h2
  exact h3.const_smul s

lemma measurable_errIntegrand (μ : Measure E) [IsProbabilityMeasure μ] (u s : ℝ) :
    Measurable (fun p : (E × E) × E => errIntegrand μ u s p.1.1 p.1.2 p.2) := by
  have hm : Measurable (fun p : (E × E) × E => Channel.posteriorMean μ u p.1.1) := by
    have := (Channel.measurable_posteriorMean μ).comp
      (measurable_const (a := u) |>.prodMk (measurable_fst.comp measurable_fst : Measurable (fun p : (E × E) × E => p.1.1)))
    exact this
  have hy : Measurable (fun p : (E × E) × E => Real.exp u • p.1.2 - Channel.posteriorMean μ u p.1.1) := by
    apply Measurable.sub _ hm
    fun_prop
  have hw : Measurable (fun p : (E × E) × E => s • (Real.exp u • p.1.2 - Channel.posteriorMean μ u p.1.1) + p.2) := by
    apply Measurable.add _ (by fun_prop)
    exact hy.const_smul s
  have hM : Measurable (fun p : (E × E) × E => gain s (s ^ 2) (Posterior.channelCovMat μ u p.1.1)) :=
    (measurable_gain_channelCovMat μ u s (s ^ 2)).comp (by fun_prop)
  have hK := measurable_matrixCLM_apply hM hw
  have h := (hy.sub hK).norm.pow_const 2
  unfold errIntegrand
  exact h


/-- The estimator of the scaled signal `e^u x` from the pair `(z', n)`, where `z'` is the time-`(u+h)`
observation and `n` an independent standard Gaussian: the reflection `(z,w) = (a z' + b n, b z' - a n)`
recovers the time-`u` observation `z` and the additional independent observation `w`. -/
noncomputable def estimateF (μ : Measure E) [IsProbabilityMeasure μ] (u h : ℝ) (z' n : E) : E :=
  Channel.posteriorMean μ u (shiftA h • z' + shiftB h • n) +
    Posterior.matrixCLM (gain (shiftS h) (shiftS h ^ 2)
      (Posterior.channelCovMat μ u (shiftA h • z' + shiftB h • n)))
      ((shiftB h • z' - shiftA h • n) -
        shiftS h • Channel.posteriorMean μ u (shiftA h • z' + shiftB h • n))

lemma measurable_estimateF (μ : Measure E) [IsProbabilityMeasure μ] (u h : ℝ) :
    Measurable (fun p : E × E => estimateF μ u h p.1 p.2) := by
  have hzc : Measurable (fun p : E × E => shiftA h • p.1 + shiftB h • p.2) := by fun_prop
  have hm : Measurable (fun p : E × E => Channel.posteriorMean μ u (shiftA h • p.1 + shiftB h • p.2)) :=
    (Channel.measurable_posteriorMean μ).comp (measurable_const.prodMk hzc)
  have hw : Measurable (fun p : E × E => (shiftB h • p.1 - shiftA h • p.2) -
      shiftS h • Channel.posteriorMean μ u (shiftA h • p.1 + shiftB h • p.2)) := by
    have hms : Measurable (fun p : E × E => shiftS h •
        Channel.posteriorMean μ u (shiftA h • p.1 + shiftB h • p.2)) := hm.const_smul (shiftS h)
    have hl : Measurable (fun p : E × E => shiftB h • p.1 - shiftA h • p.2) := by fun_prop
    exact hl.sub hms
  have hM : Measurable (fun p : E × E => gain (shiftS h) (shiftS h ^ 2)
      (Posterior.channelCovMat μ u (shiftA h • p.1 + shiftB h • p.2))) :=
    (measurable_gain_channelCovMat μ u (shiftS h) (shiftS h ^ 2)).comp hzc
  have hK := measurable_matrixCLM_apply hM hw
  have h1 := hm.add hK
  unfold estimateF
  exact h1

lemma estimate_error_eq (μ : Measure E) [IsProbabilityMeasure μ] (u h : ℝ) (x g'' n : E) :
    ‖Real.exp u • x - estimateF μ u h (Real.exp (u + h) • x + g'') n‖ ^ 2 =
      errIntegrand μ u (shiftS h) (Real.exp u • x + (shiftA h • g'' + shiftB h • n)) x
        (shiftB h • g'' - shiftA h • n) := by
  have hz : shiftA h • (Real.exp (u + h) • x + g'') + shiftB h • n =
      Real.exp u • x + (shiftA h • g'' + shiftB h • n) := by
    rw [smul_add, smul_smul, shiftA_mul_exp]
    abel
  have hw : shiftB h • (Real.exp (u + h) • x + g'') - shiftA h • n =
      shiftS h • (Real.exp u • x) + (shiftB h • g'' - shiftA h • n) := by
    rw [smul_add, smul_smul, shiftB_mul_exp, ← smul_smul]
    abel
  unfold estimateF errIntegrand
  rw [hz, hw]
  set m := Channel.posteriorMean μ u (Real.exp u • x + (shiftA h • g'' + shiftB h • n))
  have hv : (shiftS h • (Real.exp u • x) + (shiftB h • g'' - shiftA h • n)) - shiftS h • m =
      shiftS h • (Real.exp u • x - m) + (shiftB h • g'' - shiftA h • n) := by
    rw [smul_sub]
    abel
  rw [hv, sub_add_eq_sub_sub]

lemma measurable_trace_mul_inv (μ : Measure E) [IsProbabilityMeasure μ] (u t : ℝ) :
    Measurable (fun z : E => Matrix.trace (Posterior.channelCovMat μ u z *
      (1 + t • Posterior.channelCovMat μ u z)⁻¹)) := by
  have hA := measurable_channelCovMat μ u
  have h1 : Measurable (fun z : E => (1 : Matrix ι ι ℝ) + t • Posterior.channelCovMat μ u z) :=
    measurable_matrix_add measurable_const (hA.const_smul t)
  have h3 : Measurable (fun z : E => Posterior.channelCovMat μ u z *
      (1 + t • Posterior.channelCovMat μ u z)⁻¹) := measurable_matrix_mul hA (measurable_matrix_inv h1)
  unfold Matrix.trace
  exact Finset.measurable_sum _ fun i _ => measurable_matrix_entry h3 i i

lemma integrable_trace_mul_inv (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z : E => Matrix.trace (Posterior.channelCovMat μ u z *
      (1 + t • Posterior.channelCovMat μ u z)⁻¹)) (Channel.outputLaw μ u) := by
  refine (Channel.integrable_trace_posteriorCovariance μ u).mono'
    (measurable_trace_mul_inv μ u t).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have h0 := trace_mul_inv_nonneg (Posterior.channelCovMat_posSemidef μ u z) ht
  have h1 := trace_mul_inv_le_trace (Posterior.channelCovMat_posSemidef μ u z) ht
  rw [Real.norm_eq_abs, abs_of_nonneg h0, ← Posterior.trace_channelCovMat]
  exact h1

omit [DecidableEq ι] in
/-- The reflection of the independent Gaussians preserves the base measure. -/
lemma measurePreserving_reflect (μ : Measure E) [IsProbabilityMeasure μ] {h : ℝ} (hh : 0 ≤ h) :
    MeasurePreserving (Prod.map (id : E → E)
      (fun p : E × E => (shiftA h • p.1 + shiftB h • p.2, shiftB h • p.1 - shiftA h • p.2)))
      (μ.prod ((stdGaussian E).prod (stdGaussian E))) (μ.prod ((stdGaussian E).prod (stdGaussian E))) :=
  (MeasurePreserving.id μ).prod (measurePreserving_gaussianReflection _ _ (shiftA_sq_add_shiftB_sq hh))


/-- **Key inequality of `lem:mmse-increment`.** The observation at time `u+h` is the observation at
time `u` together with an independent observation `s e^u x + g'`; the linear estimator built from it
has error `tr C (I + tC)⁻¹`, `t = e^{2h} - 1`, and the posterior mean at time `u+h` does at least as well. -/
theorem exp_mul_averagedCovarianceTrace_le (μ : Measure E) [IsProbabilityMeasure μ] (u h : ℝ)
    (hh : 0 < h) :
    Real.exp (-2 * h) * Channel.averagedCovarianceTrace μ (u + h) ≤
      ∫ z, Matrix.trace (Posterior.channelCovMat μ u z *
        (1 + (Real.exp (2 * h) - 1) • Posterior.channelCovMat μ u z)⁻¹) ∂Channel.outputLaw μ u := by
  set γ : Measure E := stdGaussian E with hγ
  set P : Measure (E × (E × E)) := μ.prod (γ.prod γ) with hP
  have hs2 : shiftS h ^ 2 = Real.exp (2 * h) - 1 := shiftS_sq hh.le
  have ht0 : 0 ≤ Real.exp (2 * h) - 1 := by
    have := Real.one_le_exp (show 0 ≤ 2 * h by linarith)
    linarith
  -- (I) the value of the estimator error
  have hI : ∫⁻ ω : E × (E × E), ENNReal.ofReal (errIntegrand μ u (shiftS h)
        (Real.exp u • ω.1 + ω.2.1) ω.1 ω.2.2) ∂P =
      ENNReal.ofReal (∫ z, Matrix.trace (Posterior.channelCovMat μ u z *
        (1 + (Real.exp (2 * h) - 1) • Posterior.channelCovMat μ u z)⁻¹) ∂Channel.outputLaw μ u) := by
    have h1 := lintegral_triple_posterior μ u
      (fun q : (E × E) × E => ENNReal.ofReal (errIntegrand μ u (shiftS h) q.1.1 q.1.2 q.2))
      ((measurable_errIntegrand μ u (shiftS h)).ennreal_ofReal)
    simp only at h1
    rw [h1]
    simp_rw [lintegral_errIntegrand, hs2]
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_trace_mul_inv μ u ht0)
      (Filter.Eventually.of_forall fun z => trace_mul_inv_nonneg (Posterior.channelCovMat_posSemidef μ u z) ht0)]
  -- (II) the reflection
  have hrefl : ∫⁻ ω : E × (E × E), ENNReal.ofReal (‖Real.exp u • ω.1 -
        estimateF μ u h (Real.exp (u + h) • ω.1 + ω.2.1) ω.2.2‖ ^ 2) ∂P =
      ∫⁻ ω : E × (E × E), ENNReal.ofReal (errIntegrand μ u (shiftS h)
        (Real.exp u • ω.1 + ω.2.1) ω.1 ω.2.2) ∂P := by
    have hmp := measurePreserving_reflect μ hh.le
    have hG : Measurable (fun ω : E × (E × E) => ENNReal.ofReal (errIntegrand μ u (shiftS h)
        (Real.exp u • ω.1 + ω.2.1) ω.1 ω.2.2)) := by
      have := (measurable_errIntegrand μ u (shiftS h)).comp
        (show Measurable (fun ω : E × (E × E) => ((Real.exp u • ω.1 + ω.2.1, ω.1), ω.2.2)) by fun_prop)
      exact this.ennreal_ofReal
    rw [← hmp.lintegral_comp hG]
    refine lintegral_congr fun ω => ?_
    rw [estimate_error_eq]
    rfl
  -- (III) the lower bound for any estimator
  have hLB : ENNReal.ofReal (Real.exp (-2 * h) * Channel.averagedCovarianceTrace μ (u + h)) ≤
      ∫⁻ ω : E × (E × E), ENNReal.ofReal (‖Real.exp u • ω.1 -
        estimateF μ u h (Real.exp (u + h) • ω.1 + ω.2.1) ω.2.2‖ ^ 2) ∂P := by
    have hf : Measurable (fun q : (E × E) × E => ENNReal.ofReal
        (‖Real.exp u • q.1.2 - estimateF μ u h q.1.1 q.2‖ ^ 2)) := by
      have h0 := (measurable_estimateF μ u h).comp (show Measurable (fun q : (E × E) × E => (q.1.1, q.2)) by fun_prop)
      have h1 : Measurable (fun q : (E × E) × E => Real.exp u • q.1.2) := by fun_prop
      exact (h1.sub h0).norm.pow_const 2 |>.ennreal_ofReal
    have h1 := lintegral_triple_posterior μ (u + h) _ hf
    simp only at h1
    rw [h1]
    unfold Channel.averagedCovarianceTrace
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((Channel.integrable_trace_posteriorCovariance μ (u + h)).const_mul _)
      (Filter.Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le
        (Channel.trace_posteriorCovariance_nonneg μ (u + h) z))]
    refine lintegral_mono fun z => ?_
    have hae : AEMeasurable (Function.uncurry fun (x n : E) => ENNReal.ofReal
        (‖Real.exp u • x - estimateF μ u h z n‖ ^ 2))
        ((Channel.posterior μ (u + h) z).prod γ) := by
      apply Measurable.aemeasurable
      have h0 := (measurable_estimateF μ u h).comp (show Measurable (fun q : E × E => (z, q.2)) by fun_prop)
      have h1 : Measurable (fun q : E × E => Real.exp u • q.1) := by fun_prop
      exact (h1.sub h0).norm.pow_const 2 |>.ennreal_ofReal
    rw [lintegral_lintegral_swap hae]
    calc ENNReal.ofReal (Real.exp (-2 * h) * Channel.operatorTrace (Channel.posteriorCovariance μ (u + h) z))
        = ∫⁻ n, ENNReal.ofReal (Real.exp (-2 * h) *
            Channel.operatorTrace (Channel.posteriorCovariance μ (u + h) z)) ∂γ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono fun n => ofReal_mul_trace_le_lintegral μ u h z _
  have hfin : ENNReal.ofReal (Real.exp (-2 * h) * Channel.averagedCovarianceTrace μ (u + h)) ≤
      ENNReal.ofReal (∫ z, Matrix.trace (Posterior.channelCovMat μ u z *
        (1 + (Real.exp (2 * h) - 1) • Posterior.channelCovMat μ u z)⁻¹) ∂Channel.outputLaw μ u) := by
    rw [← hI, ← hrefl]
    exact hLB
  have hnn : 0 ≤ ∫ z, Matrix.trace (Posterior.channelCovMat μ u z *
        (1 + (Real.exp (2 * h) - 1) • Posterior.channelCovMat μ u z)⁻¹) ∂Channel.outputLaw μ u :=
    integral_nonneg fun z => trace_mul_inv_nonneg (Posterior.channelCovMat_posSemidef μ u z) ht0
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hfin

end SqrtDiffusion.Complexity.V3Mmse
