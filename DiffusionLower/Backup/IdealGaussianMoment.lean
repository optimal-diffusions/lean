import DiffusionLower.Backup.IdealAuxiliary

/-!
# Actual Gaussian integration of the ideal estimator

CCDR26 v2, Appendix F, retaining the physical variance factor t⁻².
The source-dependencies Section 14 exact statement passed distinct review by
`backup_reuse` and coordinator release on 2026-10-17. Every exponential
calculation is in nonnegative extended integrals; no finite moment or clipping
accuracy is an assumed supplier.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup
variable {d : ℕ}

theorem lintegral_exp_inner_arcGaussian {v : ℝ} (hv : 0 ≤ v) (u : Euc d) (s : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (s*⟪z,u⟫)) ∂arcGaussian 0 v) =
      ENNReal.ofReal (Real.exp (v*s^2*‖u‖^2/2)) := by
  rw [arcGaussian,lintegral_map (by fun_prop) (by fun_prop)]
  simp only [zero_add,real_inner_smul_left]
  simp only [real_inner_comm]
  have he (z : Euc d) : s*(Real.sqrt v*⟪u,z⟫) = (s*Real.sqrt v)*⟪u,z⟫ := by ring
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (SqrtDiffusion.Posterior.integrable_exp_inner_stdGaussian u (s*Real.sqrt v))
    (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le),
    SqrtDiffusion.Posterior.integral_exp_inner_stdGaussian]
  congr 2
  rw [mul_pow,Real.sq_sqrt hv]
  ring

theorem measurable_idealWeight_triple (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) (y : Euc d) :
    Measurable (fun p : ℝ × (Euc d × (Euc d × Euc d)) => idealWeight π t delta y p.1 p.2) := by
  have ha := measurable_gaussianArc (ι := Fin d)
  have hv := measurable_gaussianArcVelocity (ι := Fin d)
  have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : ℝ × (Euc d × (Euc d × Euc d)) =>
      (t,gaussianArc p.1 p.2)) from measurable_const.prodMk ha)
  exact measurable_const.mul (hv.inner (hm.sub measurable_const))

/-- Exact signed Gaussian MGF, under the genuine independent triple law. -/
theorem idealWeight_signed_exp (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta v : ℝ} (ht : 0 < t) (hv : 0 < v) (h y : Euc d) (r s : ℝ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (s*idealWeight π t delta y r p)) ∂arcTripleLaw h v) =
      ∫⁻ z, ENNReal.ofReal (Real.exp ((arcVariance*v*s^2/(2*t^2))*
        ‖Dense.PhysicalChannel.posteriorMean π t z-
          Dense.PhysicalChannel.posteriorMean π (t+delta) y‖^2)) ∂arcGaussian h v := by
  let f : Euc d × Euc d → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp
    ((s/t)*⟪p.2,Dense.PhysicalChannel.posteriorMean π t p.1-
      Dense.PhysicalChannel.posteriorMean π (t+delta) y⟫))
  have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : Euc d × Euc d => (t,p.1)) by fun_prop)
  have hf : Measurable f :=
    (measurable_const.mul (measurable_snd.inner (hm.sub measurable_const))).exp.ennreal_ofReal
  have he : (∫⁻ p, f (gaussianArc r p,gaussianArcVelocity r p) ∂arcTripleLaw h v) =
      ∫⁻ p, f p ∂(arcGaussian h v).prod (arcGaussian 0 (arcVariance*v)) := by
    rw [← gaussianArc_joint_law h hv r,lintegral_map hf (by
      unfold gaussianArc gaussianArcVelocity arcA arcB arcADot arcBDot arcTheta
      fun_prop)]
  have hleft : (fun p : Euc d × (Euc d × Euc d) =>
      ENNReal.ofReal (Real.exp (s*idealWeight π t delta y r p))) =
      fun p => f (gaussianArc r p,gaussianArcVelocity r p) := by
    funext p
    unfold f idealWeight
    congr 2
    ring
  rw [hleft,he,lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro z
  dsimp [f]
  rw [lintegral_exp_inner_arcGaussian (mul_nonneg arcVariance_pos.le hv.le)]
  congr 2
  field_simp

theorem exp_mul_abs_le (s w : ℝ) (_hs : 0 ≤ s) :
    Real.exp (s*|w|) ≤ Real.exp (s*w)+Real.exp (-s*w) := by
  by_cases hw : 0 ≤ w
  · rw [abs_of_nonneg hw]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos (not_le.mp hw).le]
    have he : s*(-w)= -s*w := by ring
    rw [he]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Absolute exponential moment, with the genuine Gaussian velocity variance. -/
theorem idealWeight_abs_exp (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta v s : ℝ} (ht : 0 < t) (hv : 0 < v) (hs : 0 ≤ s)
    (h y : Euc d) (r : ℝ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (s*|idealWeight π t delta y r p|)) ∂arcTripleLaw h v) ≤
      2*∫⁻ z, ENNReal.ofReal (Real.exp ((3*v*s^2/(2*t^2))*
        ‖Dense.PhysicalChannel.posteriorMean π t z-
          Dense.PhysicalChannel.posteriorMean π (t+delta) y‖^2)) ∂arcGaussian h v := by
  have ha : Measurable (fun p : Euc d × (Euc d × Euc d) => gaussianArc r p) := by
    unfold gaussianArc
    fun_prop
  have hvM : Measurable (fun p : Euc d × (Euc d × Euc d) => gaussianArcVelocity r p) := by
    unfold gaussianArcVelocity
    fun_prop
  have hmM := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : Euc d × (Euc d × Euc d) => (t,gaussianArc r p)) from
      measurable_const.prodMk ha)
  have hm : Measurable (fun p : Euc d × (Euc d × Euc d) => idealWeight π t delta y r p) :=
    measurable_const.mul (hvM.inner (hmM.sub measurable_const))
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (s*idealWeight π t delta y r p))+
        ENNReal.ofReal (Real.exp (-s*idealWeight π t delta y r p)) ∂arcTripleLaw h v := by
      apply lintegral_mono
      intro p
      dsimp only
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (exp_mul_abs_le s _ hs)
    _ = 2*∫⁻ z, ENNReal.ofReal (Real.exp ((arcVariance*v*s^2/(2*t^2))*
        ‖Dense.PhysicalChannel.posteriorMean π t z-
          Dense.PhysicalChannel.posteriorMean π (t+delta) y‖^2)) ∂arcGaussian h v := by
      rw [lintegral_add_left (f := fun p => ENNReal.ofReal (Real.exp (s*idealWeight π t delta y r p)))
        (measurable_const.mul hm).exp.ennreal_ofReal,
        idealWeight_signed_exp π ht hv,idealWeight_signed_exp π ht hv]
      simp only [neg_sq]
      exact (two_mul _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ≥0∞) ≤ 2)
      apply lintegral_mono
      intro z
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      gcongr
      exact arcVariance_le_three

def idealEstimatorLaw (h : Euc d) (v : ℝ) : Measure (Euc d × (ℝ × (Euc d × Euc d))) :=
  (arcGaussian h v).prod (PoissonRejection.unitUniform.prod (idealAuxLaw h v))

instance (h : Euc d) (v : ℝ) : IsProbabilityMeasure (idealEstimatorLaw h v) := by
  unfold idealEstimatorLaw
  infer_instance

/-- Literal reordering of the independent proposal, uniform time and Gaussian auxiliaries. -/
theorem lintegral_idealEstimatorLaw (h : Euc d) (v : ℝ)
    (f : ℝ × (Euc d × (Euc d × Euc d)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (p.2.1,(p.1,p.2.2)) ∂idealEstimatorLaw h v) =
      ∫⁻ r, ∫⁻ p, f (r,p) ∂arcTripleLaw h v ∂PoissonRejection.unitUniform := by
  have hseed : Measurable (fun p : Euc d × (ℝ × (Euc d × Euc d)) =>
      f (p.2.1,(p.1,p.2.2))) := hf.comp (by fun_prop)
  have hswap : Measurable (fun p : (Euc d × ℝ) × (Euc d × Euc d) =>
      f (p.1.2,(p.1.1,p.2))) := hf.comp (by fun_prop)
  calc
    _ = ∫⁻ x, ∫⁻ r, ∫⁻ a, f (r,(x,a)) ∂idealAuxLaw h v
        ∂PoissonRejection.unitUniform ∂arcGaussian h v := by
      rw [idealEstimatorLaw,lintegral_prod _ hseed.aemeasurable]
      apply lintegral_congr
      intro x
      exact lintegral_prod _ (hf.comp (show Measurable
        (fun p : ℝ × (Euc d × Euc d) => (p.1,(x,p.2))) by fun_prop)).aemeasurable
    _ = ∫⁻ r, ∫⁻ x, ∫⁻ a, f (r,(x,a)) ∂idealAuxLaw h v
        ∂arcGaussian h v ∂PoissonRejection.unitUniform :=
      lintegral_lintegral_swap hswap.lintegral_prod_right'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro r
      exact (lintegral_prod _ (hf.comp (show Measurable
        (fun p : Euc d × (Euc d × Euc d) => (r,p)) by fun_prop)).aemeasurable).symm

theorem exp_tail_sub_one_le (s B w : ℝ) :
    Real.exp (s*max 0 (|w|-B))-1 ≤ Real.exp (-s*B)*Real.exp (s*|w|) := by
  by_cases hw : 0 ≤ |w|-B
  · rw [max_eq_right hw,← Real.exp_add]
    have he : -s*B+s*|w| = s*(|w|-B) := by ring
    rw [he]
    linarith
  · rw [max_eq_left (not_le.mp hw).le,mul_zero,Real.exp_zero,sub_self]
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le

/-- The actual clipped tail, with the Gaussian coefficient and variance factor intact. -/
theorem idealWeight_tail_exp (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta v B ell : ℝ} (ht : 0 < t) (hv : 0 < v) (_hB : 0 ≤ B) (hell : 0 ≤ ell)
    (h y : Euc d) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (2*ell*max 0
      (|idealWeight π t delta y p.2.1 (p.1,p.2.2)|-B))-1) ∂idealEstimatorLaw h v) ≤
      ENNReal.ofReal (2*Real.exp (-2*ell*B))*
        ∫⁻ z, ENNReal.ofReal (Real.exp ((6*ell^2*v/t^2)*
          ‖Dense.PhysicalChannel.posteriorMean π t z-
            Dense.PhysicalChannel.posteriorMean π (t+delta) y‖^2)) ∂arcGaussian h v := by
  have hm := measurable_idealWeight_triple π t delta y
  have habs : Measurable (fun p : ℝ × (Euc d × (Euc d × Euc d)) =>
      |idealWeight π t delta y p.1 p.2|) := by simpa only [Real.norm_eq_abs] using hm.norm
  have hf : Measurable (fun p : ℝ × (Euc d × (Euc d × Euc d)) =>
      ENNReal.ofReal (Real.exp (2*ell*max 0 (|idealWeight π t delta y p.1 p.2|-B))-1)) :=
    (((measurable_const.mul (measurable_const.max (habs.sub measurable_const))).exp).sub
      measurable_const).ennreal_ofReal
  rw [lintegral_idealEstimatorLaw h v _ hf]
  let M : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (Real.exp ((6*ell^2*v/t^2)*
    ‖Dense.PhysicalChannel.posteriorMean π t z-
      Dense.PhysicalChannel.posteriorMean π (t+delta) y‖^2)) ∂arcGaussian h v
  have hbound (r : ℝ) :
      (∫⁻ p, ENNReal.ofReal (Real.exp (2*ell*max 0
        (|idealWeight π t delta y r p|-B))-1) ∂arcTripleLaw h v) ≤
        ENNReal.ofReal (2*Real.exp (-2*ell*B))*M := by
    have hmR : Measurable (fun p : Euc d × (Euc d × Euc d) =>
        ENNReal.ofReal (Real.exp (2*ell*|idealWeight π t delta y r p|))) := by
      exact (habs.comp (show Measurable
        (fun p : Euc d × (Euc d × Euc d) => (r,p)) by fun_prop)).const_mul (2*ell) |>.exp.ennreal_ofReal
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (-2*ell*B))*
          ENNReal.ofReal (Real.exp (2*ell*|idealWeight π t delta y r p|)) ∂arcTripleLaw h v := by
        apply lintegral_mono
        intro p
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        simpa only [neg_mul] using exp_tail_sub_one_le (2*ell) B (idealWeight π t delta y r p)
      _ = ENNReal.ofReal (Real.exp (-2*ell*B))*
          ∫⁻ p, ENNReal.ofReal (Real.exp (2*ell*|idealWeight π t delta y r p|)) ∂arcTripleLaw h v :=
        lintegral_const_mul _ hmR
      _ ≤ ENNReal.ofReal (Real.exp (-2*ell*B))*(2*M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hb := idealWeight_abs_exp π (delta := delta) ht hv (by positivity : 0 ≤ 2*ell) h y r
        have he : 3*v*(2*ell)^2/(2*t^2)=6*ell^2*v/t^2 := by ring
        simpa only [he,M] using hb
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num; ring
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (2*Real.exp (-2*ell*B))*M ∂PoissonRejection.unitUniform :=
      lintegral_mono hbound
    _ = _ := by simp [M]

end DiffusionLower.Backup
