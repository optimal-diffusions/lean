import SqrtDiffusion.Posterior.TiltConditioningGaussianMoments

/-! # Genuine joint and Gaussian Lp tail bounds for fixed observables -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [IsProbabilityMeasure μ] in
/-- Observable polynomial growth supplies true fixed-Gaussian Bochner sections. -/
theorem integrable_tiltConditioningLikelihood_observable_section (t c q : ℝ) (hc : 0 < c) (hq : 0 ≤ q)
    (β g r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (V : Ω → E) (hV : Measurable V) (hobs : ∀ ω, ‖V ω‖ ≤ eulerTiltStatistic r (U ω) ^ q)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ) :
    Integrable (fun ω => tiltConditioningLikelihoodWeight t β g (U ω) • V ω) μ := by
  have hi := integrable_tiltConditioning_statistic_rpow_exp r U hU c 0 q hc hq hexp
  simp only [zero_mul, Real.exp_zero, mul_one] at hi
  refine (hi.const_mul (Real.exp (‖t • β + g‖ ^ 2 / 2))).mono' (by unfold tiltConditioningLikelihoodWeight gaussianExponential; fun_prop) ?_
  filter_upwards [] with ω
  rw [norm_smul, Real.norm_eq_abs, tiltConditioningLikelihoodWeight_eq_gaussianExponential]
  have hw := norm_gaussianExponential_le_exp_norm_sq t (t • β + g) (U ω)
  rw [Real.norm_eq_abs] at hw
  exact mul_le_mul hw (hobs ω) (norm_nonneg _) (Real.exp_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The p-th norm integrand has an exact scalar Gaussian moment. -/
theorem integral_tiltConditioning_observable_norm_rpow (t p : ℝ)
    (β u : EuclideanSpace ℝ ι) (v : E) :
    (∫ g, ‖tiltConditioningLikelihoodWeight t β g u • v‖ ^ p ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ‖v‖ ^ p * Real.exp (t ^ 2 * p * (p - 1) * ‖u‖ ^ 2 / 2 + t ^ 2 * p * ⟪β, u⟫) := by
  have hpw (g : EuclideanSpace ℝ ι) : ‖tiltConditioningLikelihoodWeight t β g u • v‖ ^ p =
      tiltConditioningLikelihoodWeight t β g u ^ p * ‖v‖ ^ p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold tiltConditioningLikelihoodWeight gaussianExponential; positivity),
      Real.mul_rpow (by unfold tiltConditioningLikelihoodWeight gaussianExponential; positivity) (norm_nonneg _)]
  simp_rw [hpw]
  rw [integral_mul_const, integral_tiltConditioningLikelihoodWeight_rpow, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem integrable_tiltConditioning_observable_norm_rpow_gaussian (t p : ℝ)
    (β u : EuclideanSpace ℝ ι) (v : E) :
    Integrable (fun g => ‖tiltConditioningLikelihoodWeight t β g u • v‖ ^ p)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hpw (g : EuclideanSpace ℝ ι) : ‖tiltConditioningLikelihoodWeight t β g u • v‖ ^ p =
      tiltConditioningLikelihoodWeight t β g u ^ p * ‖v‖ ^ p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold tiltConditioningLikelihoodWeight gaussianExponential; positivity),
      Real.mul_rpow (by unfold tiltConditioningLikelihoodWeight gaussianExponential; positivity) (norm_nonneg _)]
  simp_rw [hpw]
  exact (integrable_tiltConditioningLikelihoodWeight_rpow t p β u).mul_const _

/-- The supplied exponential moment discharges the genuine joint p-moment,
with the exact Gaussian exponent and explicit polynomial slack. -/
theorem tiltConditioning_observable_joint_memLp_bound (t p c q K : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hq : 0 ≤ q) (hsmall : t ^ 2 * p ^ 2 ≤ c / 8)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (V : Ω → E) (hV : Measurable V) (hobs : ∀ ω, ‖V ω‖ ≤ eulerTiltStatistic r (U ω) ^ q)
    (A : Set Ω)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    MemLp (fun z : EuclideanSpace ℝ ι × Ω => tiltConditioningLikelihoodWeight t β z.1 (U z.2) • V z.2)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (μ.restrict A)) ∧
      eLpNorm (fun z : EuclideanSpace ℝ ι × Ω => tiltConditioningLikelihoodWeight t β z.1 (U z.2) • V z.2)
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (μ.restrict A)) ≤
        ENNReal.ofReal (momentFactor (q * p) (c / 4) ^ (1 / p) *
          Real.exp ((K + 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c) / p)) := by
  let F := fun z : EuclideanSpace ℝ ι × Ω => tiltConditioningLikelihoodWeight t β z.1 (U z.2) • V z.2
  let Θ := fun ω => eulerTiltStatistic r (U ω)
  let B := 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c
  let L := fun ω => ‖V ω‖ ^ p * Real.exp (t ^ 2 * p * (p - 1) * ‖U ω‖ ^ 2 / 2 + t ^ 2 * p * ⟪β, U ω⟫)
  have hp0 : 0 < p := by linarith
  have hpnonneg : 0 ≤ p := hp0.le
  have hmΘ : Measurable Θ := measurable_eulerTiltStatistic r hU
  have hqp : 0 ≤ q * p := mul_nonneg hq hp0.le
  have hmF : Measurable F := by dsimp [F]; unfold tiltConditioningLikelihoodWeight gaussianExponential; fun_prop
  have hnorm (ω : Ω) : ‖V ω‖ ^ p ≤ Θ ω ^ (q * p) := by
    have h := Real.rpow_le_rpow (norm_nonneg _) (hobs ω) hp0.le
    rw [← Real.rpow_mul (eulerTiltStatistic_nonneg r (U ω))] at h
    exact h
  have hL (ω : Ω) : L ω ≤ Real.exp B * (Θ ω ^ (q * p) * Real.exp (c / 4 * Θ ω)) := by
    have he := Real.exp_le_exp.mpr (tiltConditioningLikelihoodMoment_exponent_le t p c hp hc hsmall β r (U ω))
    calc
      _ ≤ Θ ω ^ (q * p) * Real.exp (c / 4 * Θ ω + B) :=
        mul_le_mul (hnorm ω) he (Real.exp_nonneg _) (Real.rpow_nonneg (eulerTiltStatistic_nonneg _ _) _)
      _ = _ := by rw [Real.exp_add]; ring
  have hiPoly := integrable_tiltConditioning_statistic_rpow_exp r U hU c (c / 4) (q * p) (by linarith) hqp hexp
  have hiL : Integrable L μ := (hiPoly.const_mul (Real.exp B)).mono'
    (by apply Measurable.aestronglyMeasurable; dsimp [L]; exact (hV.norm.pow_const p).mul (by fun_prop)) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by dsimp [L]; positivity)]; exact hL ω)
  have hgauss (ω : Ω) : Integrable (fun g => ‖F (g, ω)‖ ^ p) (stdGaussian (EuclideanSpace ℝ ι)) :=
    integrable_tiltConditioning_observable_norm_rpow_gaussian t p β (U ω) (V ω)
  have hmoment (ω : Ω) : (∫ g, ‖F (g, ω)‖ ^ p ∂stdGaussian (EuclideanSpace ℝ ι)) = L ω :=
    integral_tiltConditioning_observable_norm_rpow t p β (U ω) (V ω)
  have hiJoint : Integrable (fun z => ‖F z‖ ^ p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (μ.restrict A)) := by
    apply (integrable_prod_iff' (hmF.norm.pow_const p).aestronglyMeasurable).2
    constructor
    · exact Filter.Eventually.of_forall hgauss
    · have heq (ω : Ω) : (∫ g, ‖‖F (g, ω)‖ ^ p‖ ∂stdGaussian (EuclideanSpace ℝ ι)) = L ω := by
        simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hmoment ω
      simp_rw [heq]
      exact hiL.integrableOn
  have hMem : MemLp F (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (μ.restrict A)) := by
    apply (integrable_norm_rpow_iff hmF.aestronglyMeasurable (by simp [hp0]) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp0.le] using hiJoint
  have hhalf : Integrable (fun ω => Real.exp ((c / 4 + c / 4) * Θ ω)) μ := by
    refine hexp.mono' ((measurable_const.mul hmΘ).exp.aestronglyMeasurable) ?_
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (eulerTiltStatistic_nonneg _ _))
  have hhalfBound : (∫ ω, Real.exp ((c / 4 + c / 4) * Θ ω) ∂μ) ≤ Real.exp K :=
    (integral_mono hhalf hexp (fun ω => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (eulerTiltStatistic_nonneg _ _)))).trans hK
  have hpolyBound := integral_rpow_mul_exp_le (measurable_eulerTiltStatistic r hU)
    (fun ω => eulerTiltStatistic_nonneg r (U ω)) hqp (show 0 < c / 4 by positivity) hhalf
  have hfull : (∫ ω, L ω ∂μ) ≤ Real.exp B * (momentFactor (q * p) (c / 4) * Real.exp K) := by
    apply (integral_mono hiL (hiPoly.const_mul (Real.exp B)) hL).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hpolyBound.trans
      (mul_le_mul_of_nonneg_left hhalfBound (momentFactor_nonneg hqp (by positivity)))) (Real.exp_nonneg _)
  have hjointBound : (∫ z, ‖F z‖ ^ p ∂(stdGaussian (EuclideanSpace ℝ ι)).prod (μ.restrict A)) ≤
      momentFactor (q * p) (c / 4) * Real.exp (K + B) := by
    rw [integral_prod_symm (fun z => ‖F z‖ ^ p) hiJoint]
    simp_rw [hmoment]
    apply (setIntegral_le_integral hiL (Filter.Eventually.of_forall fun ω => by dsimp [L]; positivity)).trans
      (hfull.trans_eq (by rw [Real.exp_add]; ring))
  refine ⟨hMem, ?_⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by simp [hp0]) ENNReal.ofReal_ne_top hMem,
    ENNReal.toReal_ofReal hp0.le]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p) hjointBound (by positivity : 0 ≤ p⁻¹)
  rw [Real.mul_rpow (momentFactor_nonneg hqp (by positivity)) (Real.exp_nonneg _), ← Real.exp_mul] at h
  simpa only [B, one_div, div_eq_mul_inv, one_mul] using h


/-- The actual discarded observable has a genuine Gaussian Lp norm with the
small exceptional mass retained, so the tail exponent does not lose a factor p. -/
theorem tiltConditioning_observable_tail_memLp_bound [CompleteSpace E]
    (t p c q K R : ℝ) (hp : 2 ≤ p) (hc : 0 < c) (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hsmall : t ^ 2 * p ^ 2 ≤ c / 8)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (V : Ω → E) (hV : Measurable V) (hobs : ∀ ω, ‖V ω‖ ≤ eulerTiltStatistic r (U ω) ^ q)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    MemLp (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      tiltConditioningLikelihoodWeight t β g (U ω) • V ω ∂μ)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      tiltConditioningLikelihoodWeight t β g (U ω) • V ω ∂μ)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (momentFactor (q * p) (c / 4) ^ (1 / p) *
        Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * p * ‖β‖ ^ 2 / c)) := by
  let A := (tiltConditioningSet r U R)ᶜ
  let F := fun z : EuclideanSpace ℝ ι × Ω => tiltConditioningLikelihoodWeight t β z.1 (U z.2) • V z.2
  let C := momentFactor (q * p) (c / 4) ^ (1 / p)
  let B := 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c
  have hp0 : 0 < p := by linarith
  have hα : 0 ≤ 1 - 1 / p := by rw [sub_nonneg]; exact (div_le_one hp0).2 (by linarith)
  have hαhalf : 1 / 2 ≤ 1 - 1 / p := by
    have h := (div_le_iff₀ hp0).2 (show 1 ≤ 1 / 2 * p by linarith)
    linarith
  have hC : 0 ≤ C := Real.rpow_nonneg (momentFactor_nonneg (mul_nonneg hq hp0.le) (by positivity)) _
  have hmF : Measurable F := by dsimp [F]; unfold tiltConditioningLikelihoodWeight gaussianExponential; fun_prop
  have hj := tiltConditioning_observable_joint_memLp_bound t p c q K hp hc hq hsmall β r U hU V hV hobs A hexp hK
  have hs (g : EuclideanSpace ℝ ι) : Integrable (fun ω => F (g, ω)) (μ.restrict A) :=
    (integrable_tiltConditioningLikelihood_observable_section t c q hc hq β g r U hU V hV hobs hexp).integrableOn
  have ht := restricted_integral_memLp_bound A F hmF p (by linarith) hs hj.1
  refine ⟨ht.1, ht.2.trans ?_⟩
  have hmass : μ A ≤ ENNReal.ofReal (Real.exp (K - c * R ^ 2)) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (real_measure_tiltConditioningSet_compl_le r U hU c K R hc hR hexp hK)
  have hb := mul_le_mul (ENNReal.rpow_le_rpow (hmass) hα) hj.2 (zero_le) (zero_le)
  refine hb.trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hα, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_mul]
  calc
    Real.exp ((K - c * R ^ 2) * (1 - 1 / p)) * (C * Real.exp ((K + B) / p)) =
        C * Real.exp (K - (1 - 1 / p) * c * R ^ 2 + B / p) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      field_simp
      ring
    _ ≤ C * Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * p * ‖β‖ ^ 2 / c) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      have hB : B / p = 2 * t ^ 4 * p * ‖β‖ ^ 2 / c := by dsimp [B]; field_simp
      rw [hB]
      nlinarith [mul_le_mul_of_nonneg_right hαhalf (show 0 ≤ c * R ^ 2 by positivity)]

end SqrtDiffusion.Posterior
