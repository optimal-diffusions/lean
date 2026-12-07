import SqrtDiffusion.Posterior.TiltConditioningGaussianProjection
import SqrtDiffusion.Posterior.TiltConditioningJointMoment
import SqrtDiffusion.Posterior.TiltConditioningTailObservables
import SqrtDiffusion.Posterior.TiltConditioningRatio

/-! # Genuine joint moments for Gaussian projection likelihood tails -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The true supplied moment controls the actual joint Gaussian projection field. -/
theorem tiltConditioning_gaussianProjection_joint_memLp_bound (t p c K : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hsmall : t ^ 2 * p ^ 2 ≤ c / 8)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U) (A : Set Ω)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    MemLp (fun z : EuclideanSpace ℝ ι × Ω => ⟪z.1, U z.2⟫ * tiltConditioningLikelihoodWeight t β z.1 (U z.2))
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (μ.restrict A)) ∧
    eLpNorm (fun z : EuclideanSpace ℝ ι × Ω => ⟪z.1, U z.2⟫ * tiltConditioningLikelihoodWeight t β z.1 (U z.2))
      (ENNReal.ofReal p) ((stdGaussian (EuclideanSpace ℝ ι)).prod (μ.restrict A)) ≤
      ENNReal.ofReal (Real.sqrt (2 * p) * momentFactor (p / 2) (c / 4) ^ (1 / p) *
        Real.exp ((K + 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c) / p)) := by
  let F := fun z : EuclideanSpace ℝ ι × Ω => ⟪z.1, U z.2⟫ * tiltConditioningLikelihoodWeight t β z.1 (U z.2)
  let Θ := fun ω => eulerTiltStatistic r (U ω)
  let B := 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c
  let D := Real.sqrt (2 * p) ^ p
  let L := fun ω => D * Real.exp B * (Θ ω ^ (p / 2) * Real.exp (c / 4 * Θ ω))
  let C := Real.sqrt (2 * p) * momentFactor (p / 2) (c / 4) ^ (1 / p) * Real.exp ((K + B) / p)
  have hp0 : 0 < p := by linarith
  have hM : 0 ≤ momentFactor (p / 2) (c / 4) := momentFactor_nonneg (by positivity) (by positivity)
  have hmF : Measurable F := by dsimp [F]; unfold tiltConditioningLikelihoodWeight gaussianExponential; fun_prop
  have hiPoly := integrable_tiltConditioning_statistic_rpow_exp r U hU c (c / 4) (p / 2) (by linarith) (by positivity) hexp
  have hiL : Integrable L μ := hiPoly.const_mul (D * Real.exp B)
  have hnorm (ω : Ω) : ‖U ω‖ ^ p ≤ Θ ω ^ (p / 2) := by
    have h := Real.rpow_le_rpow (sq_nonneg ‖U ω‖) (show ‖U ω‖ ^ 2 ≤ Θ ω from le_add_of_nonneg_right (abs_nonneg _)) (by positivity : 0 ≤ p / 2)
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2] at h
    simpa only [Nat.cast_ofNat, show 2 * (p / 2) = p by ring] using h
  have hm (ω : Ω) : (∫ g, ‖F (g, ω)‖ ^ p ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ L ω := by
    apply (integral_norm_rpow_tiltConditioningGaussianProjection_le_statistic t p c hp hc hsmall β r (U ω)).trans
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), Real.exp_add]
    change D * ‖U ω‖ ^ p * (Real.exp (c / 4 * Θ ω) * Real.exp B) ≤ L ω
    calc
      _ = D * Real.exp B * (‖U ω‖ ^ p * Real.exp (c / 4 * Θ ω)) := by ring
      _ ≤ L ω := by
        dsimp [L]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hnorm ω) (Real.exp_nonneg _)) (by dsimp [D]; positivity)
  have hmΘ : Measurable Θ := measurable_eulerTiltStatistic r hU
  have hiHalf : Integrable (fun ω => Real.exp ((c / 4 + c / 4) * Θ ω)) μ := by
    refine hexp.mono' ((measurable_const.mul hmΘ).exp.aestronglyMeasurable) ?_
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (eulerTiltStatistic_nonneg _ _))
  have hHalf : (∫ ω, Real.exp ((c / 4 + c / 4) * Θ ω) ∂μ) ≤ Real.exp K :=
    (integral_mono hiHalf hexp fun ω => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (eulerTiltStatistic_nonneg _ _))).trans hK
  have hpoly := integral_rpow_mul_exp_le hmΘ (fun ω => eulerTiltStatistic_nonneg r (U ω))
    (show 0 ≤ p / 2 by positivity) (show 0 < c / 4 by positivity) hiHalf
  have hfull : (∫ ω, L ω ∂μ) ≤ D * Real.exp B * (momentFactor (p / 2) (c / 4) * Real.exp K) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hpoly.trans (mul_le_mul_of_nonneg_left hHalf
      (momentFactor_nonneg (by positivity) (by positivity)))) (by dsimp [D]; positivity)
  have hCp : C ^ p = D * Real.exp B * (momentFactor (p / 2) (c / 4) * Real.exp K) := by
    dsimp [C, D]
    rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (momentFactor_nonneg (by positivity) (by positivity)) _),
      ← Real.rpow_mul (momentFactor_nonneg (by positivity) (by positivity)),
      show (1 / p) * p = 1 by field_simp, Real.rpow_one, ← Real.exp_mul,
      show (K + B) / p * p = K + B by field_simp, Real.exp_add]
    ring
  apply joint_memLp_bound_of_gaussian_sections F hmF p C hp0 (by dsimp [C]; positivity) L hiL.integrableOn
    (fun ω => (integral_norm_rpow_tiltConditioningGaussianProjection_le t p hp β (U ω)).1) hm
  rw [hCp]
  exact (setIntegral_le_integral hiL (Filter.Eventually.of_forall fun ω => by dsimp [L, D]; have hn := eulerTiltStatistic_nonneg r (U ω); positivity)).trans hfull


/-- The actual discarded Gaussian projection retains exponential tail decay
and genuine Lp membership, without a Gaussian-vector norm bound. -/
theorem tiltConditioning_gaussianProjection_tail_memLp_bound (t p c K R : ℝ)
    (hp : 2 ≤ p) (hc : 0 < c) (hR : 0 ≤ R) (hsmall : t ^ 2 * p ^ 2 ≤ c / 8)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K) :
    MemLp (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      ⟪g, U ω⟫ * tiltConditioningLikelihoodWeight t β g (U ω) ∂μ)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ∫ ω in (tiltConditioningSet r U R)ᶜ,
      ⟪g, U ω⟫ * tiltConditioningLikelihoodWeight t β g (U ω) ∂μ)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (Real.sqrt (2 * p) * momentFactor (p / 2) (c / 4) ^ (1 / p) *
        Real.exp (K - c * R ^ 2 / 2 + 2 * t ^ 4 * p * ‖β‖ ^ 2 / c)) := by
  let A := (tiltConditioningSet r U R)ᶜ
  let F := fun z : EuclideanSpace ℝ ι × Ω => ⟪z.1, U z.2⟫ * tiltConditioningLikelihoodWeight t β z.1 (U z.2)
  let C := Real.sqrt (2 * p) * momentFactor (p / 2) (c / 4) ^ (1 / p)
  let B := 2 * t ^ 4 * p ^ 2 * ‖β‖ ^ 2 / c
  have hp0 : 0 < p := by linarith
  have hα : 0 ≤ 1 - 1 / p := by rw [sub_nonneg]; exact (div_le_one hp0).2 (by linarith)
  have hαhalf : 1 / 2 ≤ 1 - 1 / p := by
    have h := (div_le_iff₀ hp0).2 (show 1 ≤ 1 / 2 * p by linarith)
    linarith
  have hM : 0 ≤ momentFactor (p / 2) (c / 4) := momentFactor_nonneg (by positivity) (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmF : Measurable F := by dsimp [F]; unfold tiltConditioningLikelihoodWeight gaussianExponential; fun_prop
  have hj := tiltConditioning_gaussianProjection_joint_memLp_bound t p c K hp hc hsmall β r U hU A hexp hK
  have hiU := integrable_tiltConditioning_signal r U hU c hc hexp
  have hs (g : EuclideanSpace ℝ ι) : Integrable (fun ω => F (g, ω)) (μ.restrict A) := by
    have h := (integrable_tiltConditioningLikelihood_signal_section t β g U hU hiU).const_inner (𝕜 := ℝ) g
    simp only [inner_smul_right] at h
    simpa only [IntegrableOn, F, mul_comm] using h.integrableOn (s := A)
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
