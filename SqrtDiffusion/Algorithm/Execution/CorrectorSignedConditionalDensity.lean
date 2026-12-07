import SqrtDiffusion.Simulation.DriftSignedSeries
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import SqrtDiffusion.Algorithm.Execution.CorrectorWeakSolution
import SqrtDiffusion.Channel.GaussianAverageCompactTest
import SqrtDiffusion.Simulation.DriftForwardOperator
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import SqrtDiffusion.Channel.GaussianDensity
import SqrtDiffusion.Diffusion.BrownianLabelledMarginal
import SqrtDiffusion.Diffusion.BrownianTiltedWeakGenerator
import Mathlib.MeasureTheory.Function.FactorsThrough
import SqrtDiffusion.Channel.GaussianAverageCompactTest
import SqrtDiffusion.Diffusion.BrownianTiltedHeatAverage
import SqrtDiffusion.Channel.CompactTestGaussian
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import SqrtDiffusion.Channel.GaussianAverageCompactTest
import SqrtDiffusion.Diffusion.BrownianTiltedWeakGenerator
import Mathlib.Probability.Kernel.CondDistrib

/-! Source-only development of bounded original-initial-history weighted tests.
No conditional label independence is assumed. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K L : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "X" => brownianCompensatedPath hab Theta hTheta hK hbound lambda
local notation "Y" => (fun (t : Icc a b) (ω : H × VectorPath a b ι) => sigma • brownianValue t ω)

/-- Exact raw-history factorization with a global bounded representative. -/
theorem bounded_history_weight_factor {s : Icc a b}
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) :
    ∃ v : H × VectorPath a s.val ι → ℝ, Measurable v ∧ (∀ p, ‖v p‖ ≤ L) ∧
      (∀ ω, v (prefixObservation s ω) = w ω) := by
  obtain ⟨v,hv,he⟩ := hw.exists_eq_measurable_comp
  refine ⟨fun p => max (-L) (min L (v p)), measurable_const.max (measurable_const.min hv), ?_, ?_⟩
  · intro p
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro ω
    have h := abs_le.mp (hb ω)
    have hew : v (prefixObservation s ω) = w ω := by rw [he]; rfl
    change max (-L) (min L (v (prefixObservation s ω))) = w ω
    rw [hew,min_eq_right h.2,max_eq_right h.1]

theorem weighted_tilted_gradient_compensated {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {s t : Icc a b} (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) :
    Integrable (fun ω => w ω * fderiv ℝ f (Y s ω) (X ω t-X ω s)) Q ∧
      (∫ ω, w ω * fderiv ℝ f (Y s ω) (X ω t-X ω s) ∂Q) = 0 := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  obtain ⟨v,hv,hvB,hvE⟩ := bounded_history_weight_factor hab w hw hL hb
  let F := fun p : H × VectorPath a s.val ι => v p • fderiv ℝ f (sigma • p.2 ⟨s.val,s.2.1,le_rfl⟩)
  have hF : Measurable F := hv.smul ((Channel.continuous_compactTest_fderiv hf).measurable.comp
    (((ContinuousMap.measurable_eval _).comp measurable_snd).const_smul sigma))
  have hB (p : H × VectorPath a s.val ι) : ‖F p‖ ≤ L*C1 := by
    dsimp only [F]
    rw [norm_smul]
    exact mul_le_mul (hvB p) (b1 _) (norm_nonneg _) hL
  have h := brownianCompensatedPath_prefix_linearMap hab μ Theta hTheta hK hbound lambda hst F hF hB
  have hval (ω : H × VectorPath a b ι) : (prefixObservation s ω).2 ⟨s.val,s.2.1,le_rfl⟩ = brownianValue s ω := rfl
  simpa only [F,smul_apply,smul_eq_mul,hvE,hval] using h

theorem weighted_tilted_hessian_compensated {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {s t : Icc a b} (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) :
    Integrable (fun ω => w ω * fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s)) Q ∧
      (∫ ω, w ω * fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s) ∂Q) =
        (t.val-s.val)*(∫ ω, w ω * Channel.compactTestLaplacian f (Y s ω) ∂Q) := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  obtain ⟨v,hv,hvB,hvE⟩ := bounded_history_weight_factor hab w hw hL hb
  let F := fun p : H × VectorPath a s.val ι => v p • fderiv ℝ (fderiv ℝ f) (sigma • p.2 ⟨s.val,s.2.1,le_rfl⟩)
  have hF : Measurable F := hv.smul ((Channel.continuous_compactTest_hessian hf).measurable.comp
    (((ContinuousMap.measurable_eval _).comp measurable_snd).const_smul sigma))
  have hB (p : H × VectorPath a s.val ι) : ‖F p‖ ≤ L*C2 := by
    dsimp only [F]
    apply (ContinuousLinearMap.opNorm_smul_le (v p) _).trans
    exact mul_le_mul (hvB p) (b2 _) (ContinuousLinearMap.opNorm_nonneg _) hL
  have h := brownianCompensatedPath_prefix_bilinearMap hab μ Theta hTheta hK hbound lambda hst F hF hB
  have hval (ω : H × VectorPath a b ι) : (prefixObservation s ω).2 ⟨s.val,s.2.1,le_rfl⟩ = brownianValue s ω := rfl
  simpa only [F,smul_apply,smul_eq_mul,hvE,← Finset.mul_sum,Channel.compactTest_hessian_trace,hval] using h
theorem integral_weighted_tiltedGeneratorCell {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {s t : Icc a b} (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) :
    (∫ ω, w ω * f (Y t ω) ∂Q)-(∫ ω, w ω * f (Y s ω) ∂Q) =
      (∫ ω, w ω * fderiv ℝ f (Y s ω) ((sigma*lambda) •
        (∫ u in s.val..t.val, ProgressiveAverage.intervalZero Theta u ω)) ∂Q) +
      (sigma^2/2)*(t.val-s.val)*(∫ ω, w ω * Channel.compactTestLaplacian f (Y s ω) ∂Q) +
      (∫ ω, w ω * tiltedGeneratorCellError hab Theta hTheta hK hbound lambda sigma f s t ω ∂Q) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hwm : Measurable w := hw.mono ((brownianHistoryFiltration hab).le s) le_rfl
  have hbAE : ∀ᵐ ω ∂Q, ‖w ω‖ ≤ L := Eventually.of_forall hb
  have hi (u : Icc a b) : Integrable (fun ω => w ω * f (Y u ω)) Q :=
    (Channel.integrable_compactTest_comp hf hc
      (((ContinuousMap.measurable_eval u).comp measurable_snd).const_smul sigma)).bdd_mul hwm.aestronglyMeasurable hbAE
  have hA := (integrable_tiltedGeneratorDriftCell hab μ Theta hTheta hK hbound lambda sigma hf hc hst).bdd_mul hwm.aestronglyMeasurable hbAE
  have hB := weighted_tilted_gradient_compensated hab μ Theta hTheta hK hbound lambda sigma hf hc hst w hw hL hb
  have hH := weighted_tilted_hessian_compensated hab μ Theta hTheta hK hbound lambda sigma hf hc hst w hw hL hb
  have hR := (integrable_tiltedGeneratorCellError hab μ Theta hTheta hK hbound lambda sigma hf hc hst).bdd_mul hwm.aestronglyMeasurable hbAE
  have he (ω : H × VectorPath a b ι) : w ω * f (Y t ω)-w ω * f (Y s ω) =
      w ω * fderiv ℝ f (Y s ω) ((sigma*lambda) • (∫ u in s.val..t.val, ProgressiveAverage.intervalZero Theta u ω)) +
      sigma*(w ω * fderiv ℝ f (Y s ω) (X ω t-X ω s)) +
      (sigma^2/2)*(w ω * fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s)) +
      w ω * tiltedGeneratorCellError hab Theta hTheta hK hbound lambda sigma f s t ω := by
    rw [← mul_sub,tiltedGeneratorCell_identity hab Theta hTheta hK hbound lambda sigma f]
    ring
  rw [← integral_sub (hi t) (hi s),integral_congr_ae (Eventually.of_forall he)]
  have hAB : Integrable (fun ω => w ω * fderiv ℝ f (Y s ω) ((sigma*lambda) •
      (∫ u in s.val..t.val, ProgressiveAverage.intervalZero Theta u ω)) +
      sigma*(w ω * fderiv ℝ f (Y s ω) (X ω t-X ω s))) Q := hA.add (hB.1.const_mul sigma)
  have hABH : Integrable (fun ω => w ω * fderiv ℝ f (Y s ω) ((sigma*lambda) •
      (∫ u in s.val..t.val, ProgressiveAverage.intervalZero Theta u ω)) +
      sigma*(w ω * fderiv ℝ f (Y s ω) (X ω t-X ω s)) +
      (sigma^2/2)*(w ω * fderiv ℝ (fderiv ℝ f) (Y s ω) (X ω t-X ω s) (X ω t-X ω s))) Q :=
    hAB.add (hH.1.const_mul (sigma^2/2))
  rw [integral_add hABH hR,
    integral_add hAB (hH.1.const_mul (sigma^2/2)),
    integral_add hA (hB.1.const_mul sigma),integral_const_mul,integral_const_mul,hB.2,hH.2]
  ring


theorem tendsto_integral_weighted_tiltedGeneratorMeshError {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) :
    Tendsto (fun n => ∫ ω, w ω * tiltedGeneratorMeshError hab Theta hTheta hK hbound lambda sigma f s t hst n ω ∂Q)
      atTop (𝓝 0) := by
  have hsig : 0 ≤ sigma^2/2 := by positivity
  have herror (n : ℕ) (ω : H × VectorPath a b ι) :
      ‖tiltedGeneratorMeshError hab Theta hTheta hK hbound lambda sigma f s t hst n ω‖ ≤
        (sigma^2/2)*tiltedDyadicHessianCorrectionNorm hab Theta hTheta hK hbound lambda f Y s t hst n ω +
        scaledBrownianDyadicTaylorNorm f sigma Y s t hst n ω := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ k : Fin (2^n), ((sigma^2/2)*|tiltedHessianCellCorrection hab Theta hTheta hK hbound lambda f Y
          (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω| +
          |Channel.compactTestTaylorRemainder f (Y (dyadicMeshTime s t hst n k.castSucc) ω)
            (sigma • brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω)|) := by
        apply Finset.sum_le_sum
        intro k _
        have he := abs_add_le ((sigma^2/2)*tiltedHessianCellCorrection hab Theta hTheta hK hbound lambda f Y
            (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω)
            (Channel.compactTestTaylorRemainder f (Y (dyadicMeshTime s t hst n k.castSucc) ω)
              (sigma • brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω))
        rw [abs_mul,abs_of_nonneg hsig] at he
        exact he
      _ = _ := by simp only [tiltedDyadicHessianCorrectionNorm,scaledBrownianDyadicTaylorNorm,Finset.sum_add_distrib,Finset.mul_sum]
  have hYm (u : Icc a b) : Measurable (Y u) :=
    ((ContinuousMap.measurable_eval u).comp measurable_snd).const_smul sigma
  have hiH (n : ℕ) := integrable_tiltedDyadicHessianCorrectionNorm hab μ Theta hTheta hK hbound lambda hf hc Y hYm s t hst n
  have hiR (n : ℕ) := integrable_scaledBrownianDyadicTaylorNorm hab μ Theta hTheta hK hbound lambda sigma hf hc Y hYm s t hst n
  have hi (n : ℕ) := (integrable_tiltedGeneratorMeshError hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst n).bdd_mul hw.aestronglyMeasurable (Eventually.of_forall hb)
  have hu (n : ℕ) : ‖∫ ω, w ω * tiltedGeneratorMeshError hab Theta hTheta hK hbound lambda sigma f s t hst n ω ∂Q‖ ≤
      L*((sigma^2/2)*(∫ ω, tiltedDyadicHessianCorrectionNorm hab Theta hTheta hK hbound lambda f Y s t hst n ω ∂Q) +
      (∫ ω, scaledBrownianDyadicTaylorNorm f sigma Y s t hst n ω ∂Q)) := by
    apply (norm_integral_le_integral_norm _).trans
    have he := integral_mono (hi n).norm
      ((((hiH n).const_mul (sigma^2/2)).add (hiR n)).const_mul L) (fun ω => by
        rw [norm_mul]
        exact mul_le_mul (hb ω) (herror n ω) (norm_nonneg _) hL)
    simp only [Pi.add_apply] at he
    rwa [integral_const_mul,integral_add ((hiH n).const_mul (sigma^2/2)) (hiR n),integral_const_mul] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) hu
  have hH := tendsto_integral_tiltedDyadicHessianCorrectionNorm hab μ Theta hTheta hK hbound lambda hf hc Y hYm s t hst
  have hR := tendsto_integral_scaledBrownianDyadicTaylorNorm hab μ Theta hTheta hK hbound lambda sigma hf hc Y hYm s t hst
  simpa only [mul_zero,zero_add] using ((hH.const_mul (sigma^2/2)).add hR).const_mul L

theorem tendsto_integral_weighted_tiltedDyadicGradientDrift {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) :
    Tendsto (fun n => ∫ ω, w ω * tiltedDyadicGradientDrift Theta lambda sigma f s t hst n ω ∂Q)
      atTop (𝓝 (∫ ω, w ω * (∫ u in s.val..t.val,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω)) ∂Q)) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  apply tendsto_integral_of_dominated_convergence (fun _ => L*(C₁*(|sigma*lambda| *K*(t.val-s.val))))
  · intro n
    exact ((integrable_tiltedDyadicGradientDrift hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst n).bdd_mul
      hw.aestronglyMeasurable (Eventually.of_forall hb)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun ω => by
      rw [norm_mul]
      apply mul_le_mul (hb ω) _ (norm_nonneg _) hL
      rw [tiltedDyadicGradientDrift_eq_operator hab]
      apply (dyadicLeftOperatorIntegral_norm_le_of_intervalIntegrable
        (intervalIntegrable_brownianTiltedDriftOnTime hab Theta hTheta hK hbound lambda sigma _ _ ω)
        hst n (fun _ _ => b₁ _)).trans
      apply mul_le_mul_of_nonneg_left _ h₁
      have he := intervalIntegral.integral_mono_on hst
        (intervalIntegrable_brownianTiltedDriftOnTime hab Theta hTheta hK hbound lambda sigma _ _ ω).norm
        intervalIntegrable_const (fun u _ => brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma u ω)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using he
  · exact Eventually.of_forall fun ω => by
      simp_rw [tiltedDyadicGradientDrift_eq_operator hab]
      exact (tendsto_dyadicLeftOperatorIntegral_of_intervalIntegrable
        ((Channel.continuous_compactTest_fderiv hf).comp (continuous_brownianScaledExtendedValue hab sigma ω))
        (intervalIntegrable_brownianTiltedDriftOnTime hab Theta hTheta hK hbound lambda sigma _ _ ω) hst).const_mul (w ω)

theorem continuous_integral_weighted_tilted_laplacian {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) :
    Continuous (fun u : ℝ => ∫ ω, w ω * Channel.compactTestLaplacian f
      (brownianScaledExtendedValue hab sigma u ω) ∂Q) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  apply continuous_of_dominated (bound := fun _ : H × VectorPath a b ι => L*((Fintype.card ι:ℝ)*C₂))
  · intro u
    exact (hw.mul ((Channel.continuous_compactTestLaplacian hf).measurable.comp
      (measurable_brownianScaledExtendedValue_fixed hab sigma u))).aestronglyMeasurable
  · intro u
    exact Eventually.of_forall fun ω => by
      rw [norm_mul]
      exact mul_le_mul (hb ω) ((Channel.compactTestLaplacian_norm_le f _).trans
        (mul_le_mul_of_nonneg_left (b₂ _) (Nat.cast_nonneg _))) (norm_nonneg _) hL
  · exact integrable_const _
  · exact Eventually.of_forall fun ω => continuous_const.mul ((Channel.continuous_compactTestLaplacian hf).comp
      (continuous_brownianScaledExtendedValue hab sigma ω))

private theorem weighted_sum_fin_sub_eq {N : ℕ} (g : Fin (N+1) → ℝ) :
    ∑ k : Fin N, (g k.succ-g k.castSucc) = g (Fin.last N)-g 0 := by
  have h1 := Fin.sum_univ_succ g
  have h2 := Fin.sum_univ_castSucc g
  rw [Finset.sum_sub_distrib]
  linarith

/-- The weight is fixed at the original raw history at s, and is never resampled. -/
theorem integral_weighted_tiltedGeneratorMesh {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) (n : ℕ) :
    (∫ ω, w ω * f (Y t ω) ∂Q)-(∫ ω, w ω * f (Y s ω) ∂Q) =
      (∫ ω, w ω * tiltedDyadicGradientDrift Theta lambda sigma f s t hst n ω ∂Q) +
      (sigma^2/2)*dyadicLeftRiemannSum (fun u => ∫ ω, w ω * Channel.compactTestLaplacian f
        (brownianScaledExtendedValue hab sigma u ω) ∂Q) s.val t.val n +
      (∫ ω, w ω * tiltedGeneratorMeshError hab Theta hTheta hK hbound lambda sigma f s t hst n ω ∂Q) := by
  have hwm : Measurable w := hw.mono ((brownianHistoryFiltration hab).le s) le_rfl
  have hbAE : ∀ᵐ ω ∂Q, ‖w ω‖ ≤ L := Eventually.of_forall hb
  let q := dyadicMeshTime s t hst n
  have hq0 : q 0=s := by ext; simp [q,dyadicMeshTime]
  have hqN : q (Fin.last (2^n))=t := by ext; simp [q,dyadicMeshTime]
  have hq (k : Fin (2^n)) : s ≤ q k.castSucc := by
    rw [← hq0]
    exact monotone_dyadicMeshPoint hst n (Nat.zero_le _)
  have hcell (k : Fin (2^n)) := integral_weighted_tiltedGeneratorCell hab μ Theta hTheta hK hbound lambda sigma hf hc
    (s := q k.castSucc) (t := q k.succ) (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))
    w (hw.mono ((brownianHistoryFiltration hab).mono (hq k)) le_rfl) hL hb
  have hsum := congrArg (fun F : Fin (2^n) → ℝ => ∑ k, F k) (funext hcell)
  have htel := weighted_sum_fin_sub_eq (fun k => ∫ ω, w ω * f (Y (q k) ω) ∂Q)
  rw [hq0,hqN] at htel
  have hA (k : Fin (2^n)) := (integrable_tiltedGeneratorDriftCell hab μ Theta hTheta hK hbound lambda sigma hf hc
    (s := q k.castSucc) (t := q k.succ) (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))).bdd_mul hwm.aestronglyMeasurable hbAE
  have hE (k : Fin (2^n)) := (integrable_tiltedGeneratorCellError hab μ Theta hTheta hK hbound lambda sigma hf hc
    (s := q k.castSucc) (t := q k.succ) (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))).bdd_mul hwm.aestronglyMeasurable hbAE
  have hR : dyadicLeftRiemannSum (fun u => ∫ ω, w ω * Channel.compactTestLaplacian f
      (brownianScaledExtendedValue hab sigma u ω) ∂Q) s.val t.val n =
      dyadicMeshWidth s.val t.val n * ∑ k : Fin (2^n), ∫ ω, w ω * Channel.compactTestLaplacian f (Y (q k.castSucc) ω) ∂Q := by
    unfold dyadicLeftRiemannSum
    rw [← Fin.sum_univ_eq_sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      exact congrArg (fun x => w ω * Channel.compactTestLaplacian f x)
        (brownianScaledExtendedValue_of_mem hab sigma (q k.castSucc) ω)
  rw [hR]
  simp only [tiltedDyadicGradientDrift,tiltedGeneratorMeshError,Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => hA k),integral_finsetSum _ (fun k _ => hE k)]
  simp only [Finset.sum_add_distrib] at hsum
  dsimp only [q,dyadicMeshTime] at hsum
  simp only [Fin.val_succ,Fin.val_castSucc,dyadicMeshPoint_succ_sub,← Finset.mul_sum] at hsum
  simpa only [q,dyadicMeshTime,Fin.val_succ,Fin.val_castSucc,mul_assoc,← Finset.mul_sum] using htel.symm.trans hsum

/-- Bounded raw-history weighted generator under the actual tilted law. The
literal drift integral remains inside expectation; no conditional law is assumed. -/
theorem brownianEndpointTiltedMeasure_weighted_weak_generator_split {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) :
    (∫ ω, w ω * f (Y t ω) ∂Q)-(∫ ω, w ω * f (Y s ω) ∂Q) =
      (∫ ω, w ω * (∫ u in s.val..t.val, fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
        (brownianTiltedDriftOnTime Theta sigma lambda u ω)) ∂Q) +
      (sigma^2/2)*(∫ u in s.val..t.val, ∫ ω, w ω * Channel.compactTestLaplacian f
        (brownianScaledExtendedValue hab sigma u ω) ∂Q) := by
  have hwm : Measurable w := hw.mono ((brownianHistoryFiltration hab).le s) le_rfl
  have hD := tendsto_integral_weighted_tiltedDyadicGradientDrift hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst w hwm hL hb
  have hC := continuous_integral_weighted_tilted_laplacian hab μ Theta hTheta hK hbound lambda sigma hf hc w hwm hL hb
  have hE := tendsto_integral_weighted_tiltedGeneratorMeshError hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst w hwm hL hb
  have he := (hD.add ((tendsto_dyadicLeftRiemannSum hC hst).const_mul (sigma^2/2))).add hE
  simp only [add_zero] at he
  have hconst := he.congr' (Eventually.of_forall (fun n =>
    (integral_weighted_tiltedGeneratorMesh hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst w hw hL hb n).symm))
  exact tendsto_nhds_unique tendsto_const_nhds hconst

end SqrtDiffusion.Diffusion





/-! Development source: strict no-output checks only; not independently reviewed.
This is the deterministic time-cell
increment needed for the bounded actual-Q Duhamel telescope. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- FTC reaches zero variance using only the positive-time derivative. -/
theorem heatCompactTest_sub_eq_integral_laplacian {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : E)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    heatCompactTest f s x - heatCompactTest f r x =
      ∫ u in r..s, ∫ g : E,
        compactTestLaplacian f (x + Real.sqrt (2*u) • g) ∂stdGaussian E := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs
    (continuous_heatCompactTest hf hc x).continuousOn
  · intro u hu
    exact hasDerivAt_heatCompactTest hf hc (lt_of_le_of_lt hr hu.1) x
  · exact (continuous_heatCompactTest_laplacian hf hc x).intervalIntegrable _ _

/-- The exact heat-parameter part of each space/time cell, including its final
zero-variance endpoint and the zero diffusion coefficient. -/
theorem heatCompactTest_remaining_time_increment {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : E)
    {c s t T : ℝ} (hc0 : 0 ≤ c) (hst : s ≤ t) (htT : t ≤ T) :
    heatCompactTest f (c*(T-t)) x - heatCompactTest f (c*(T-s)) x =
      ∫ u in s..t, -c * (∫ g : E,
        compactTestLaplacian f (x + Real.sqrt (2*(c*(T-u))) • g) ∂stdGaussian E) := by
  rcases hc0.eq_or_lt with hzero | hpos
  · subst c
    simp
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
  · exact ((continuous_heatCompactTest hf hc x).comp (by fun_prop)).continuousOn
  · intro u hu
    have hr : 0 < c*(T-u) := mul_pos hpos (sub_pos.mpr (lt_of_lt_of_le hu.2 htT))
    have h := (hasDerivAt_heatCompactTest hf hc hr x).comp u
      (((hasDerivAt_id u).const_sub T).const_mul c)
    simpa only [Function.comp_def, id_eq, mul_neg, mul_one, neg_mul, mul_comm] using h
  · exact (((continuous_heatCompactTest_laplacian hf hc x).comp
      (by fun_prop : Continuous (fun u : ℝ => c*(T-u)))).const_mul (-c)).intervalIntegrable _ _
end SqrtDiffusion.Channel

namespace SqrtDiffusion.Diffusion
open Filter Brownian
open scoped ENNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)

/-- The time-parameter increment at an arbitrary measurable state under the
actual tilted probability law. No moments of the state are required. -/
theorem integral_tilted_heat_time_increment {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (X : H × VectorPath a b ι → EuclideanSpace ℝ ι) (hX : Measurable X)
    {c s t T : ℝ} (hc0 : 0 ≤ c) (hst : s ≤ t) (htT : t ≤ T) :
    (∫ ω, Channel.heatCompactTest f (c*(T-t)) (X ω) ∂Q) -
      (∫ ω, Channel.heatCompactTest f (c*(T-s)) (X ω) ∂Q) =
      ∫ u in s..t, ∫ ω, -c * (∫ g,
        Channel.compactTestLaplacian f (X ω+Real.sqrt (2*(c*(T-u))) • g) ∂G) ∂Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  let F := fun (u : ℝ) (ω : H × VectorPath a b ι) => -c * (∫ g,
    Channel.compactTestLaplacian f (X ω+Real.sqrt (2*(c*(T-u))) • g) ∂G)
  have hl (z : EuclideanSpace ℝ ι) : ‖Channel.compactTestLaplacian f z‖ ≤ (Fintype.card ι:ℝ)*C2 :=
    (Channel.compactTestLaplacian_norm_le f z).trans (mul_le_mul_of_nonneg_left (b2 z) (Nat.cast_nonneg _))
  have hm : Measurable (Function.uncurry F) := by
    have hstate : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
        X p.1.2+Real.sqrt (2*(c*(T-p.1.1))) • p.2) := by
      exact (hX.comp measurable_fst.snd).add
        ((Real.continuous_sqrt.measurable.comp
          ((measurable_const.mul (measurable_const.mul (measurable_const.sub measurable_fst.fst))))).smul measurable_snd)
    exact (((Channel.continuous_compactTestLaplacian hf).measurable.comp hstate).stronglyMeasurable.integral_prod_right'.measurable).const_mul (-c)
  have hb (u : ℝ) (ω : H × VectorPath a b ι) : ‖F u ω‖ ≤ c*((Fintype.card ι:ℝ)*C2) := by
    have hi : ‖∫ g, Channel.compactTestLaplacian f (X ω+Real.sqrt (2*(c*(T-u))) • g) ∂G‖ ≤ (Fintype.card ι:ℝ)*C2 :=
      by simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := G) (Eventually.of_forall (fun g => hl (X ω+Real.sqrt (2*(c*(T-u))) • g))))
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_nonneg hc0]
    rw [Real.norm_eq_abs] at hi
    exact mul_le_mul_of_nonneg_left hi hc0
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Icc s t)).prod Q) :=
    (integrable_const _).mono' hm.aestronglyMeasurable (Eventually.of_forall (fun p => hb p.1 p.2))
  have he (u : ℝ) : Integrable (fun ω => Channel.heatCompactTest f (c*(T-u)) (X ω)) Q := by
    have hmj : Measurable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
        f (X p.1+Real.sqrt (2*(c*(T-u))) • p.2)) :=
      hf.continuous.measurable.comp ((hX.comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt (2*(c*(T-u)))) ))
    have hj : Integrable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
        f (X p.1+Real.sqrt (2*(c*(T-u))) • p.2)) ((Q).prod G) :=
      (integrable_const C0).mono'
        hmj.aestronglyMeasurable
        (Eventually.of_forall (fun p => b0 _))
    exact hj.integral_prod_left
  rw [← integral_sub (he t) (he s)]
  simp_rw [Channel.heatCompactTest_remaining_time_increment hf hc _ hc0 hst htT]
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
  simpa only [F,intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc] using
    (integral_integral_swap hF).symm
/-- Exact time/space cell identity. The first integral freezes only the heat
parameter; the second freezes only the right endpoint state. -/
theorem integral_tilted_heat_cell_identity {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma : ℝ)
    (s t : Icc a b) (hst : s ≤ t) (T : ℝ) (htT : t.val ≤ T) :
    (∫ ω, Channel.heatCompactTest f ((sigma^2/2)*(T-t.val)) (sigma • brownianValue t ω) ∂Q) -
      (∫ ω, Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue s ω) ∂Q) =
      (∫ u in s.val..t.val, ∫ ω, ∫ g,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-s.val))) • g)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω) +
        (sigma^2/2)*Channel.compactTestLaplacian f
          (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-s.val))) • g) ∂G ∂Q) +
      (∫ u in s.val..t.val, ∫ ω, -(sigma^2/2) * (∫ g,
        Channel.compactTestLaplacian f (sigma • brownianValue t ω+Real.sqrt (2*((sigma^2/2)*(T-u))) • g) ∂G) ∂Q) := by
  have htime := integral_tilted_heat_time_increment hab μ Theta hTheta hK hbound lambda hf hc
    (fun ω => sigma • brownianValue t ω)
    (((ContinuousMap.measurable_eval t).comp measurable_snd).const_smul sigma)
    (by positivity : 0 ≤ sigma^2/2) (show s.val ≤ t.val from hst) htT
  have hstate := brownianEndpointTiltedMeasure_gaussian_average_generator hab μ Theta hTheta hK hbound lambda sigma
    ((sigma^2/2)*(T-s.val)) hf hc s t hst
  change (∫ ω, Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue t ω) ∂Q) -
    (∫ ω, Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue s ω) ∂Q) = _ at hstate
  linarith
private theorem exists_consecutive_cell (q : ℕ → ℝ) (u : ℝ) (N : ℕ)
    (hu : u ∈ Ico (q 0) (q N)) : ∃ k < N, u ∈ Ico (q k) (q (k+1)) := by
  induction N with
  | zero => simp at hu
  | succ N ih =>
    by_cases h : u < q N
    · obtain ⟨k,hk,hcell⟩ := ih ⟨hu.1,h⟩
      exact ⟨k,Nat.lt_succ_of_lt hk,hcell⟩
    · exact ⟨N,Nat.lt_succ_self N,le_of_not_gt h,hu.2⟩

/-- Pointwise cell selection is needed only for convergence, not measurability. -/
theorem heatDyadicCell_exists {s t u : ℝ} (hu : u ∈ Ico s t) (n : ℕ) :
    ∃ k : Fin (2^n), u ∈ Ico (dyadicMeshPoint s t n k.val)
      (dyadicMeshPoint s t n (k.val+1)) := by
  have h := exists_consecutive_cell (dyadicMeshPoint s t n) u (2^n)
    (show u ∈ Ico (dyadicMeshPoint s t n 0) (dyadicMeshPoint s t n (2^n)) by simpa using hu)
  obtain ⟨k,hk,hu⟩ := h
  exact ⟨⟨k,hk⟩,hu⟩

/-- Both endpoints of any active cells converge, by mesh width alone. -/
theorem tendsto_heatDyadicCell_endpoints {s t u : ℝ}
    (k : (n : ℕ) → Fin (2^n))
    (hk : ∀ n, u ∈ Ico (dyadicMeshPoint s t n (k n).val)
      (dyadicMeshPoint s t n ((k n).val+1))) :
    Tendsto (fun n => dyadicMeshPoint s t n (k n).val) atTop (𝓝 u) ∧
    Tendsto (fun n => dyadicMeshPoint s t n ((k n).val+1)) atTop (𝓝 u) := by
  have hl : Tendsto (fun n => u-dyadicMeshWidth s t n) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.sub (tendsto_dyadicMeshWidth s t)
  have hh : Tendsto (fun n => dyadicMeshPoint s t n (k n).val) atTop (𝓝 u) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    · intro n
      have hw := dyadicMeshPoint_succ_sub s t n (k n).val
      have hu := (hk n).2
      linarith
    · exact fun n => (hk n).1
  refine ⟨hh, ?_⟩
  have he (n : ℕ) : dyadicMeshPoint s t n ((k n).val+1) =
      dyadicMeshPoint s t n (k n).val + dyadicMeshWidth s t n := by
    linarith [dyadicMeshPoint_succ_sub s t n (k n).val]
  simp_rw [he]
  simpa using hh.add (tendsto_dyadicMeshWidth s t)

def heatDyadicMixedCell (hab : a ≤ b)
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (lambda sigma : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (T l v u : ℝ)
    (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-l))) • g)
    (brownianTiltedDriftOnTime Theta sigma lambda u ω) +
  (sigma^2/2)*Channel.compactTestLaplacian f
    (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-l))) • g) -
  (sigma^2/2)*Channel.compactTestLaplacian f
    (brownianScaledExtendedValue hab sigma v ω+Real.sqrt (2*((sigma^2/2)*(T-u))) • g)

def heatDyadicMixedSum (hab : a ≤ b)
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (lambda sigma : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (T s t : ℝ) (n : ℕ)
    (u : ℝ) (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) : ℝ :=
  ∑ k : Fin (2^n), if u ∈ Ico (dyadicMeshPoint s t n k.val) (dyadicMeshPoint s t n (k.val+1)) then
    heatDyadicMixedCell hab Theta lambda sigma f T (dyadicMeshPoint s t n k.val)
      (dyadicMeshPoint s t n (k.val+1)) u ω g else 0

private theorem heatDyadicCell_unique {s t u : ℝ} (hst : s ≤ t) {n : ℕ}
    {j k : Fin (2^n)}
    (hj : u ∈ Ico (dyadicMeshPoint s t n j.val) (dyadicMeshPoint s t n (j.val+1)))
    (hk : u ∈ Ico (dyadicMeshPoint s t n k.val) (dyadicMeshPoint s t n (k.val+1))) : j = k := by
  apply Fin.ext
  rcases lt_trichotomy j.val k.val with h | h | h
  · have hm := monotone_dyadicMeshPoint hst n (Nat.succ_le_of_lt h)
    linarith [hj.2,hk.1]
  · exact h
  · have hm := monotone_dyadicMeshPoint hst n (Nat.succ_le_of_lt h)
    linarith [hk.2,hj.1]

omit [MeasurableSpace H] in
theorem heatDyadicMixedSum_eq_cell (sigma : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (T s t u : ℝ) (hst : s ≤ t) (n : ℕ) (j : Fin (2^n))
    (hj : u ∈ Ico (dyadicMeshPoint s t n j.val) (dyadicMeshPoint s t n (j.val+1)))
    (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) :
    heatDyadicMixedSum hab Theta lambda sigma f T s t n u ω g =
      heatDyadicMixedCell hab Theta lambda sigma f T (dyadicMeshPoint s t n j.val)
        (dyadicMeshPoint s t n (j.val+1)) u ω g := by
  classical
  unfold heatDyadicMixedSum
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro k _ hkj
    have hk : u ∉ Ico (dyadicMeshPoint s t n k.val) (dyadicMeshPoint s t n (k.val+1)) :=
      fun hk => hkj (heatDyadicCell_unique hst hk hj)
    simp [hk]
  · simp

omit [MeasurableSpace H] in
theorem tendsto_heatDyadicMixedSum {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (sigma T s t u : ℝ) (hst : s ≤ t) (hu : u ∈ Ico s t)
    (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) :
    Tendsto (fun n => heatDyadicMixedSum hab Theta lambda sigma f T s t n u ω g) atTop
      (𝓝 (fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-u))) • g)
        (brownianTiltedDriftOnTime Theta sigma lambda u ω))) := by
  choose k hk using fun n => heatDyadicCell_exists hu n
  have hends := tendsto_heatDyadicCell_endpoints k hk
  have he (n : ℕ) := heatDyadicMixedSum_eq_cell hab Theta lambda sigma f T s t u hst n (k n) (hk n) ω g
  simp_rw [he]
  have hcont : Continuous (fun p : ℝ × ℝ => heatDyadicMixedCell hab Theta lambda sigma f T p.1 p.2 u ω g) := by
    have hd := Channel.continuous_compactTest_fderiv hf
    have hl := Channel.continuous_compactTestLaplacian hf
    have hy := continuous_brownianScaledExtendedValue hab sigma ω
    unfold heatDyadicMixedCell
    fun_prop
  have h := hcont.continuousAt.tendsto.comp (hends.1.prodMk_nhds hends.2)
  simpa only [heatDyadicMixedCell,add_sub_cancel_right, Function.comp_def] using h

include hTheta in
theorem measurable_heatDyadicMixedCell {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (sigma T l v : ℝ) :
    Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
      heatDyadicMixedCell hab Theta lambda sigma f T l v p.1.1 p.1.2 p.2) := by
  have hleft : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
      brownianScaledExtendedValue hab sigma p.1.1 p.1.2+Real.sqrt (2*((sigma^2/2)*(T-l))) • p.2) :=
    ((measurable_brownianScaledExtendedValue hab sigma).comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt (2*((sigma^2/2)*(T-l)))))
  have hright : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
      brownianScaledExtendedValue hab sigma v p.1.2+Real.sqrt (2*((sigma^2/2)*(T-p.1.1))) • p.2) :=
    ((measurable_brownianScaledExtendedValue_fixed hab sigma v).comp measurable_fst.snd).add
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.mul
        (measurable_const.sub measurable_fst.fst)))).smul measurable_snd)
  have hd : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι => brownianTiltedDriftOnTime Theta sigma lambda p.1.1 p.1.2) :=
    (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp measurable_fst
  have he : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι => p.1 p.2) := by fun_prop
  exact ((he.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hleft).prodMk hd)).add
    (((Channel.continuous_compactTestLaplacian hf).measurable.comp hleft).const_mul (sigma^2/2))).sub
    (((Channel.continuous_compactTestLaplacian hf).measurable.comp hright).const_mul (sigma^2/2))

include hTheta in
theorem measurable_heatDyadicMixedSum {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (sigma T s t : ℝ) (n : ℕ) :
    Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
      heatDyadicMixedSum hab Theta lambda sigma f T s t n p.1.1 p.1.2 p.2) := by
  unfold heatDyadicMixedSum
  apply Finset.measurable_sum
  intro k _
  exact Measurable.ite (measurableSet_Ico.preimage measurable_fst.fst)
    (measurable_heatDyadicMixedCell hab Theta hTheta lambda hf sigma T _ _) measurable_const

omit [MeasurableSpace H] in
include hK hbound in
theorem heatDyadicMixedCell_norm_le {f : EuclideanSpace ℝ ι → ℝ}
    {C1 C2 : ℝ} (h1 : 0 ≤ C1)
    (b1 : ∀ z, ‖fderiv ℝ f z‖ ≤ C1) (b2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C2)
    (sigma T l v u : ℝ) (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) :
    ‖heatDyadicMixedCell hab Theta lambda sigma f T l v u ω g‖ ≤
      C1*(|sigma*lambda| * K)+2*(sigma^2/2)*((Fintype.card ι:ℝ)*C2) := by
  let z := brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-l))) • g
  let w := brownianScaledExtendedValue hab sigma v ω+Real.sqrt (2*((sigma^2/2)*(T-u))) • g
  have hg := (ContinuousLinearMap.le_opNorm (fderiv ℝ f z) (brownianTiltedDriftOnTime Theta sigma lambda u ω)).trans
    (mul_le_mul (b1 z) (brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma u ω) (norm_nonneg _) h1)
  have hl (x : EuclideanSpace ℝ ι) := (Channel.compactTestLaplacian_norm_le f x).trans
    (mul_le_mul_of_nonneg_left (b2 x) (Nat.cast_nonneg _))
  have hnorm := (norm_sub_le (fderiv ℝ f z (brownianTiltedDriftOnTime Theta sigma lambda u ω)+(sigma^2/2)*Channel.compactTestLaplacian f z)
    ((sigma^2/2)*Channel.compactTestLaplacian f w)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  have hp : 0 ≤ sigma^2/2 := by positivity
  simp only [norm_mul,Real.norm_of_nonneg hp] at hnorm
  change ‖fderiv ℝ f z (brownianTiltedDriftOnTime Theta sigma lambda u ω)+(sigma^2/2)*Channel.compactTestLaplacian f z-
    (sigma^2/2)*Channel.compactTestLaplacian f w‖ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (hl z) hp, mul_le_mul_of_nonneg_left (hl w) hp]

omit [MeasurableSpace H] in
include hK hbound in
theorem heatDyadicMixedSum_norm_le {f : EuclideanSpace ℝ ι → ℝ}
    {C1 C2 : ℝ} (h1 : 0 ≤ C1) (h2 : 0 ≤ C2)
    (b1 : ∀ z, ‖fderiv ℝ f z‖ ≤ C1) (b2 : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C2)
    (sigma T s t : ℝ) (hst : s ≤ t) (n : ℕ) (u : ℝ)
    (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) :
    ‖heatDyadicMixedSum hab Theta lambda sigma f T s t n u ω g‖ ≤
      C1*(|sigma*lambda| * K)+2*(sigma^2/2)*((Fintype.card ι:ℝ)*C2) := by
  classical
  by_cases h : ∃ j : Fin (2^n), u ∈ Ico (dyadicMeshPoint s t n j.val) (dyadicMeshPoint s t n (j.val+1))
  · obtain ⟨j,hj⟩ := h
    rw [heatDyadicMixedSum_eq_cell hab Theta lambda sigma f T s t u hst n j hj ω g]
    exact heatDyadicMixedCell_norm_le hab Theta hK hbound lambda h1 b1 b2 sigma T _ _ u ω g
  · have hz : heatDyadicMixedSum hab Theta lambda sigma f T s t n u ω g = 0 := by
      simp only [heatDyadicMixedSum]
      apply Finset.sum_eq_zero
      intro k _
      simp [show u ∉ Ico (dyadicMeshPoint s t n k.val) (dyadicMeshPoint s t n (k.val+1)) from fun hk => h ⟨k,hk⟩]
    rw [hz,norm_zero]
    positivity

/-- Genuine dominated convergence of the literal mixed cell sums on the
unchanged time × actual-Q × Gaussian product measure. -/
theorem tendsto_integral_heatDyadicMixedSum {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma T s t : ℝ) (hst : s ≤ t) :
    Tendsto (fun n => ∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
      heatDyadicMixedSum hab Theta lambda sigma f T s t n p.1.1 p.1.2 p.2
        ∂((volume.restrict (Icc s t)).prod Q).prod G) atTop
      (𝓝 (∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma p.1.1 p.1.2+
          Real.sqrt (2*((sigma^2/2)*(T-p.1.1))) • p.2)
          (brownianTiltedDriftOnTime Theta sigma lambda p.1.1 p.1.2)
            ∂((volume.restrict (Icc s t)).prod Q).prod G)) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  apply tendsto_integral_of_dominated_convergence
    (fun _ => C1*(|sigma*lambda| * K)+2*(sigma^2/2)*((Fintype.card ι:ℝ)*C2))
  · intro n
    exact (measurable_heatDyadicMixedSum hab Theta hTheta lambda hf sigma T s t n).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall (fun p => heatDyadicMixedSum_norm_le hab Theta hK hbound lambda
      h1 h2 b1 b2 sigma T s t hst n p.1.1 p.1.2 p.2)
  · have hu : ∀ᵐ u ∂volume.restrict (Icc s t), u ∈ Ico s t := by
      rw [← restrict_Ico_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ico
    have hu1 : ∀ᵐ p : ℝ × (H × VectorPath a b ι) ∂(volume.restrict (Icc s t)).prod Q,
        p.1 ∈ Ico s t := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ico.preimage measurable_fst)]
      filter_upwards [hu] with u hu
      exact Eventually.of_forall (fun _ => hu)
    have hu2 : ∀ᵐ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι
        ∂((volume.restrict (Icc s t)).prod Q).prod G, p.1.1 ∈ Ico s t := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ico.preimage measurable_fst.fst)]
      filter_upwards [hu1] with p hp
      exact Eventually.of_forall (fun _ => hp)
    filter_upwards [hu2] with p hp
    exact tendsto_heatDyadicMixedSum hab Theta lambda hf sigma T s t p.1.1 hst hp p.1.2 p.2

/-- Exact conversion of the measurable mixed indicators to their literal
cell integrals. Endpoints carry no artificial atom. -/
theorem integral_heatDyadicMixedSum_eq_sum {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma T s t : ℝ) (hst : s ≤ t) (n : ℕ) :
    (∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
      heatDyadicMixedSum hab Theta lambda sigma f T s t n p.1.1 p.1.2 p.2
        ∂((volume.restrict (Icc s t)).prod Q).prod G) =
      ∑ k : Fin (2^n), ∫ u in (dyadicMeshPoint s t n k.val)..(dyadicMeshPoint s t n (k.val+1)),
        ∫ ω, ∫ g, heatDyadicMixedCell hab Theta lambda sigma f T (dyadicMeshPoint s t n k.val)
          (dyadicMeshPoint s t n (k.val+1)) u ω g ∂G ∂Q := by
  classical
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  let M := ((volume.restrict (Icc s t)).prod Q).prod G
  let A := fun (k : Fin (2^n)) (p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι) =>
    heatDyadicMixedCell hab Theta lambda sigma f T (dyadicMeshPoint s t n k.val)
      (dyadicMeshPoint s t n (k.val+1)) p.1.1 p.1.2 p.2
  let cell := fun k : Fin (2^n) => Ico (dyadicMeshPoint s t n k.val) (dyadicMeshPoint s t n (k.val+1))
  have hA (k : Fin (2^n)) : Integrable (A k) M :=
    (integrable_const _).mono'
      (measurable_heatDyadicMixedCell hab Theta hTheta lambda hf sigma T _ _).aestronglyMeasurable
      (Eventually.of_forall (fun p => heatDyadicMixedCell_norm_le hab Theta hK hbound lambda h1 b1 b2 sigma T _ _ p.1.1 p.1.2 p.2))
  have hi (k : Fin (2^n)) : Integrable (fun p => if p.1.1 ∈ cell k then A k p else 0) M :=
    by
      apply ((hA k).indicator ((show MeasurableSet (cell k) from measurableSet_Ico).preimage measurable_fst.fst)).congr
      exact Eventually.of_forall (fun p => by by_cases hp : p.1.1 ∈ cell k <;> simp [hp])
  change (∫ p, ∑ k : Fin (2^n), if p.1.1 ∈ cell k then A k p else 0 ∂M) = _
  rw [integral_finsetSum _ (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_prod _ (hi k)]
  have hout : Integrable (fun p : ℝ × (H × VectorPath a b ι) =>
      ∫ g, if p.1 ∈ cell k then A k (p,g) else 0 ∂G) ((volume.restrict (Icc s t)).prod Q) := (hi k).integral_prod_left
  rw [integral_prod _ hout]
  have he (u : ℝ) : (∫ ω, ∫ g, if u ∈ cell k then A k ((u,ω),g) else 0 ∂G ∂Q) =
      (cell k).indicator (fun u => ∫ ω, ∫ g, A k ((u,ω),g) ∂G ∂Q) u := by
    by_cases hu : u ∈ cell k <;> simp [hu]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ico]
  have hsub : cell k ⊆ Icc s t := by
    intro u hu
    exact ⟨(dyadicMeshPoint_mem hst n k.val (by omega)).1.trans hu.1,
      hu.2.le.trans (dyadicMeshPoint_mem hst n (k.val+1) (by omega)).2⟩
  rw [Measure.restrict_restrict_of_subset hsub, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))]

theorem integral_heatDyadicMixedCell_eq_increment {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma : ℝ)
    (s t : Icc a b) (hst : s ≤ t) (T : ℝ) (htT : t.val ≤ T) :
    (∫ u in s.val..t.val, ∫ ω, ∫ g,
      heatDyadicMixedCell hab Theta lambda sigma f T s.val t.val u ω g ∂G ∂Q) =
    (∫ ω, Channel.heatCompactTest f ((sigma^2/2)*(T-t.val)) (sigma • brownianValue t ω) ∂Q) -
      (∫ ω, Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue s ω) ∂Q) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  let M := ((volume.restrict (Icc s.val t.val)).prod Q).prod G
  let A := fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
    heatDyadicMixedCell hab Theta lambda sigma f T s.val t.val p.1.1 p.1.2 p.2
  let R := fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
    (sigma^2/2)*Channel.compactTestLaplacian f
      (sigma • brownianValue t p.1.2+Real.sqrt (2*((sigma^2/2)*(T-p.1.1))) • p.2)
  have hA : Integrable A M := (integrable_const _).mono'
    (measurable_heatDyadicMixedCell hab Theta hTheta lambda hf sigma T _ _).aestronglyMeasurable
    (Eventually.of_forall (fun p => heatDyadicMixedCell_norm_le hab Theta hK hbound lambda h1 b1 b2 sigma T _ _ p.1.1 p.1.2 p.2))
  have hmR : Measurable R := by
    have hz : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
        sigma • brownianValue t p.1.2+Real.sqrt (2*((sigma^2/2)*(T-p.1.1))) • p.2) :=
      ((((ContinuousMap.measurable_eval t).comp measurable_fst.snd.snd).const_smul sigma)).add
        ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.mul
          (measurable_const.sub measurable_fst.fst)))).smul measurable_snd)
    exact ((Channel.continuous_compactTestLaplacian hf).measurable.comp hz).const_mul _
  have hR : Integrable R M := by
    apply (integrable_const ((sigma^2/2)*((Fintype.card ι:ℝ)*C2))).mono' hmR.aestronglyMeasurable
    exact Eventually.of_forall (fun p => by
      dsimp [R]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ sigma^2/2)]
      exact mul_le_mul_of_nonneg_left
        ((Channel.compactTestLaplacian_norm_le f _).trans
          (mul_le_mul_of_nonneg_left (b2 _) (Nat.cast_nonneg _))) (by positivity))
  have hsplit : (∫ p, A p ∂M) = (∫ p, A p+R p ∂M) - ∫ p, R p ∂M := by
    rw [integral_add hA hR]
    ring
  have hprod (F : ((ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι) → ℝ)
      (hi : Integrable F M) : (∫ p, F p ∂M) =
        ∫ u in s.val..t.val, ∫ ω, ∫ g, F ((u,ω),g) ∂G ∂Q := by
    rw [integral_prod _ hi]
    have hout : Integrable (fun p : ℝ × (H × VectorPath a b ι) => ∫ g, F (p,g) ∂G)
        ((volume.restrict (Icc s.val t.val)).prod Q) := hi.integral_prod_left
    rw [integral_prod _ hout, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
  rw [hprod A hA,hprod (fun p => A p+R p) (hA.add hR),hprod R hR] at hsplit
  have he (u : ℝ) (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) :
      A ((u,ω),g)+R ((u,ω),g) =
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-s.val))) • g)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω) +
        (sigma^2/2)*Channel.compactTestLaplacian f
          (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-s.val))) • g) := by
    simp only [A,R,heatDyadicMixedCell,brownianScaledExtendedValue_of_mem]
    ring
  simp_rw [he] at hsplit
  have hcell := integral_tilted_heat_cell_identity hab μ Theta hTheta hK hbound lambda hf hc sigma s t hst T htT
  simp only [R,integral_const_mul] at hsplit
  simp only [neg_mul,integral_neg,intervalIntegral.integral_neg,integral_const_mul] at hcell
  dsimp only [A] at hsplit
  linarith

private theorem heat_sum_fin_sub {N : ℕ} (F : Fin (N+1) → ℝ) :
    ∑ k : Fin N, (F k.succ-F k.castSucc) = F (Fin.last N)-F 0 := by
  have h1 := Fin.sum_univ_succ F
  have h2 := Fin.sum_univ_castSucc F
  rw [Finset.sum_sub_distrib]
  linarith

theorem integral_heatDyadicMixedSum_telescope {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma : ℝ)
    (s t : Icc a b) (hst : s ≤ t) (T : ℝ) (htT : t.val ≤ T) (n : ℕ) :
    (∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
      heatDyadicMixedSum hab Theta lambda sigma f T s.val t.val n p.1.1 p.1.2 p.2
        ∂((volume.restrict (Icc s.val t.val)).prod Q).prod G) =
    (∫ ω, Channel.heatCompactTest f ((sigma^2/2)*(T-t.val)) (sigma • brownianValue t ω) ∂Q) -
      (∫ ω, Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue s ω) ∂Q) := by
  rw [integral_heatDyadicMixedSum_eq_sum hab μ Theta hTheta hK hbound lambda hf hc sigma T s.val t.val hst n]
  let q := dyadicMeshTime s t hst n
  have hq0 : q 0 = s := Subtype.ext (by simp [q,dyadicMeshTime])
  have hqN : q (Fin.last (2^n)) = t := Subtype.ext (by simp [q,dyadicMeshTime])
  have he (k : Fin (2^n)) := integral_heatDyadicMixedCell_eq_increment hab μ Theta hTheta hK hbound lambda hf hc sigma
    (q k.castSucc) (q k.succ) (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val)) T
    ((dyadicMeshPoint_mem hst n (k.val+1) (by omega)).2.trans htT)
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => he k)
  have htel := heat_sum_fin_sub (fun k => ∫ ω,
    Channel.heatCompactTest f ((sigma^2/2)*(T-(q k).val)) (sigma • brownianValue (q k) ω) ∂Q)
  rw [hq0,hqN] at htel
  exact hsum.trans htel

/-- Bounded actual-Q Duhamel identity for a genuine compact C2 terminal test.
The right side is the literal time × Q × Gaussian drift integral. -/
theorem brownianEndpointTiltedMeasure_duhamel_product {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma : ℝ)
    (s t : Icc a b) (hst : s ≤ t) :
    (∫ ω, f (sigma • brownianValue t ω) ∂Q) -
      (∫ ω, Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω) ∂Q) =
      ∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma p.1.1 p.1.2+
          Real.sqrt (2*((sigma^2/2)*(t.val-p.1.1))) • p.2)
          (brownianTiltedDriftOnTime Theta sigma lambda p.1.1 p.1.2)
            ∂((volume.restrict (Icc s.val t.val)).prod Q).prod G := by
  have h := tendsto_integral_heatDyadicMixedSum hab μ Theta hTheta hK hbound lambda hf hc sigma t.val s.val t.val hst
  simp_rw [integral_heatDyadicMixedSum_telescope hab μ Theta hTheta hK hbound lambda hf hc sigma s t hst t.val le_rfl] at h
  simpa only [sub_self,mul_zero,Channel.heatCompactTest_zero] using
    (tendsto_nhds_unique tendsto_const_nhds h)

end SqrtDiffusion.Diffusion


/-! Source-only continuation. Check after the two frozen reviewed source packets.
No conditional independence or new stochastic process is assumed. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K L : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "Y" => brownianScaledExtendedValue hab sigma
local notation "D" => brownianTiltedDriftOnTime Theta sigma lambda

 theorem brownianEndpointTiltedMeasure_weighted_weak_generator {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hb : ∀ ω, ‖w ω‖ ≤ L) :
    (∫ ω, w ω * f (sigma • brownianValue t ω) ∂Q) -
      (∫ ω, w ω * f (sigma • brownianValue s ω) ∂Q) =
      ∫ u in s.val..t.val, ∫ ω, w ω *
        (fderiv ℝ f (Y u ω) (D u ω) + (sigma^2/2)*Channel.compactTestLaplacian f (Y u ω)) ∂Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hwm : Measurable w := hw.mono ((brownianHistoryFiltration hab).le s) le_rfl
  have hbAE : ∀ᵐ ω ∂Q, ‖w ω‖ ≤ L := Eventually.of_forall hb
  have hJ : Integrable (fun p : ℝ × (H × VectorPath a b ι) => w p.2 * fderiv ℝ f (Y p.1 p.2) (D p.1 p.2))
      ((volume.restrict (Icc s.val t.val)).prod Q) := (integrable_tiltedTimeGradientDrift hab μ Theta hTheta hK hbound lambda sigma hf hc s.val t.val).bdd_mul
    (hwm.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall (fun p => hb p.2))
  have hswap : (∫ ω, w ω * (∫ u in s.val..t.val, fderiv ℝ f (Y u ω) (D u ω)) ∂Q) =
      ∫ u in s.val..t.val, ∫ ω, w ω * fderiv ℝ f (Y u ω) (D u ω) ∂Q := by
    simp_rw [← intervalIntegral.integral_const_mul]
    have he := (integral_integral_swap (f := fun u ω => w ω * fderiv ℝ f (Y u ω) (D u ω)) hJ).symm
    simpa only [intervalIntegral.integral_of_le hst,integral_Icc_eq_integral_Ioc] using he
  rw [brownianEndpointTiltedMeasure_weighted_weak_generator_split hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst w hw hL hb,hswap]
  have hGi (u : ℝ) := (integrable_tiltedGradientDrift_fixed hab μ Theta hTheta hK hbound lambda sigma hf hc u).bdd_mul hwm.aestronglyMeasurable hbAE
  have hLi (u : ℝ) := (integrable_tiltedLaplacian_fixed hab μ Theta hTheta hK hbound lambda sigma hf hc u).bdd_mul hwm.aestronglyMeasurable hbAE
  have hGt : IntervalIntegrable (fun u => ∫ ω, w ω * fderiv ℝ f (Y u ω) (D u ω) ∂Q) volume s.val t.val := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
    exact hJ.integral_prod_left
  have hLt : IntervalIntegrable (fun u => ∫ ω, w ω * Channel.compactTestLaplacian f (Y u ω) ∂Q) volume s.val t.val :=
    (continuous_integral_weighted_tilted_laplacian hab μ Theta hTheta hK hbound lambda sigma hf hc w hwm hL hb).intervalIntegrable s.val t.val
  have hp (u : ℝ) (ω : H × VectorPath a b ι) :
      w ω * (fderiv ℝ f (Y u ω) (D u ω)+(sigma^2/2)*Channel.compactTestLaplacian f (Y u ω)) =
      w ω * fderiv ℝ f (Y u ω) (D u ω)+(sigma^2/2)*(w ω * Channel.compactTestLaplacian f (Y u ω)) := by ring
  simp_rw [hp,integral_add (hGi _) ((hLi _).const_mul (sigma^2/2)),integral_const_mul]
  rw [intervalIntegral.integral_add hGt (hLt.const_mul (sigma^2/2)),intervalIntegral.integral_const_mul]
private theorem weighted_integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ ω, ‖f ω‖ ≤ C) : Integrable f P :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

private theorem weighted_laplacian_translate (f : EuclideanSpace ℝ ι → ℝ) (c x : EuclideanSpace ℝ ι) :
    Channel.compactTestLaplacian (fun z => f (z+c)) x = Channel.compactTestLaplacian f (x+c) := by
  have hd : fderiv ℝ (fun z => f (z+c)) = fun z => fderiv ℝ f (z+c) := funext (fun z => fderiv_comp_add_right c)
  simp only [← Channel.compactTest_hessian_trace,hd,fderiv_comp_add_right]

theorem brownianEndpointTiltedMeasure_weighted_gaussian_average_generator {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (r : ℝ) (s t : Icc a b) (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hweight : ∀ ω, ‖w ω‖ ≤ L) :
    (∫ ω, ∫ g, w ω * f (sigma • brownianValue t ω+Real.sqrt (2*r) • g) ∂G ∂Q) -
      (∫ ω, ∫ g, w ω * f (sigma • brownianValue s ω+Real.sqrt (2*r) • g) ∂G ∂Q) =
      ∫ u in s.val..t.val, ∫ ω, ∫ g,
        w ω * (fderiv ℝ f (Y u ω+Real.sqrt (2*r) • g) (D u ω) +
        (sigma^2/2)*Channel.compactTestLaplacian f (Y u ω+Real.sqrt (2*r) • g)) ∂G ∂Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hwm : Measurable w := hw.mono ((brownianHistoryFiltration hab).le s) le_rfl
  let T := volume.restrict (Icc s.val t.val)
  let F := fun (p : ℝ × (H × VectorPath a b ι)) (g : EuclideanSpace ℝ ι) =>
    w p.2 * (fderiv ℝ f (Y p.1 p.2+Real.sqrt (2*r) • g) (D p.1 p.2) +
      (sigma^2/2)*Channel.compactTestLaplacian f (Y p.1 p.2+Real.sqrt (2*r) • g))
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hz : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
      Y p.1.1 p.1.2+Real.sqrt (2*r) • p.2) :=
    ((measurable_brownianScaledExtendedValue hab sigma).comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt (2*r)))
  have hd : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι => D p.1.1 p.1.2) :=
    (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp measurable_fst
  have hm : Measurable (Function.uncurry F) := by
    have he : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι => p.1 p.2) := by fun_prop
    apply (hwm.comp measurable_fst.snd).mul
    exact (he.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hz).prodMk hd)).add
      (((Channel.continuous_compactTestLaplacian hf).measurable.comp hz).const_mul (sigma^2/2))
  let M := C1*(|sigma*lambda| *K)+(sigma^2/2)*(Fintype.card ι:ℝ)*C2
  have hb (p : ℝ × (H × VectorPath a b ι)) (g : EuclideanSpace ℝ ι) : ‖F p g‖ ≤ L*M := by
    have hg := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (Y p.1 p.2+Real.sqrt (2*r) • g)) (D p.1 p.2)).trans
      (mul_le_mul (b1 _) (brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma p.1 p.2) (norm_nonneg _) h1)
    have hl := (Channel.compactTestLaplacian_norm_le f (Y p.1 p.2+Real.sqrt (2*r) • g)).trans (mul_le_mul_of_nonneg_left (b2 _) (Nat.cast_nonneg _))
    dsimp only [F]
    rw [norm_mul]
    apply mul_le_mul (hweight p.2) _ (norm_nonneg _) hL
    apply (norm_add_le _ _).trans
    dsimp [M]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ sigma^2/2)]
    rw [Real.norm_eq_abs] at hg hl
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ sigma^2/2)]
  have hi : Integrable (Function.uncurry F) ((T.prod Q).prod G) := weighted_integrable_bounded hm (fun p => hb p.1 p.2)
  have hiF (g : EuclideanSpace ℝ ι) : Integrable (fun p => F p g) (T.prod Q) :=
    weighted_integrable_bounded hm.of_uncurry_right (fun p => hb p g)
  have hiEndpoint (u : Icc a b) : Integrable
      (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι => w p.1 * f (sigma • brownianValue u p.1+Real.sqrt (2*r) • p.2)) ((Q).prod G) :=
    weighted_integrable_bounded ((hwm.comp measurable_fst).mul (hf.continuous.measurable.comp
      ((((ContinuousMap.measurable_eval u).comp measurable_fst.snd).const_smul sigma).add (measurable_snd.const_smul (Real.sqrt (2*r))))))
      (fun p => by rw [norm_mul]; exact mul_le_mul (hweight p.1) (b0 _) (norm_nonneg _) hL)
  have he (g : EuclideanSpace ℝ ι) :
      (∫ ω, w ω * f (sigma • brownianValue t ω+Real.sqrt (2*r) • g) ∂Q) -
      (∫ ω, w ω * f (sigma • brownianValue s ω+Real.sqrt (2*r) • g) ∂Q) =
      ∫ p, F p g ∂T.prod Q := by
    have htest : ContDiff ℝ 2 (fun z => f (z+Real.sqrt (2*r) • g)) := hf.comp (contDiff_id.add contDiff_const)
    have hcompact : HasCompactSupport (fun z => f (z+Real.sqrt (2*r) • g)) := hc.comp_homeomorph (Homeomorph.addRight (Real.sqrt (2*r) • g))
    have hs := brownianEndpointTiltedMeasure_weighted_weak_generator hab μ Theta hTheta hK hbound lambda sigma
      htest hcompact s t hst w hw hL hweight
    simp only [fderiv_comp_add_right,weighted_laplacian_translate] at hs
    rw [integral_prod _ (hiF g)]
    simpa only [F,T,intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc] using hs
  conv_lhs =>
    lhs
    rw [integral_integral_swap (hiEndpoint t)]
  conv_lhs =>
    rhs
    rw [integral_integral_swap (hiEndpoint s)]
  rw [← integral_sub (hiEndpoint t).integral_prod_right (hiEndpoint s).integral_prod_right]
  simp_rw [he]
  rw [← integral_integral_swap hi]
  have houter : Integrable (fun p : ℝ × (H × VectorPath a b ι) => ∫ g, F p g ∂G) (T.prod Q) := hi.integral_prod_left
  rw [integral_prod _ houter]
  simp only [T,intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc,F]


theorem integral_weighted_tilted_heat_time_increment {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (X : H × VectorPath a b ι → EuclideanSpace ℝ ι) (hX : Measurable X)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable w)
    (_hL : 0 ≤ L) (hweight : ∀ ω, ‖w ω‖ ≤ L)
    {c s t T : ℝ} (hc0 : 0 ≤ c) (hst : s ≤ t) (htT : t ≤ T) :
    (∫ ω, w ω * Channel.heatCompactTest f (c*(T-t)) (X ω) ∂Q) -
      (∫ ω, w ω * Channel.heatCompactTest f (c*(T-s)) (X ω) ∂Q) =
      ∫ u in s..t, ∫ ω, w ω * (-c * (∫ g,
        Channel.compactTestLaplacian f (X ω+Real.sqrt (2*(c*(T-u))) • g) ∂G)) ∂Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  let F := fun (u : ℝ) (ω : H × VectorPath a b ι) => -c * (∫ g,
    Channel.compactTestLaplacian f (X ω+Real.sqrt (2*(c*(T-u))) • g) ∂G)
  have hl (z : EuclideanSpace ℝ ι) : ‖Channel.compactTestLaplacian f z‖ ≤ (Fintype.card ι:ℝ)*C2 :=
    (Channel.compactTestLaplacian_norm_le f z).trans (mul_le_mul_of_nonneg_left (b2 z) (Nat.cast_nonneg _))
  have hm : Measurable (Function.uncurry F) := by
    have hstate : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
        X p.1.2+Real.sqrt (2*(c*(T-p.1.1))) • p.2) := by
      exact (hX.comp measurable_fst.snd).add
        ((Real.continuous_sqrt.measurable.comp
          ((measurable_const.mul (measurable_const.mul (measurable_const.sub measurable_fst.fst))))).smul measurable_snd)
    exact (((Channel.continuous_compactTestLaplacian hf).measurable.comp hstate).stronglyMeasurable.integral_prod_right'.measurable).const_mul (-c)
  have hb (u : ℝ) (ω : H × VectorPath a b ι) : ‖F u ω‖ ≤ c*((Fintype.card ι:ℝ)*C2) := by
    have hi : ‖∫ g, Channel.compactTestLaplacian f (X ω+Real.sqrt (2*(c*(T-u))) • g) ∂G‖ ≤ (Fintype.card ι:ℝ)*C2 :=
      by simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := G) (Eventually.of_forall (fun g => hl (X ω+Real.sqrt (2*(c*(T-u))) • g))))
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_nonneg hc0]
    rw [Real.norm_eq_abs] at hi
    exact mul_le_mul_of_nonneg_left hi hc0
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Icc s t)).prod Q) :=
    (integrable_const _).mono' hm.aestronglyMeasurable (Eventually.of_forall (fun p => hb p.1 p.2))
  have he (u : ℝ) : Integrable (fun ω => Channel.heatCompactTest f (c*(T-u)) (X ω)) Q := by
    have hmj : Measurable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
        f (X p.1+Real.sqrt (2*(c*(T-u))) • p.2)) :=
      hf.continuous.measurable.comp ((hX.comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt (2*(c*(T-u)))) ))
    have hj : Integrable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
        f (X p.1+Real.sqrt (2*(c*(T-u))) • p.2)) ((Q).prod G) :=
      (integrable_const C0).mono'
        hmj.aestronglyMeasurable
        (Eventually.of_forall (fun p => b0 _))
    exact hj.integral_prod_left
  have hFw : Integrable (fun p : ℝ × (H × VectorPath a b ι) => w p.2 * F p.1 p.2)
      ((volume.restrict (Icc s t)).prod Q) := hF.bdd_mul
        (hw.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall (fun p => hweight p.2))
  have hew (u : ℝ) := (he u).bdd_mul hw.aestronglyMeasurable (Eventually.of_forall hweight)
  rw [← integral_sub (hew t) (hew s)]
  simp_rw [← mul_sub]
  simp_rw [Channel.heatCompactTest_remaining_time_increment hf hc _ hc0 hst htT]
  simp_rw [← intervalIntegral.integral_const_mul]
  have hswap := (integral_integral_swap (f := fun u ω => w ω * F u ω) hFw).symm
  simpa only [F,intervalIntegral.integral_of_le hst,← integral_Icc_eq_integral_Ioc] using hswap
theorem integral_weighted_tilted_heat_cell_identity {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma : ℝ)
    (s t : Icc a b) (hst : s ≤ t) (T : ℝ) (htT : t.val ≤ T)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hweight : ∀ ω, ‖w ω‖ ≤ L) :
    (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(T-t.val)) (sigma • brownianValue t ω) ∂Q) -
      (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue s ω) ∂Q) =
      (∫ u in s.val..t.val, ∫ ω, ∫ g,
        w ω * (fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-s.val))) • g)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω) +
        (sigma^2/2)*Channel.compactTestLaplacian f
          (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-s.val))) • g)) ∂G ∂Q) +
      (∫ u in s.val..t.val, ∫ ω, w ω * (-(sigma^2/2) * (∫ g,
        Channel.compactTestLaplacian f (sigma • brownianValue t ω+Real.sqrt (2*((sigma^2/2)*(T-u))) • g) ∂G)) ∂Q) := by
  have htime := integral_weighted_tilted_heat_time_increment hab μ Theta hTheta hK hbound lambda hf hc
    (fun ω => sigma • brownianValue t ω)
    (((ContinuousMap.measurable_eval t).comp measurable_snd).const_smul sigma)
    w (hw.mono ((brownianHistoryFiltration hab).le s) le_rfl) hL hweight
    (by positivity : 0 ≤ sigma^2/2) (show s.val ≤ t.val from hst) htT
  have hstate := brownianEndpointTiltedMeasure_weighted_gaussian_average_generator hab μ Theta hTheta hK hbound lambda sigma
    hf hc ((sigma^2/2)*(T-s.val)) s t hst w hw hL hweight
  simp_rw [integral_const_mul] at hstate
  change (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue t ω) ∂Q) -
    (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue s ω) ∂Q) = _ at hstate
  simp_rw [integral_const_mul]
  linarith
theorem tendsto_integral_weighted_heatDyadicMixedSum {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma T s t : ℝ) (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable w)
    (hL : 0 ≤ L) (hweight : ∀ ω, ‖w ω‖ ≤ L) :
    Tendsto (fun n => ∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
      w p.1.2 * heatDyadicMixedSum hab Theta lambda sigma f T s t n p.1.1 p.1.2 p.2
        ∂((volume.restrict (Icc s t)).prod Q).prod G) atTop
      (𝓝 (∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
        w p.1.2 * fderiv ℝ f (brownianScaledExtendedValue hab sigma p.1.1 p.1.2+
          Real.sqrt (2*((sigma^2/2)*(T-p.1.1))) • p.2)
          (brownianTiltedDriftOnTime Theta sigma lambda p.1.1 p.1.2)
            ∂((volume.restrict (Icc s t)).prod Q).prod G)) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  apply tendsto_integral_of_dominated_convergence
    (fun _ => L*(C1*(|sigma*lambda| * K)+2*(sigma^2/2)*((Fintype.card ι:ℝ)*C2)))
  · intro n
    exact ((hw.comp measurable_fst.snd).mul (measurable_heatDyadicMixedSum hab Theta hTheta lambda hf sigma T s t n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall (fun p => by
      rw [norm_mul]
      exact mul_le_mul (hweight p.1.2) (heatDyadicMixedSum_norm_le hab Theta hK hbound lambda
        h1 h2 b1 b2 sigma T s t hst n p.1.1 p.1.2 p.2) (norm_nonneg _) hL)
  · have hu : ∀ᵐ u ∂volume.restrict (Icc s t), u ∈ Ico s t := by
      rw [← restrict_Ico_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ico
    have hu1 : ∀ᵐ p : ℝ × (H × VectorPath a b ι) ∂(volume.restrict (Icc s t)).prod Q,
        p.1 ∈ Ico s t := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ico.preimage measurable_fst)]
      filter_upwards [hu] with u hu
      exact Eventually.of_forall (fun _ => hu)
    have hu2 : ∀ᵐ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι
        ∂((volume.restrict (Icc s t)).prod Q).prod G, p.1.1 ∈ Ico s t := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ico.preimage measurable_fst.fst)]
      filter_upwards [hu1] with p hp
      exact Eventually.of_forall (fun _ => hp)
    filter_upwards [hu2] with p hp
    exact (tendsto_heatDyadicMixedSum hab Theta lambda hf sigma T s t p.1.1 hst hp p.1.2 p.2).const_mul (w p.1.2)

end SqrtDiffusion.Diffusion




/-! Source-only continuation. Check after the two frozen reviewed source packets.
No conditional independence or new stochastic process is assumed. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K L : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "Y" => brownianScaledExtendedValue hab sigma
local notation "D" => brownianTiltedDriftOnTime Theta sigma lambda

theorem integral_weighted_heatDyadicMixedSum_eq_sum {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma T s t : ℝ) (hst : s ≤ t) (n : ℕ)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable w)
    (hL : 0 ≤ L) (hweight : ∀ ω, ‖w ω‖ ≤ L) :
    (∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
      w p.1.2 * heatDyadicMixedSum hab Theta lambda sigma f T s t n p.1.1 p.1.2 p.2
        ∂((volume.restrict (Icc s t)).prod Q).prod G) =
      ∑ k : Fin (2^n), ∫ u in (dyadicMeshPoint s t n k.val)..(dyadicMeshPoint s t n (k.val+1)),
        ∫ ω, ∫ g, w ω * heatDyadicMixedCell hab Theta lambda sigma f T (dyadicMeshPoint s t n k.val)
          (dyadicMeshPoint s t n (k.val+1)) u ω g ∂G ∂Q := by
  classical
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  let M := ((volume.restrict (Icc s t)).prod Q).prod G
  let A := fun (k : Fin (2^n)) (p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι) =>
    w p.1.2 * heatDyadicMixedCell hab Theta lambda sigma f T (dyadicMeshPoint s t n k.val)
      (dyadicMeshPoint s t n (k.val+1)) p.1.1 p.1.2 p.2
  let cell := fun k : Fin (2^n) => Ico (dyadicMeshPoint s t n k.val) (dyadicMeshPoint s t n (k.val+1))
  have hA (k : Fin (2^n)) : Integrable (A k) M :=
    weighted_integrable_bounded ((hw.comp measurable_fst.snd).mul
      (measurable_heatDyadicMixedCell hab Theta hTheta lambda hf sigma T _ _)) (fun p => by
        rw [norm_mul]
        exact mul_le_mul (hweight p.1.2) (heatDyadicMixedCell_norm_le hab Theta hK hbound lambda h1 b1 b2 sigma T _ _ p.1.1 p.1.2 p.2) (norm_nonneg _) hL)
  have hi (k : Fin (2^n)) : Integrable (fun p => if p.1.1 ∈ cell k then A k p else 0) M :=
    by
      apply ((hA k).indicator ((show MeasurableSet (cell k) from measurableSet_Ico).preimage measurable_fst.fst)).congr
      exact Eventually.of_forall (fun p => by by_cases hp : p.1.1 ∈ cell k <;> simp [hp])
  simp only [heatDyadicMixedSum,Finset.mul_sum,mul_ite,mul_zero]
  change (∫ p, ∑ k : Fin (2^n), if p.1.1 ∈ cell k then A k p else 0 ∂M) = _
  rw [integral_finsetSum _ (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_prod _ (hi k)]
  have hout : Integrable (fun p : ℝ × (H × VectorPath a b ι) =>
      ∫ g, if p.1 ∈ cell k then A k (p,g) else 0 ∂G) ((volume.restrict (Icc s t)).prod Q) := (hi k).integral_prod_left
  rw [integral_prod _ hout]
  have he (u : ℝ) : (∫ ω, ∫ g, if u ∈ cell k then A k ((u,ω),g) else 0 ∂G ∂Q) =
      (cell k).indicator (fun u => ∫ ω, ∫ g, A k ((u,ω),g) ∂G ∂Q) u := by
    by_cases hu : u ∈ cell k <;> simp [hu]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ico]
  have hsub : cell k ⊆ Icc s t := by
    intro u hu
    exact ⟨(dyadicMeshPoint_mem hst n k.val (by omega)).1.trans hu.1,
      hu.2.le.trans (dyadicMeshPoint_mem hst n (k.val+1) (by omega)).2⟩
  rw [Measure.restrict_restrict_of_subset hsub, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))]

theorem integral_weighted_heatDyadicMixedCell_eq_increment {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma : ℝ)
    (s t : Icc a b) (hst : s ≤ t) (T : ℝ) (htT : t.val ≤ T)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hweight : ∀ ω, ‖w ω‖ ≤ L) :
    (∫ u in s.val..t.val, ∫ ω, ∫ g,
      w ω * heatDyadicMixedCell hab Theta lambda sigma f T s.val t.val u ω g ∂G ∂Q) =
    (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(T-t.val)) (sigma • brownianValue t ω) ∂Q) -
      (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue s ω) ∂Q) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hwm : Measurable w := hw.mono ((brownianHistoryFiltration hab).le s) le_rfl
  let M := ((volume.restrict (Icc s.val t.val)).prod Q).prod G
  let A := fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
    w p.1.2 * heatDyadicMixedCell hab Theta lambda sigma f T s.val t.val p.1.1 p.1.2 p.2
  let R := fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
    w p.1.2 * ((sigma^2/2)*Channel.compactTestLaplacian f
      (sigma • brownianValue t p.1.2+Real.sqrt (2*((sigma^2/2)*(T-p.1.1))) • p.2))
  have hA : Integrable A M := weighted_integrable_bounded ((hwm.comp measurable_fst.snd).mul
      (measurable_heatDyadicMixedCell hab Theta hTheta lambda hf sigma T _ _)) (fun p => by
        rw [norm_mul]
        exact mul_le_mul (hweight p.1.2) (heatDyadicMixedCell_norm_le hab Theta hK hbound lambda h1 b1 b2 sigma T _ _ p.1.1 p.1.2 p.2) (norm_nonneg _) hL)
  have hmR : Measurable R := by
    have hz : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
        sigma • brownianValue t p.1.2+Real.sqrt (2*((sigma^2/2)*(T-p.1.1))) • p.2) :=
      ((((ContinuousMap.measurable_eval t).comp measurable_fst.snd.snd).const_smul sigma)).add
        ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.mul
          (measurable_const.sub measurable_fst.fst)))).smul measurable_snd)
    exact (hwm.comp measurable_fst.snd).mul (((Channel.continuous_compactTestLaplacian hf).measurable.comp hz).const_mul _)
  have hR : Integrable R M := by
    apply (integrable_const (L*((sigma^2/2)*((Fintype.card ι:ℝ)*C2)))).mono' hmR.aestronglyMeasurable
    exact Eventually.of_forall (fun p => by
      dsimp only [R]
      rw [norm_mul]
      apply mul_le_mul (hweight p.1.2) _ (norm_nonneg _) hL
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ sigma^2/2)]
      exact mul_le_mul_of_nonneg_left
        ((Channel.compactTestLaplacian_norm_le f _).trans
          (mul_le_mul_of_nonneg_left (b2 _) (Nat.cast_nonneg _))) (by positivity))
  have hsplit : (∫ p, A p ∂M) = (∫ p, A p+R p ∂M) - ∫ p, R p ∂M := by
    rw [integral_add hA hR]
    ring
  have hprod (F : ((ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι) → ℝ)
      (hi : Integrable F M) : (∫ p, F p ∂M) =
        ∫ u in s.val..t.val, ∫ ω, ∫ g, F ((u,ω),g) ∂G ∂Q := by
    rw [integral_prod _ hi]
    have hout : Integrable (fun p : ℝ × (H × VectorPath a b ι) => ∫ g, F (p,g) ∂G)
        ((volume.restrict (Icc s.val t.val)).prod Q) := hi.integral_prod_left
    rw [integral_prod _ hout, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
  rw [hprod A hA,hprod (fun p => A p+R p) (hA.add hR),hprod R hR] at hsplit
  have he (u : ℝ) (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) :
      A ((u,ω),g)+R ((u,ω),g) =
        w ω * (fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-s.val))) • g)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω) +
        (sigma^2/2)*Channel.compactTestLaplacian f
          (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(T-s.val))) • g)) := by
    simp only [A,R,heatDyadicMixedCell,brownianScaledExtendedValue_of_mem]
    ring
  simp_rw [he] at hsplit
  have hcell := integral_weighted_tilted_heat_cell_identity hab μ Theta hTheta hK hbound lambda hf hc sigma s t hst T htT w hw hL hweight
  simp only [R,integral_const_mul] at hsplit
  simp only [neg_mul,mul_neg,integral_neg,intervalIntegral.integral_neg,integral_const_mul] at hcell
  dsimp only [A] at hsplit
  linarith


private theorem weighted_heat_sum_fin_sub {N : ℕ} (F : Fin (N+1) → ℝ) :
    ∑ k : Fin N, (F k.succ-F k.castSucc) = F (Fin.last N)-F 0 := by
  have h1 := Fin.sum_univ_succ F
  have h2 := Fin.sum_univ_castSucc F
  rw [Finset.sum_sub_distrib]
  linarith

theorem integral_weighted_heatDyadicMixedSum_telescope {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma : ℝ)
    (s t : Icc a b) (hst : s ≤ t) (T : ℝ) (htT : t.val ≤ T) (n : ℕ)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hweight : ∀ ω, ‖w ω‖ ≤ L) :
    (∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
      w p.1.2 * heatDyadicMixedSum hab Theta lambda sigma f T s.val t.val n p.1.1 p.1.2 p.2
        ∂((volume.restrict (Icc s.val t.val)).prod Q).prod G) =
    (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(T-t.val)) (sigma • brownianValue t ω) ∂Q) -
      (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(T-s.val)) (sigma • brownianValue s ω) ∂Q) := by
  rw [integral_weighted_heatDyadicMixedSum_eq_sum hab μ Theta hTheta hK hbound lambda hf hc sigma T s.val t.val hst n w (hw.mono ((brownianHistoryFiltration hab).le s) le_rfl) hL hweight]
  let q := dyadicMeshTime s t hst n
  have hq0 : q 0 = s := Subtype.ext (by simp [q,dyadicMeshTime])
  have hqN : q (Fin.last (2^n)) = t := Subtype.ext (by simp [q,dyadicMeshTime])
  have hq (k : Fin (2^n)) : s ≤ q k.castSucc := by
    rw [← hq0]
    exact monotone_dyadicMeshPoint hst n (Nat.zero_le _)
  have he (k : Fin (2^n)) := integral_weighted_heatDyadicMixedCell_eq_increment hab μ Theta hTheta hK hbound lambda hf hc sigma
    (q k.castSucc) (q k.succ) (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val)) T
    ((dyadicMeshPoint_mem hst n (k.val+1) (by omega)).2.trans htT)
    w (hw.mono ((brownianHistoryFiltration hab).mono (hq k)) le_rfl) hL hweight
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => he k)
  have htel := weighted_heat_sum_fin_sub (fun k => ∫ ω,
    w ω * Channel.heatCompactTest f ((sigma^2/2)*(T-(q k).val)) (sigma • brownianValue (q k) ω) ∂Q)
  rw [hq0,hqN] at htel
  exact hsum.trans htel

/-- Bounded actual-Q Duhamel identity for a genuine compact C2 terminal test.
The right side is the literal time × Q × Gaussian drift integral. -/
theorem brownianEndpointTiltedMeasure_weighted_duhamel_product {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (sigma : ℝ)
    (s t : Icc a b) (hst : s ≤ t)
    (w : H × VectorPath a b ι → ℝ) (hw : Measurable[brownianHistoryFiltration hab s] w)
    (hL : 0 ≤ L) (hweight : ∀ ω, ‖w ω‖ ≤ L) :
    (∫ ω, w ω * f (sigma • brownianValue t ω) ∂Q) -
      (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω) ∂Q) =
      ∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
        w p.1.2 * fderiv ℝ f (brownianScaledExtendedValue hab sigma p.1.1 p.1.2+
          Real.sqrt (2*((sigma^2/2)*(t.val-p.1.1))) • p.2)
          (brownianTiltedDriftOnTime Theta sigma lambda p.1.1 p.1.2)
            ∂((volume.restrict (Icc s.val t.val)).prod Q).prod G := by
  have h := tendsto_integral_weighted_heatDyadicMixedSum hab μ Theta hTheta hK hbound lambda hf hc sigma t.val s.val t.val hst
    w (hw.mono ((brownianHistoryFiltration hab).le s) le_rfl) hL hweight
  have he (n : ℕ) := integral_weighted_heatDyadicMixedSum_telescope hab μ Theta hTheta hK hbound lambda hf hc sigma s t hst t.val le_rfl n w hw hL hweight
  simp_rw [he] at h
  simpa only [sub_self,mul_zero,Channel.heatCompactTest_zero] using
    (tendsto_nhds_unique tendsto_const_nhds h)

end SqrtDiffusion.Diffusion

/-! Genuine conditional raw-path laws under the actual endpoint tilt.
This development is source-only; exceptional sets depend on the fixed test. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda

 theorem brownianEndpointTiltedMeasure_label_marginal : (Q).map Prod.fst = μ := by
  calc
    (Q).map Prod.fst = (μ.prod (vectorPathLaw hab ι)).map Prod.fst := by
      apply Measure.ext
      intro S hS
      rw [Measure.map_apply measurable_fst hS,Measure.map_apply measurable_fst hS]
      exact brownianEndpointTiltedMeasure_initial hab μ Theta hTheta hK hbound lambda _
        ((measurable_label_at hab ⟨a,le_rfl,hab⟩ id measurable_id) hS)
    _ = μ := by simp

 theorem brownianEndpointTiltedMeasure_rawPath_disintegration :
    let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    μ ⊗ₘ condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) Prod.fst Q = Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have h := compProd_map_condDistrib (μ := Q) measurable_fst.aemeasurable measurable_snd.aemeasurable
  rw [brownianEndpointTiltedMeasure_label_marginal hab μ Theta hTheta hK hbound lambda] at h
  change μ ⊗ₘ condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) Prod.fst Q = (Q).map id at h
  simpa only [Measure.map_id] using h

private theorem actual_conditional_zero_of_label_tests
    (F : H × VectorPath a b ι → ℝ) (hF : Integrable F Q)
    (htest : ∀ S : Set H, MeasurableSet S → ∫ ω, S.indicator (fun _ => (1:ℝ)) ω.1 * F ω ∂Q = 0) :
    let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    ∀ᵐ z ∂μ, (∫ p, F (z,p) ∂condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) Prod.fst Q z) = 0 := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let κ := condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) Prod.fst Q
  have he : μ ⊗ₘ κ = Q := brownianEndpointTiltedMeasure_rawPath_disintegration hab μ Theta hTheta hK hbound lambda
  have hi : Integrable (fun z => ∫ p, F (z,p) ∂κ z) μ := by
    have hFm : Integrable F ((Q).map (fun ω : H × VectorPath a b ι => (ω.1,ω.2))) := by simpa using hF
    have h := hFm.integral_condDistrib_map measurable_fst.aemeasurable measurable_snd.aemeasurable
    simpa only [Prod.mk.eta,Measure.map_id,brownianEndpointTiltedMeasure_label_marginal hab μ Theta hTheta hK hbound lambda] using h
  apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro S hS _
  have h := Measure.setIntegral_compProd (κ := κ) hS MeasurableSet.univ
    (show IntegrableOn F (S ×ˢ univ) (μ ⊗ₘ κ) by rw [he]; exact hF.integrableOn)
  rw [he] at h
  simp only [Measure.restrict_univ] at h
  rw [← h]
  have hp : (fun ω : H × VectorPath a b ι => S.indicator (fun _ => (1:ℝ)) ω.1 * F ω) =
      (S ×ˢ univ).indicator F := by
    funext ω
    by_cases hs : ω.1 ∈ S <;> simp [hs]
  have hz := htest S hS
  rw [hp,integral_indicator (hS.prod MeasurableSet.univ)] at hz
  exact hz

/-- Conditional Duhamel identity for each fixed compact C2 test and fixed pair
of times. The kernel is the actual raw-path conditional distribution under Q;
the exceptional set may depend on f,s,t. -/
theorem brownianEndpointTiltedMeasure_conditional_duhamel
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (sigma : ℝ) (s t : Icc a b) (hst : s ≤ t) :
    let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    ∀ᵐ z ∂μ, (∫ p : VectorPath a b ι,
      (f (sigma • p t) - Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • p s)) -
      (∫ u, ∫ g,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u (z,p) +
          Real.sqrt (2*((sigma^2/2)*(t.val-u))) • g)
          (brownianTiltedDriftOnTime Theta sigma lambda u (z,p)) ∂stdGaussian (EuclideanSpace ℝ ι) ∂volume.restrict (Icc s.val t.val))
      ∂condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) Prod.fst Q z) = 0 := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let T := volume.restrict (Icc s.val t.val)
  let G := stdGaussian (EuclideanSpace ℝ ι)
  let J := fun (u : ℝ) (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) =>
    fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω +
      Real.sqrt (2*((sigma^2/2)*(t.val-u))) • g) (brownianTiltedDriftOnTime Theta sigma lambda u ω)
  let R := fun ω : H × VectorPath a b ι =>
    (f (sigma • brownianValue t ω) - Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) -
      (∫ u, ∫ g, J u ω g ∂G ∂T)
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hmJ : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι => J p.1.1 p.1.2 p.2) := by
    have hz : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
        brownianScaledExtendedValue hab sigma p.1.1 p.1.2 + Real.sqrt (2*((sigma^2/2)*(t.val-p.1.1))) • p.2) :=
      ((measurable_brownianScaledExtendedValue hab sigma).comp measurable_fst).add
        ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.mul
          (measurable_const.sub measurable_fst.fst)))).smul measurable_snd)
    have hd : Measurable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι =>
        brownianTiltedDriftOnTime Theta sigma lambda p.1.1 p.1.2) :=
      (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp measurable_fst
    have he : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι => p.1 p.2) := by fun_prop
    exact he.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hz).prodMk hd)
  have hbJ (u : ℝ) (ω : H × VectorPath a b ι) (g : EuclideanSpace ℝ ι) :
      ‖J u ω g‖ ≤ C1*(|sigma*lambda| *K) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (b1 _)
      (brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma u ω) (norm_nonneg _) h1)
  have hiJ : Integrable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι => J p.1.1 p.1.2 p.2)
      ((T.prod Q).prod G) := weighted_integrable_bounded hmJ (fun p => hbJ p.1.1 p.1.2 p.2)
  have hiF : Integrable (fun ω => f (sigma • brownianValue t ω)) Q :=
    Channel.integrable_compactTest_comp hf hc (((ContinuousMap.measurable_eval t).comp measurable_snd).const_smul sigma)
  have hiHeat : Integrable (fun ω => Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) Q := by
    have hi : Integrable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
        f (sigma • brownianValue s p.1 + Real.sqrt (2*((sigma^2/2)*(t.val-s.val))) • p.2)) ((Q).prod G) :=
      weighted_integrable_bounded (hf.continuous.measurable.comp
        ((((ContinuousMap.measurable_eval s).comp measurable_fst.snd).const_smul sigma).add
          (measurable_snd.const_smul (Real.sqrt (2*((sigma^2/2)*(t.val-s.val))))))) (fun p => b0 _)
    exact hi.integral_prod_left
  have hiR : Integrable R Q := (hiF.sub hiHeat).sub hiJ.integral_prod_left.integral_prod_right
  apply actual_conditional_zero_of_label_tests hab μ Theta hTheta hK hbound lambda R hiR
  intro S hS
  let w := fun ω : H × VectorPath a b ι => S.indicator (fun _ => (1:ℝ)) ω.1
  have hw : Measurable[brownianHistoryFiltration hab s] w :=
    measurable_label_at hab s _ (measurable_const.indicator hS)
  have hwm : Measurable w := hw.mono ((brownianHistoryFiltration hab).le s) le_rfl
  have hwb (ω : H × VectorPath a b ι) : ‖w ω‖ ≤ 1 := by
    dsimp [w]
    by_cases hs : ω.1 ∈ S <;> simp [hs]
  have hwAE : ∀ᵐ ω ∂Q, ‖w ω‖ ≤ 1 := Eventually.of_forall hwb
  have hJw : Integrable (fun p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι => w p.1.2 * J p.1.1 p.1.2 p.2)
      ((T.prod Q).prod G) := hiJ.bdd_mul (hwm.comp measurable_fst.snd).aestronglyMeasurable
        (Eventually.of_forall (fun p => hwb p.1.2))
  have hswap : (∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι,
      w p.1.2 * J p.1.1 p.1.2 p.2 ∂((T.prod Q).prod G)) = ∫ ω, w ω * (∫ u, ∫ g, J u ω g ∂G ∂T) ∂Q := by
    rw [integral_prod _ hJw]
    have he := integral_integral_swap (f := fun u ω => ∫ g, w ω * J u ω g ∂G) hJw.integral_prod_left
    rw [integral_prod _ hJw.integral_prod_left,he]
    simp_rw [integral_const_mul]
  have hd := brownianEndpointTiltedMeasure_weighted_duhamel_product hab μ Theta hTheta hK hbound lambda hf hc sigma s t hst w hw (by norm_num : (0:ℝ) ≤ 1) hwb
  change (∫ ω, w ω * f (sigma • brownianValue t ω) ∂Q) -
    (∫ ω, w ω * Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω) ∂Q) =
    ∫ p : (ℝ × (H × VectorPath a b ι)) × EuclideanSpace ℝ ι, w p.1.2 * J p.1.1 p.1.2 p.2 ∂((T.prod Q).prod G) at hd
  rw [hswap] at hd
  change (∫ ω, w ω * R ω ∂Q) = 0
  have he (ω : H × VectorPath a b ι) : w ω * R ω =
      (w ω * f (sigma • brownianValue t ω) -
       w ω * Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) -
       w ω * (∫ u, ∫ g, J u ω g ∂G ∂T) := by dsimp [R]; ring
  simp_rw [he]
  have hiDiff : Integrable (fun ω => w ω * f (sigma • brownianValue t ω) -
      w ω * Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) Q :=
    (hiF.bdd_mul hwm.aestronglyMeasurable hwAE).sub (hiHeat.bdd_mul hwm.aestronglyMeasurable hwAE)
  have hiDrift : Integrable (fun ω => w ω * (∫ u, ∫ g, J u ω g ∂G ∂T)) Q :=
    hiJ.integral_prod_left.integral_prod_right.bdd_mul hwm.aestronglyMeasurable hwAE
  rw [integral_sub hiDiff hiDrift,
    integral_sub (hiF.bdd_mul hwm.aestronglyMeasurable hwAE) (hiHeat.bdd_mul hwm.aestronglyMeasurable hwAE),hd,sub_self]

end SqrtDiffusion.Diffusion


noncomputable section
namespace SqrtDiffusion.Channel
open Set TopologicalSpace Metric
open scoped Topology
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Actual compact C2 tests supported in the specified ball. -/
def BallCompactC2Test (N : ℕ) :=
  {f : E → ℝ // ContDiff ℝ 2 f ∧ tsupport f ⊆ closedBall 0 (N:ℝ)}

instance (N : ℕ) : CompactSpace (closedBall (0:E) ((N:ℝ)+1)) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

def ballCompactC2Jet (N : ℕ) (f : BallCompactC2Test (ι := ι) N) :
    C(closedBall (0:E) ((N:ℝ)+1),ℝ) × C(closedBall (0:E) ((N:ℝ)+1),E →L[ℝ] ℝ) :=
  (⟨fun x => f.1 x, f.2.1.continuous.comp continuous_subtype_val⟩,
   ⟨fun x => fderiv ℝ f.1 x, (continuous_compactTest_fderiv f.2.1).comp continuous_subtype_val⟩)

private theorem ballCompactC2Test_zero_outside {N : ℕ} (f : BallCompactC2Test (ι := ι) N)
    {x : E} (hx : x ∉ closedBall 0 ((N:ℝ)+1)) : f.1 x = 0 := by
  by_contra hn
  have hs : x ∈ tsupport f.1 := subset_closure hn
  have hb := f.2.2 hs
  apply hx
  exact closedBall_subset_closedBall (by linarith) hb

theorem ballCompactC2Jet_injective (N : ℕ) : Function.Injective (ballCompactC2Jet (ι := ι) N) := by
  intro f g h
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ closedBall 0 ((N:ℝ)+1)
  · exact congrArg (fun p : C(closedBall (0:E) ((N:ℝ)+1),ℝ) ×
        C(closedBall (0:E) ((N:ℝ)+1),E →L[ℝ] ℝ) => p.1 ⟨x,hx⟩) h
  · rw [ballCompactC2Test_zero_outside f hx,ballCompactC2Test_zero_outside g hx]

/-- A genuinely countable family of compact C2 tests is dense in the actual
value/gradient jet image. No arbitrary jet is asserted to be realizable. -/
theorem exists_countable_dense_ballCompactC2Jets (N : ℕ) :
    ∃ S : Set (BallCompactC2Test (ι := ι) N), S.Countable ∧
      ∀ f : BallCompactC2Test (ι := ι) N, ballCompactC2Jet N f ∈ closure (ballCompactC2Jet N '' S) := by
  obtain ⟨A,hAc,hAs,hAd⟩ := exists_countable_dense_subset (range (ballCompactC2Jet (ι := ι) N))
  refine ⟨ballCompactC2Jet N ⁻¹' A,hAc.preimage (ballCompactC2Jet_injective N),?_⟩
  have he : ballCompactC2Jet N '' (ballCompactC2Jet N ⁻¹' A) = A :=
    image_preimage_eq_of_subset hAs
  intro f
  rw [he]
  exact hAd (mem_range_self f)

theorem BallCompactC2Test.hasCompactSupport {N : ℕ} (f : BallCompactC2Test (ι := ι) N) :
    HasCompactSupport f.1 :=
  (isCompact_closedBall (0:E) (N:ℝ)).of_isClosed_subset (isClosed_tsupport _) f.2.2

/-- The chosen family approximates the value and derivative globally, not just
on a compact set. Outside the larger ball both actual tests and derivatives vanish. -/
theorem exists_countable_uniformC1_ballCompactC2Tests (N : ℕ) :
    ∃ S : Set (BallCompactC2Test (ι := ι) N), S.Countable ∧
      ∀ f : BallCompactC2Test (ι := ι) N, ∀ ε > (0:ℝ), ∃ g ∈ S,
        (∀ x, ‖f.1 x-g.1 x‖ < ε) ∧ (∀ x, ‖fderiv ℝ f.1 x-fderiv ℝ g.1 x‖ < ε) := by
  obtain ⟨S,hS,hd⟩ := exists_countable_dense_ballCompactC2Jets (ι := ι) N
  refine ⟨S,hS,?_⟩
  intro f ε hε
  obtain ⟨j,hj,hclose⟩ := (Metric.mem_closure_iff (α := C(closedBall (0:E) ((N:ℝ)+1),ℝ) × C(closedBall (0:E) ((N:ℝ)+1),E →L[ℝ] ℝ))).mp (hd f) ε hε
  obtain ⟨g,hg,rfl⟩ := hj
  refine ⟨g,hg,?_,?_⟩
  · intro x
    by_cases hx : x ∈ closedBall 0 ((N:ℝ)+1)
    · have h := ContinuousMap.dist_apply_le_dist (f := (ballCompactC2Jet N f).1)
        (g := (ballCompactC2Jet N g).1) ⟨x,hx⟩
      have hm : dist (ballCompactC2Jet N f).1 (ballCompactC2Jet N g).1 ≤
          dist (ballCompactC2Jet N f) (ballCompactC2Jet N g) := le_max_left _ _
      exact lt_of_le_of_lt (by simpa only [ballCompactC2Jet, ContinuousMap.coe_mk, dist_eq_norm] using h.trans hm) hclose
    · rw [ballCompactC2Test_zero_outside f hx,ballCompactC2Test_zero_outside g hx,sub_self,norm_zero]
      exact hε
  · intro x
    by_cases hx : x ∈ closedBall 0 ((N:ℝ)+1)
    · have h := ContinuousMap.dist_apply_le_dist (f := (ballCompactC2Jet N f).2)
        (g := (ballCompactC2Jet N g).2) ⟨x,hx⟩
      have hm : dist (ballCompactC2Jet N f).2 (ballCompactC2Jet N g).2 ≤
          dist (ballCompactC2Jet N f) (ballCompactC2Jet N g) := le_max_right _ _
      exact lt_of_le_of_lt (by simpa only [ballCompactC2Jet, ContinuousMap.coe_mk, dist_eq_norm] using h.trans hm) hclose
    · have hn (v : BallCompactC2Test (ι := ι) N) : x ∉ tsupport v.1 := by
        intro hv
        exact hx (closedBall_subset_closedBall (by linarith) (v.2.2 hv))
      rw [fderiv_of_notMem_tsupport ℝ (hn f),fderiv_of_notMem_tsupport ℝ (hn g),sub_self,norm_zero]
      exact hε

end SqrtDiffusion.Channel


noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "Y" => brownianScaledExtendedValue hab sigma
local notation "D" => brownianTiltedDriftOnTime Theta sigma lambda

/-- Literal Duhamel residual; the time/Gaussian integral is over a genuine
finite product measure. This is the same residual before conditional integration. -/
def boundedDuhamelResidual (f : EuclideanSpace ℝ ι → ℝ) (s t : Icc a b)
    (ω : H × VectorPath a b ι) : ℝ :=
  f (sigma • brownianValue t ω) -
    Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω) -
    ∫ p : ℝ × EuclideanSpace ℝ ι,
      fderiv ℝ f (Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(t.val-p.1))) • p.2) (D p.1 ω)
      ∂(volume.restrict (Icc s.val t.val)).prod G

include hTheta hK hbound in
private theorem integrable_stability_gradient {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (ω : H × VectorPath a b ι) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ ι =>
      fderiv ℝ f (Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(t.val-p.1))) • p.2) (D p.1 ω))
      ((volume.restrict (Icc s.val t.val)).prod G) := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hz : Measurable (fun p : ℝ × EuclideanSpace ℝ ι =>
      Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(t.val-p.1))) • p.2) :=
    (((continuous_brownianScaledExtendedValue hab sigma ω).measurable).comp measurable_fst).add
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.mul
        (measurable_const.sub measurable_fst)))).smul measurable_snd)
  have hd : Measurable (fun p : ℝ × EuclideanSpace ℝ ι => D p.1 ω) :=
    (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp (measurable_fst.prodMk measurable_const)
  have he : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι => p.1 p.2) := by fun_prop
  apply (integrable_const (C1*(|sigma*lambda| * K))).mono'
    (he.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hz).prodMk hd)).aestronglyMeasurable
  exact Eventually.of_forall (fun p => (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (b1 _) (brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma p.1 ω) (norm_nonneg _) h1))

include hTheta hK hbound in
/-- Global C1 stability, uniform over every raw path and every initial label.
No moment or independence assumption on labels is used. -/
theorem boundedDuhamelResidual_sub_norm_le {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (s t : Icc a b) (hst : s ≤ t) {e0 e1 : ℝ} (_he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (h0 : ∀ x, ‖f x-g x‖ ≤ e0) (h1 : ∀ x, ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ e1)
    (ω : H × VectorPath a b ι) :
    ‖boundedDuhamelResidual hab Theta lambda sigma f s t ω - boundedDuhamelResidual hab Theta lambda sigma g s t ω‖ ≤
      2*e0 + (t.val-s.val)*(e1*(|sigma*lambda| * K)) := by
  let c := Real.sqrt (2*((sigma^2/2)*(t.val-s.val)))
  have hif : Integrable (fun x => f (sigma • brownianValue s ω+c • x)) G :=
    Channel.integrable_compactTest_comp hf hfc ((measurable_id.const_smul c).const_add _)
  have hig : Integrable (fun x => g (sigma • brownianValue s ω+c • x)) G :=
    Channel.integrable_compactTest_comp hg hgc ((measurable_id.const_smul c).const_add _)
  have hheat : ‖Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω) -
      Channel.heatCompactTest g ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)‖ ≤ e0 := by
    rw [Channel.heatCompactTest,Channel.heatCompactTest,Channel.gaussianScaleCompactTest,Channel.gaussianScaleCompactTest,← integral_sub hif hig]
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := G)
      (Eventually.of_forall (fun x => h0 (sigma • brownianValue s ω+c • x)))
  let M := (volume.restrict (Icc s.val t.val)).prod G
  let J := fun (v : EuclideanSpace ℝ ι → ℝ) (p : ℝ × EuclideanSpace ℝ ι) =>
    fderiv ℝ v (Y p.1 ω+Real.sqrt (2*((sigma^2/2)*(t.val-p.1))) • p.2) (D p.1 ω)
  have hmass : M.real univ = t.val-s.val := by
    change ((volume.restrict (Icc s.val t.val)).prod G).real univ = _
    rw [← univ_prod_univ,measureReal_prod_prod]
    simp only [measureReal_restrict_apply MeasurableSet.univ,univ_inter,probReal_univ,mul_one,Real.volume_real_Icc_of_le hst]
  have hJ : ‖(∫ p, J f p ∂M)-(∫ p, J g p ∂M)‖ ≤ (t.val-s.val)*(e1*(|sigma*lambda| * K)) := by
    rw [← integral_sub (integrable_stability_gradient hab Theta hTheta hK hbound lambda sigma hf hfc s t ω)
      (integrable_stability_gradient hab Theta hTheta hK hbound lambda sigma hg hgc s t ω)]
    have hb (p : ℝ × EuclideanSpace ℝ ι) : ‖J f p-J g p‖ ≤ e1*(|sigma*lambda| * K) := by
      dsimp only [J]
      rw [← sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (h1 _) (brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma p.1 ω) (norm_nonneg _) he1)
    have he := norm_integral_le_of_norm_le_const (μ := M) (Eventually.of_forall hb)
    rw [hmass] at he
    simpa only [J,M,mul_comm] using he
  have he : boundedDuhamelResidual hab Theta lambda sigma f s t ω - boundedDuhamelResidual hab Theta lambda sigma g s t ω =
      (f (sigma • brownianValue t ω)-g (sigma • brownianValue t ω)) -
      (Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)-
       Channel.heatCompactTest g ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) -
      ((∫ p, J f p ∂M)-(∫ p, J g p ∂M)) := by dsimp [boundedDuhamelResidual,J,M]; ring
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by linarith [h0 (sigma • brownianValue t ω)])
end SqrtDiffusion.Diffusion
/-! Source-only common exceptional set for all compact C2 tests at fixed times. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "κ" => condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) Prod.fst Q
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "R" => boundedDuhamelResidual hab Theta lambda sigma

include hTheta in
 theorem measurable_boundedDuhamelResidual {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (s t : Icc a b) : Measurable (R f s t) := by
  have hy (u : Icc a b) : Measurable (fun ω : H × VectorPath a b ι => sigma • brownianValue u ω) :=
    ((ContinuousMap.measurable_eval u).comp measurable_snd).const_smul sigma
  have hh : Measurable (fun ω : H × VectorPath a b ι =>
      Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω)) := by
    have hm : Measurable (fun p : (H × VectorPath a b ι) × EuclideanSpace ℝ ι =>
        f (sigma • brownianValue s p.1+Real.sqrt (2*((sigma^2/2)*(t.val-s.val))) • p.2)) :=
      hf.continuous.measurable.comp (((hy s).comp measurable_fst).add (measurable_snd.const_smul (Real.sqrt (2*((sigma^2/2)*(t.val-s.val))))))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (fun p : (H × VectorPath a b ι) × (ℝ × EuclideanSpace ℝ ι) =>
      fderiv ℝ f (brownianScaledExtendedValue hab sigma p.2.1 p.1+
        Real.sqrt (2*((sigma^2/2)*(t.val-p.2.1))) • p.2.2)
        (brownianTiltedDriftOnTime Theta sigma lambda p.2.1 p.1)) := by
    have hz : Measurable (fun p : (H × VectorPath a b ι) × (ℝ × EuclideanSpace ℝ ι) =>
        brownianScaledExtendedValue hab sigma p.2.1 p.1+
        Real.sqrt (2*((sigma^2/2)*(t.val-p.2.1))) • p.2.2) :=
      ((measurable_brownianScaledExtendedValue hab sigma).comp (measurable_snd.fst.prodMk measurable_fst)).add
        ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.mul
          (measurable_const.sub measurable_snd.fst)))).smul measurable_snd.snd)
    have hd : Measurable (fun p : (H × VectorPath a b ι) × (ℝ × EuclideanSpace ℝ ι) =>
        brownianTiltedDriftOnTime Theta sigma lambda p.2.1 p.1) :=
      (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp (measurable_snd.fst.prodMk measurable_fst)
    have he : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι => p.1 p.2) := by fun_prop
    exact he.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hz).prodMk hd)
  exact ((hf.continuous.measurable.comp (hy t)).sub hh).sub hm.stronglyMeasurable.integral_prod_right'.measurable

 theorem integrable_conditional_boundedDuhamelResidual {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (hst : s ≤ t) (z : H) :
    Integrable (fun p => R f s t (z,p)) (κ z) := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hz (ω : H × VectorPath a b ι) : R (fun _ => 0) s t ω = 0 := by
    simp [boundedDuhamelResidual,Channel.heatCompactTest,Channel.gaussianScaleCompactTest]
  have hb (ω : H × VectorPath a b ι) := boundedDuhamelResidual_sub_norm_le hab Theta hTheta hK hbound lambda sigma hf hc
    (contDiff_const (c := (0:ℝ))) (HasCompactSupport.zero : HasCompactSupport (fun _ : EuclideanSpace ℝ ι => (0:ℝ)))
    s t hst h0 h1 (fun x => by simpa using b0 x) (fun x => by simpa using b1 x) ω
  apply (integrable_const (2*C0+(t.val-s.val)*(C1*(|sigma*lambda| *K)))).mono'
    ((measurable_boundedDuhamelResidual hab Theta hTheta lambda sigma hf s t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall (fun p => by simpa only [hz,sub_zero,Function.comp_apply,id_eq] using hb (z,p))

 theorem conditional_boundedDuhamelResidual_eq_zero {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (s t : Icc a b) (hst : s ≤ t) :
    ∀ᵐ z ∂μ, (∫ p, R f s t (z,p) ∂κ z) = 0 := by
  have h := brownianEndpointTiltedMeasure_conditional_duhamel hab μ Theta hTheta hK hbound lambda hf hc sigma s t hst
  filter_upwards [h] with z hz
  have he (ω : H × VectorPath a b ι) : R f s t ω =
      f (sigma • brownianValue t ω) - Channel.heatCompactTest f ((sigma^2/2)*(t.val-s.val)) (sigma • brownianValue s ω) -
      (∫ u, ∫ g,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω+Real.sqrt (2*((sigma^2/2)*(t.val-u))) • g)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω) ∂G ∂volume.restrict (Icc s.val t.val)) := by
    exact integral_prod _ (integrable_stability_gradient hab Theta hTheta hK hbound lambda sigma hf hc s t ω) |>.symm ▸ rfl
  simp_rw [he]
  exact hz

 theorem conditional_boundedDuhamelResidual_sub_norm_le {f g : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (s t : Icc a b) (hst : s ≤ t) {e0 e1 : ℝ} (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (h0 : ∀ x, ‖f x-g x‖ ≤ e0) (h1 : ∀ x, ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ e1) (z : H) :
    ‖(∫ p, R f s t (z,p) ∂κ z)-(∫ p, R g s t (z,p) ∂κ z)‖ ≤
      2*e0+(t.val-s.val)*(e1*(|sigma*lambda| *K)) := by
  rw [← integral_sub (integrable_conditional_boundedDuhamelResidual hab μ Theta hTheta hK hbound lambda sigma hf hfc s t hst z)
    (integrable_conditional_boundedDuhamelResidual hab μ Theta hTheta hK hbound lambda sigma hg hgc s t hst z)]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := κ z)
    (Eventually.of_forall (fun p => boundedDuhamelResidual_sub_norm_le hab Theta hTheta hK hbound lambda sigma hf hfc hg hgc s t hst he0 he1 h0 h1 (z,p)))

 theorem conditional_boundedDuhamelResidual_all_ball_tests (s t : Icc a b) (hst : s ≤ t) (N : ℕ) :
    ∀ᵐ z ∂μ, ∀ f : Channel.BallCompactC2Test (ι := ι) N, (∫ p, R f.1 s t (z,p) ∂κ z) = 0 := by
  obtain ⟨S,hS,happrox⟩ := Channel.exists_countable_uniformC1_ballCompactC2Tests (ι := ι) N
  have hAE : ∀ᵐ z ∂μ, ∀ g ∈ S, (∫ p, R g.1 s t (z,p) ∂κ z) = 0 :=
    (ae_ball_iff hS).mpr (fun g _ => conditional_boundedDuhamelResidual_eq_zero hab μ Theta hTheta hK hbound lambda sigma g.2.1 g.hasCompactSupport s t hst)
  filter_upwards [hAE] with z hz
  intro f
  apply norm_eq_zero.mp
  apply le_antisymm ?_ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let C := 2+(t.val-s.val)*(|sigma*lambda| *K)
  have hdt : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨g,hg,h0,h1⟩ := happrox f (ε/C) (div_pos hε hC)
  have hb := conditional_boundedDuhamelResidual_sub_norm_le hab μ Theta hTheta hK hbound lambda sigma
    f.2.1 f.hasCompactSupport g.2.1 g.hasCompactSupport s t hst (div_pos hε hC).le (div_pos hε hC).le
    (fun x => (h0 x).le) (fun x => (h1 x).le) z
  rw [hz g hg,sub_zero] at hb
  have he : 2*(ε/C)+(t.val-s.val)*((ε/C)*(|sigma*lambda| *K)) = ε := by
    calc
      _ = (ε/C)*C := by dsimp [C]; ring
      _ = ε := div_mul_cancel₀ ε hC.ne'
  simpa only [he,zero_add] using hb

/-- One full-measure set works for every actual compact C2 test at these fixed
times. This does not yet assert a common exceptional set across all real times. -/
theorem conditional_boundedDuhamelResidual_all_tests (s t : Icc a b) (hst : s ≤ t) :
    ∀ᵐ z ∂μ, ∀ f : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ p, R f s t (z,p) ∂κ z) = 0 := by
  have hAE : ∀ᵐ z ∂μ, ∀ N : ℕ, ∀ f : Channel.BallCompactC2Test (ι := ι) N,
      (∫ p, R f.1 s t (z,p) ∂κ z) = 0 :=
    ae_all_iff.mpr (fun N => conditional_boundedDuhamelResidual_all_ball_tests hab μ Theta hTheta hK hbound lambda sigma s t hst N)
  filter_upwards [hAE] with z hz
  intro f hf hc
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall (0:EuclideanSpace ℝ ι)
  obtain ⟨N,hN⟩ := exists_nat_ge r
  exact hz N ⟨f,hf,hr.trans (Metric.closedBall_subset_closedBall hN)⟩
end SqrtDiffusion.Diffusion
/-! Source-only continuity of the actual conditional Duhamel residual in both times. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "Y" => brownianScaledExtendedValue hab sigma
local notation "D" => brownianTiltedDriftOnTime Theta sigma lambda
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "κ" => condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) Prod.fst Q

private theorem continuousAt_moving_cell {F : (ℝ × ℝ) → ℝ}
    {q : ℝ × ℝ} {u : ℝ} (hF : ContinuousAt F q) (hs : u ≠ q.1) (ht : u ≠ q.2) :
    ContinuousAt (fun p : ℝ × ℝ => if p.1 ≤ u ∧ u ≤ p.2 then F p else 0) q := by
  have hleft : ∀ᶠ p : ℝ × ℝ in 𝓝 q, (p.1 ≤ u ↔ q.1 ≤ u) := by
    rcases lt_or_gt_of_ne hs with h | h
    · filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt h] with p hp
      simp only [not_le.mpr h, not_le.mpr hp]
    · filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const h] with p hp
      simp only [le_of_lt h, le_of_lt hp]
  have hright : ∀ᶠ p : ℝ × ℝ in 𝓝 q, (u ≤ p.2 ↔ u ≤ q.2) := by
    rcases lt_or_gt_of_ne ht with h | h
    · filter_upwards [continuousAt_const.eventually_lt continuous_snd.continuousAt h] with p hp
      simp only [le_of_lt h, le_of_lt hp]
    · filter_upwards [continuous_snd.continuousAt.eventually_lt continuousAt_const h] with p hp
      simp only [not_le.mpr h, not_le.mpr hp]
  by_cases hq : q.1 ≤ u ∧ u ≤ q.2
  · apply hF.congr_of_eventuallyEq
    filter_upwards [hleft, hright] with p hl hr
    simp [hl, hr, hq]
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hleft, hright] with p hl hr
    simp [hl, hr, hq]

include hTheta hK hbound in
/-- Continuity uses the fixed finite time/Gaussian measure. Only the two moving
cell boundaries are excluded; the bounded drift is not assumed time-continuous. -/
 theorem continuous_actual_drift_cell {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (ω : H × VectorPath a b ι) :
    Continuous (fun q : ℝ × ℝ => ∫ p : ℝ × EuclideanSpace ℝ ι,
      if q.1 ≤ p.1 ∧ p.1 ≤ q.2 then
        fderiv ℝ f (Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(q.2-p.1))) • p.2) (D p.1 ω)
      else 0 ∂(volume.restrict (Icc a b)).prod G) := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  let F (q : ℝ × ℝ) (p : ℝ × EuclideanSpace ℝ ι) :=
    fderiv ℝ f (Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(q.2-p.1))) • p.2) (D p.1 ω)
  have hm (q : ℝ × ℝ) : Measurable (F q) := by
    have hz : Measurable (fun p : ℝ × EuclideanSpace ℝ ι =>
        Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(q.2-p.1))) • p.2) :=
      (((continuous_brownianScaledExtendedValue hab sigma ω).measurable).comp measurable_fst).add
        ((Real.continuous_sqrt.measurable.comp (measurable_const.mul (measurable_const.mul
          (measurable_const.sub measurable_fst)))).smul measurable_snd)
    have hd : Measurable (fun p : ℝ × EuclideanSpace ℝ ι => D p.1 ω) :=
      (measurable_brownianTiltedDriftOnTime hab Theta hTheta lambda sigma).comp (measurable_fst.prodMk measurable_const)
    have he : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι => p.1 p.2) := by fun_prop
    exact he.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hz).prodMk hd)
  have hb (q : ℝ × ℝ) (p : ℝ × EuclideanSpace ℝ ι) : ‖F q p‖ ≤ C1*(|sigma*lambda| * K) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (b1 _) (brownianTiltedDriftOnTime_norm_le Theta hK hbound lambda sigma p.1 ω) (norm_nonneg _) h1)
  apply continuous_iff_continuousAt.mpr
  intro q
  apply continuousAt_of_dominated (bound := fun _ => C1*(|sigma*lambda| * K))
  · exact Eventually.of_forall (fun q => ((hm q).ite
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const)) measurable_const).aestronglyMeasurable)
  · exact Eventually.of_forall (fun q => Eventually.of_forall (fun p => by
      dsimp; split_ifs
      · exact hb q p
      · simpa using mul_nonneg h1 (mul_nonneg (abs_nonneg (sigma*lambda)) hK)))
  · exact integrable_const _
  · have hs : ∀ᵐ p : ℝ × EuclideanSpace ℝ ι ∂(volume.restrict (Icc a b)).prod G, p.1 ≠ q.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne _ _)
    have ht : ∀ᵐ p : ℝ × EuclideanSpace ℝ ι ∂(volume.restrict (Icc a b)).prod G, p.1 ≠ q.2 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne _ _)
    filter_upwards [hs,ht] with p hs ht
    apply continuousAt_moving_cell _ hs ht
    have he : Continuous (fun v : EuclideanSpace ℝ ι => fderiv ℝ f v (D p.1 ω)) :=
      (ContinuousLinearMap.apply ℝ ℝ (D p.1 ω)).continuous.comp (Channel.continuous_compactTest_fderiv hf)
    exact (he.comp (by fun_prop)).continuousAt

private theorem integral_moving_cell_eq (s t : Icc a b) (F : ℝ × EuclideanSpace ℝ ι → ℝ) :
    (∫ p, (if s.val ≤ p.1 ∧ p.1 ≤ t.val then F p else 0)
      ∂(volume.restrict (Icc a b)).prod G) =
      ∫ p, F p ∂(volume.restrict (Icc s.val t.val)).prod G := by
  have hi : Icc s.val t.val ⊆ Icc a b := Icc_subset_Icc s.property.1 t.property.2
  calc
    _ = ∫ p, ((Icc s.val t.val) ×ˢ (univ : Set (EuclideanSpace ℝ ι))).indicator F p
        ∂(volume.restrict (Icc a b)).prod G := by
      apply integral_congr_ae; exact Eventually.of_forall (fun p => by simp [Set.indicator,mem_Icc])
    _ = _ := by
      rw [integral_indicator (measurableSet_Icc.prod MeasurableSet.univ),
        ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr hi]

 theorem continuous_heatCompactTest_joint {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ ι => Channel.heatCompactTest f q.1 q.2) := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  apply continuous_of_dominated (bound := fun _ => C0)
  · intro q; exact (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact fun q => Eventually.of_forall (fun g => b0 _)
  · exact integrable_const _
  · exact Eventually.of_forall (fun g => hf.continuous.comp (by fun_prop))

include hTheta hK hbound in
 theorem continuous_boundedDuhamelResidual_times {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (ω : H × VectorPath a b ι) :
    Continuous (fun q : Icc a b × Icc a b => boundedDuhamelResidual hab Theta lambda sigma f q.1 q.2 ω) := by
  have hval : Continuous (fun q : Icc a b × Icc a b => f (sigma • brownianValue q.2 ω)) :=
    hf.continuous.comp ((ω.2.continuous.comp continuous_snd).const_smul sigma)
  have hheat : Continuous (fun q : Icc a b × Icc a b =>
      Channel.heatCompactTest f ((sigma^2/2)*(q.2.val-q.1.val)) (sigma • brownianValue q.1 ω)) :=
    (continuous_heatCompactTest_joint hf hc).comp
      ((by fun_prop : Continuous (fun q : Icc a b × Icc a b => (sigma^2/2)*(q.2.val-q.1.val))).prodMk
        ((ω.2.continuous.comp continuous_fst).const_smul sigma))
  have hd := (continuous_actual_drift_cell hab Theta hTheta hK hbound lambda sigma hf hc ω).comp
    (by fun_prop : Continuous (fun q : Icc a b × Icc a b => (q.1.val,q.2.val)))
  have he : (fun q : Icc a b × Icc a b => ∫ p : ℝ × EuclideanSpace ℝ ι,
      if q.1.val ≤ p.1 ∧ p.1 ≤ q.2.val then
        fderiv ℝ f (Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(q.2.val-p.1))) • p.2) (D p.1 ω)
      else 0 ∂(volume.restrict (Icc a b)).prod G) =
      (fun q : Icc a b × Icc a b => ∫ p : ℝ × EuclideanSpace ℝ ι,
        fderiv ℝ f (Y p.1 ω + Real.sqrt (2*((sigma^2/2)*(q.2.val-p.1))) • p.2) (D p.1 ω)
        ∂(volume.restrict (Icc q.1.val q.2.val)).prod G) :=
    funext (fun q => integral_moving_cell_eq q.1 q.2 _)
  simp only [Function.comp_def] at hd
  rw [he] at hd
  exact (hval.sub hheat).sub hd

/-- Ordered time pairs include the diagonal and both endpoints. -/
abbrev DuhamelTimePairs (a b : ℝ) := {q : Icc a b × Icc a b // q.1 ≤ q.2}

 theorem continuous_conditional_boundedDuhamelResidual_times {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (z : H) :
    Continuous (fun q : DuhamelTimePairs a b =>
      ∫ p, boundedDuhamelResidual hab Theta lambda sigma f q.val.1 q.val.2 (z,p) ∂κ z) := by
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  let C := C1*(|sigma*lambda| * K)
  have hC : 0 ≤ C := mul_nonneg h1 (mul_nonneg (abs_nonneg _) hK)
  have hz0 (s t : Icc a b) (ω : H × VectorPath a b ι) :
      boundedDuhamelResidual hab Theta lambda sigma (fun _ => 0) s t ω = 0 := by
    simp [boundedDuhamelResidual,Channel.heatCompactTest,Channel.gaussianScaleCompactTest]
  apply continuous_of_dominated (bound := fun _ => 2*C0+(b-a)*C)
  · intro q
    exact ((measurable_boundedDuhamelResidual hab Theta hTheta lambda sigma hf q.val.1 q.val.2).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · intro q
    apply Eventually.of_forall
    intro p
    have hb := boundedDuhamelResidual_sub_norm_le hab Theta hTheta hK hbound lambda sigma hf hc
      (contDiff_const (c := (0:ℝ))) (HasCompactSupport.zero : HasCompactSupport (fun _ : EuclideanSpace ℝ ι => (0:ℝ)))
      q.val.1 q.val.2 q.property h0 h1 (fun x => by simpa using b0 x) (fun x => by simpa using b1 x) (z,p)
    simp only [hz0,sub_zero] at hb
    exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (sub_le_sub q.val.2.property.2 q.val.1.property.1) hC) _)
  · exact integrable_const _
  · exact Eventually.of_forall (fun p =>
      (continuous_boundedDuhamelResidual_times hab Theta hTheta hK hbound lambda sigma hf hc (z,p)).comp continuous_subtype_val)

/-- One full-measure label set works simultaneously for every compact C2 test
and every ordered pair of real times in the original interval. -/
 theorem conditional_boundedDuhamelResidual_all_times_tests :
    ∀ᵐ z ∂μ, ∀ (s t : Icc a b), s ≤ t → ∀ f : EuclideanSpace ℝ ι → ℝ,
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ p, boundedDuhamelResidual hab Theta lambda sigma f s t (z,p) ∂κ z) = 0 := by
  obtain ⟨S,hS,hDense⟩ := TopologicalSpace.exists_countable_dense (DuhamelTimePairs a b)
  have hAE : ∀ᵐ z ∂μ, ∀ q ∈ S, ∀ f : EuclideanSpace ℝ ι → ℝ,
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ p, boundedDuhamelResidual hab Theta lambda sigma f q.val.1 q.val.2 (z,p) ∂κ z) = 0 := by
    apply (ae_ball_iff hS).mpr
    intro q _
    exact conditional_boundedDuhamelResidual_all_tests hab μ Theta hTheta hK hbound lambda sigma q.val.1 q.val.2 q.property
  filter_upwards [hAE] with z hz
  intro s t hst f hf hc
  exact hDense.induction (P := fun q =>
    (∫ p, boundedDuhamelResidual hab Theta lambda sigma f q.val.1 q.val.2 (z,p) ∂κ z) = 0)
    (fun q hq => hz q hq f hf hc)
    (isClosed_eq (continuous_conditional_boundedDuhamelResidual_times hab μ Theta hTheta hK hbound lambda sigma hf hc z)
      continuous_const) ⟨(s,t),hst⟩
end SqrtDiffusion.Diffusion

/-! Source-only literal clipped-corrector conditional mild equation. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) ι
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Y" => correctorBrownianBaseline (H := H) (ι := ι) h eta
local notation "D" => correctorBaselineDrift hJ s h eta R z m stored score
local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) ι) Prod.fst Q
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)

/-- Literal drift contribution, with the original program reply and exact eta heat scale. -/
def correctorMildDriftTerm (f : EuclideanSpace ℝ ι → ℝ)
    (r t : Icc 0 (correctorClock eta h)) (ω : Ω) : ℝ :=
  ∫ p : ℝ × EuclideanSpace ℝ ι,
    fderiv ℝ f (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) p.1 ω +
      Real.sqrt (2*(eta*(t.val-p.1))) • p.2) (intervalZero D p.1 ω)
    ∂(volume.restrict (Icc r.val t.val)).prod G

include heta hh in
omit [MeasurableSpace H] in
 theorem correctorMildDriftTerm_residual (f : EuclideanSpace ℝ ι → ℝ)
    (r t : Icc 0 (correctorClock eta h)) (ω : Ω) :
    boundedDuhamelResidual horizon Θ 1 (Real.sqrt (2*eta)) f r t ω =
      f (Y t ω) - Channel.heatCompactTest f (eta*(t.val-r.val)) (Y r ω) -
        correctorMildDriftTerm hJ s h eta R z m stored score heta hh f r t ω := by
  have hs : Real.sqrt (2*eta)^2/2 = eta := by rw [Real.sq_sqrt (by positivity)]; ring
  simp only [boundedDuhamelResidual,correctorMildDriftTerm,correctorBrownianBaseline,hs,
    brownianTiltedDriftOnTime,mul_one,correctorBaselineDrift_zeroExtension hJ s h eta R z m stored score heta]

/-- Actual disintegration transfers zero start; no pathwise zero-start assumption. -/
 theorem corrector_conditional_initial_zero :
    ∀ᵐ label ∂μ, ∀ᵐ p ∂κ label, Y ⟨0,le_rfl,horizon⟩ (label,p) = 0 := by
  have hd : μ ⊗ₘ κ = Q :=
    brownianEndpointTiltedMeasure_rawPath_disintegration horizon μ Θ hprog hK hbound 1
  have hz0 := correctorBrownianBaseline_initial_ae hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
  rw [← hd] at hz0
  exact Measure.ae_ae_of_ae_compProd hz0

/-- One genuine label-full set supports the literal mild equation for all times
and compact C2 tests, with initial delta mass at zero and exact heat diffusivity eta. -/
 theorem corrector_conditional_mild_all_times_tests :
    ∀ᵐ label ∂μ, ∀ (t : Icc 0 (correctorClock eta h)) (f : EuclideanSpace ℝ ι → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ p, f (Y t (label,p)) ∂κ label) = Channel.heatCompactTest f (eta*t.val) 0 +
        ∫ p, correctorMildDriftTerm hJ s h eta R z m stored score heta hh f ⟨0,le_rfl,horizon⟩ t (label,p) ∂κ label := by
  have hAE := conditional_boundedDuhamelResidual_all_times_tests horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta))
  have hzero := corrector_conditional_initial_zero hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
  filter_upwards [hAE,hzero] with label hlabel hlabel0
  intro t f hf hc
  let r : Icc 0 (correctorClock eta h) := ⟨0,le_rfl,horizon⟩
  have hrt : r ≤ t := t.property.1
  have hid := hlabel r t hrt f hf hc
  have hiR := integrable_conditional_boundedDuhamelResidual horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) hf hc r t hrt label
  obtain ⟨C0,C1,C2,h0,h1,h2,b0,b1,b2⟩ := Channel.compactTest_bounds hf hc
  have hiF : Integrable (fun p : VectorPath 0 (correctorClock eta h) ι => f (Y t (label,p))) (κ label) := by
    apply (integrable_const C0).mono'
      (hf.continuous.measurable.comp ((ContinuousMap.measurable_eval t).const_smul (Real.sqrt (2*eta)))).aestronglyMeasurable
    exact Eventually.of_forall (fun p => b0 _)
  have heH : (fun p : VectorPath 0 (correctorClock eta h) ι =>
      Channel.heatCompactTest f (eta*(t.val-r.val)) (Y r (label,p))) =ᵐ[κ label]
      (fun _ => Channel.heatCompactTest f (eta*t.val) 0) := by
    filter_upwards [hlabel0] with p hp0
    simp only [r,hp0,sub_zero]
  have hiH : Integrable (fun p : VectorPath 0 (correctorClock eta h) ι =>
      Channel.heatCompactTest f (eta*(t.val-r.val)) (Y r (label,p))) (κ label) :=
    (integrable_const _).congr heH.symm
  have hiD : Integrable (fun p : VectorPath 0 (correctorClock eta h) ι =>
      correctorMildDriftTerm hJ s h eta R z m stored score heta hh f r t (label,p)) (κ label) := by
    apply ((hiF.sub hiH).sub hiR).congr
    exact Eventually.of_forall (fun p => by
      simp only [Pi.sub_apply,correctorMildDriftTerm_residual hJ s h eta R z m stored score heta hh]
      ring)
  simp_rw [correctorMildDriftTerm_residual hJ s h eta R z m stored score heta hh] at hid
  have hiFH : Integrable (fun p : VectorPath 0 (correctorClock eta h) ι =>
      f (Y t (label,p)) - Channel.heatCompactTest f (eta*(t.val-r.val)) (Y r (label,p))) (κ label) := hiF.sub hiH
  change (∫ p, f (Y t (label,p)) - Channel.heatCompactTest f (eta*(t.val-r.val)) (Y r (label,p)) -
    correctorMildDriftTerm hJ s h eta R z m stored score heta hh f r t (label,p) ∂κ label) = 0 at hid
  rw [integral_sub hiFH hiD,integral_sub hiF hiH] at hid
  rw [integral_congr_ae heH] at hid
  simp only [integral_const,probReal_univ,one_smul] at hid
  linarith
end SqrtDiffusion.Algorithm.Execution

/-! Source-only actual conditional equivalence and positive-time absolute continuity. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "κ" => condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) Prod.fst Q
local notation "P" => vectorPathLaw hab ι
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)

/-- A single label-full set gives both conditional path absolute-continuity directions. -/
 theorem brownianEndpointTiltedMeasure_conditional_path_equivalent :
    ∀ᵐ z ∂μ, (κ z ≪ P) ∧ (P ≪ κ z) := by
  have hd : μ ⊗ₘ κ = Q := brownianEndpointTiltedMeasure_rawPath_disintegration hab μ Theta hTheta hK hbound lambda
  have he := brownianEndpointTiltedMeasure_equivalent hab μ Theta hTheta hK hbound lambda
  have h1 : μ ⊗ₘ κ ≪ μ ⊗ₘ Kernel.const H P := by
    simpa only [hd,Measure.compProd_const] using he.1
  have h2 : μ ⊗ₘ Kernel.const H P ≪ μ ⊗ₘ κ := by
    simpa only [hd,Measure.compProd_const] using he.2
  filter_upwards [h1.kernel_of_compProd,h2.kernel_of_compProd] with z hz1 hz2
  exact ⟨hz1,hz2⟩

/-- This jointly measurable RN function is the actual conditional path density. -/
def brownianConditionalPathDensity (z : H) (p : VectorPath a b ι) : ℝ≥0∞ :=
  (κ).rnDeriv (Kernel.const H P) z p

 theorem measurable_brownianConditionalPathDensity :
    Measurable (Function.uncurry (brownianConditionalPathDensity hab μ Theta hTheta hK hbound lambda)) :=
  Kernel.measurable_rnDeriv _ _

 theorem brownianConditionalPathDensity_represents :
    ∀ᵐ z ∂μ, (P).withDensity (brownianConditionalPathDensity hab μ Theta hTheta hK hbound lambda z) = κ z := by
  filter_upwards [brownianEndpointTiltedMeasure_conditional_path_equivalent hab μ Theta hTheta hK hbound lambda] with z hz
  have he := Kernel.withDensity_rnDeriv_eq («κ» := κ) (η := Kernel.const H P) (a := z) hz.1
  rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv _ _)] at he
  exact he

private theorem scaled_vectorPathLaw_value (t : Icc a b) (sigma : ℝ) :
    (P).map (fun p => sigma • p t) = (G).map (fun g => (sigma*Real.sqrt (t.val-a)) • g) := by
  have he := congrArg (Measure.map (fun x : EuclideanSpace ℝ ι => sigma • x)) (vectorPathLaw_value hab t)
  rw [Measure.map_map (by fun_prop) (ContinuousMap.measurable_eval t),Measure.map_map (by fun_prop) (by fun_prop)] at he
  simpa only [Function.comp_def,smul_smul] using he

/-- Simultaneously at every time and scale, including the degenerate initial and zero-scale laws. -/
 theorem brownianConditional_scaled_value_equivalent :
    ∀ᵐ z ∂μ, ∀ (t : Icc a b) (sigma : ℝ),
      ((κ z).map (fun p => sigma • p t) ≪ (G).map (fun g => (sigma*Real.sqrt (t.val-a)) • g)) ∧
      ((G).map (fun g => (sigma*Real.sqrt (t.val-a)) • g) ≪ (κ z).map (fun p => sigma • p t)) := by
  filter_upwards [brownianEndpointTiltedMeasure_conditional_path_equivalent hab μ Theta hTheta hK hbound lambda] with z hz
  intro t sigma
  have hm : Measurable (fun p : VectorPath a b ι => sigma • p t) := (ContinuousMap.measurable_eval t).const_smul sigma
  simpa only [scaled_vectorPathLaw_value hab] using And.intro (hz.1.map hm) (hz.2.map hm)

/-- Positive time and nonzero scale give true Lebesgue absolute continuity,
with one label exceptional set independent of the time and scale. -/
 theorem brownianConditional_scaled_value_absolutelyContinuous_volume :
    ∀ᵐ z ∂μ, ∀ (t : Icc a b), a < t.val → ∀ sigma : ℝ, sigma ≠ 0 →
      (κ z).map (fun p => sigma • p t) ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
  filter_upwards [brownianConditional_scaled_value_equivalent hab μ Theta hTheta hK hbound lambda] with z hz
  intro t ht sigma hsigma
  have hg : G ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
    rw [Channel.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hc : sigma*Real.sqrt (t.val-a) ≠ 0 := mul_ne_zero hsigma (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne'
  have hm : Measurable (fun g : EuclideanSpace ℝ ι => (sigma*Real.sqrt (t.val-a)) • g) := by fun_prop
  have hmap := hg.map hm
  rw [Measure.map_addHaar_smul volume hc] at hmap
  exact ((hz t sigma).1.trans hmap).trans Measure.smul_absolutelyContinuous
end SqrtDiffusion.Diffusion
/-! Source-only joint label/time/state density of the actual tilted conditional law. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "κ" => condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) Prod.fst Q
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)

private theorem measurable_conditional_value_map :
    Measurable (fun p : (H × Icc a b) × VectorPath a b ι => sigma • p.2 p.1.2) :=
  (continuous_eval.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).const_smul sigma

/-- The actual evaluation kernel, retaining the original label and time as parameters. -/
def brownianConditionalValueKernel : Kernel (H × Icc a b) (EuclideanSpace ℝ ι) :=
  ((Kernel.id : Kernel (H × Icc a b) (H × Icc a b)).prod
    (Kernel.prodMkRight (Icc a b) κ)).map (fun p => sigma • p.2 p.1.2)

 theorem brownianConditionalValueKernel_apply (q : H × Icc a b) :
    brownianConditionalValueKernel hab μ Theta hTheta hK hbound lambda sigma q =
      (κ q.1).map (fun p => sigma • p q.2) := by
  rw [brownianConditionalValueKernel,Kernel.map_apply _ (measurable_conditional_value_map sigma),
    Kernel.prod_apply,Kernel.id_apply,Kernel.prodMkRight_apply,Measure.dirac_prod,
    Measure.map_map (measurable_conditional_value_map sigma) (show Measurable (Prod.mk q) from measurable_const.prodMk measurable_id)]
  rfl

instance isMarkovKernel_brownianConditionalValueKernel :
    IsMarkovKernel (brownianConditionalValueKernel hab μ Theta hTheta hK hbound lambda sigma) :=
  Kernel.IsMarkovKernel.map _ (measurable_conditional_value_map sigma)

private def gaussianLebesgueWeight (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^Fintype.card ι * Real.exp (-‖x‖^2/2))

private theorem measurable_gaussianLebesgueWeight : Measurable (gaussianLebesgueWeight (ι := ι)) := by
  unfold gaussianLebesgueWeight; fun_prop

private theorem gaussianLebesgueWeight_ne_zero (x : EuclideanSpace ℝ ι) : gaussianLebesgueWeight x ≠ 0 := by
  apply ne_of_gt
  unfold gaussianLebesgueWeight
  exact ENNReal.ofReal_pos.mpr (by positivity)

/-- Jointly measurable Lebesgue density candidate. Representation is asserted
only on the good label set at positive times and nonzero scale. -/
def brownianConditionalStateDensity (q : H × Icc a b) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  gaussianLebesgueWeight x *
    (brownianConditionalValueKernel hab μ Theta hTheta hK hbound lambda sigma).rnDeriv
      (Kernel.const (H × Icc a b) G) q x

 theorem measurable_brownianConditionalStateDensity :
    Measurable (Function.uncurry (brownianConditionalStateDensity hab μ Theta hTheta hK hbound lambda sigma)) :=
  (measurable_gaussianLebesgueWeight.comp measurable_snd).mul (Kernel.measurable_rnDeriv _ _)

 theorem brownianConditionalStateDensity_represents (hsigma : sigma ≠ 0) :
    ∀ᵐ label ∂μ, ∀ t : Icc a b, a < t.val →
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (brownianConditionalStateDensity hab μ Theta hTheta hK hbound lambda sigma (label,t)) =
        (κ label).map (fun p => sigma • p t) := by
  have hVG : (volume : Measure (EuclideanSpace ℝ ι)) ≪ G := by
    rw [Channel.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous' measurable_gaussianLebesgueWeight.aemeasurable
      (Eventually.of_forall gaussianLebesgueWeight_ne_zero)
  filter_upwards [brownianConditional_scaled_value_absolutelyContinuous_volume hab μ Theta hTheta hK hbound lambda] with label hlabel
  intro t ht
  let V := brownianConditionalValueKernel hab μ Theta hTheta hK hbound lambda sigma
  let N := Kernel.const (H × Icc a b) G
  have hac : V (label,t) ≪ N (label,t) := by
    rw [brownianConditionalValueKernel_apply]
    exact (hlabel t ht sigma hsigma).trans hVG
  have he := Kernel.withDensity_rnDeriv_eq («κ» := V) (η := N) (a := (label,t)) hac
  rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv _ _)] at he
  change (G).withDensity (V.rnDeriv N (label,t)) = V (label,t) at he
  rw [Channel.stdGaussian_eq_withDensity] at he
  change ((volume : Measure (EuclideanSpace ℝ ι)).withDensity (gaussianLebesgueWeight (ι := ι))).withDensity
    (fun x => V.rnDeriv N (label,t) x) = V (label,t) at he
  rw [← withDensity_mul volume measurable_gaussianLebesgueWeight
    (Kernel.measurable_rnDeriv_right V N (label,t))] at he
  exact he.trans (brownianConditionalValueKernel_apply hab μ Theta hTheta hK hbound lambda sigma (label,t))

/-- Real-valued version for the forward L1 operator. -/
def brownianConditionalStateDensityReal (q : H × Icc a b) (x : EuclideanSpace ℝ ι) : ℝ :=
  (brownianConditionalStateDensity hab μ Theta hTheta hK hbound lambda sigma q x).toReal

 theorem measurable_brownianConditionalStateDensityReal :
    Measurable (Function.uncurry (brownianConditionalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma)) := by
  change Measurable (fun p : (H × Icc a b) × EuclideanSpace ℝ ι =>
    (brownianConditionalStateDensity hab μ Theta hTheta hK hbound lambda sigma p.1 p.2).toReal)
  exact (measurable_brownianConditionalStateDensity hab μ Theta hTheta hK hbound lambda sigma).ennreal_toReal

/-- Every positive-time section on one good label set is genuinely L1, nonnegative,
and has integral one. No time-dependent exceptional label set is introduced. -/
 theorem brownianConditionalStateDensityReal_properties (hsigma : sigma ≠ 0) :
    ∀ᵐ label ∂μ, ∀ t : Icc a b, a < t.val →
      Integrable (brownianConditionalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma (label,t)) volume ∧
      (∫ x, brownianConditionalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma (label,t) x) = 1 ∧
      (∀ x, 0 ≤ brownianConditionalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma (label,t) x) ∧
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (fun x => ENNReal.ofReal (brownianConditionalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma (label,t) x)) =
        (κ label).map (fun p => sigma • p t) := by
  filter_upwards [brownianConditionalStateDensity_represents hab μ Theta hTheta hK hbound lambda sigma hsigma] with label hlabel
  intro t ht
  let rho := brownianConditionalStateDensity hab μ Theta hTheta hK hbound lambda sigma (label,t)
  have hm : Measurable rho :=
    (measurable_brownianConditionalStateDensity hab μ Theta hTheta hK hbound lambda sigma).of_uncurry_left
  have hmass : ∫⁻ x, rho x = 1 := by
    have he := congrArg (fun nu : Measure (EuclideanSpace ℝ ι) => nu univ) (hlabel t ht)
    have hv : Measurable (fun p : VectorPath a b ι => sigma • p t) := (ContinuousMap.measurable_eval t).const_smul sigma
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      Measure.map_apply hv MeasurableSet.univ] at he
    simpa only [preimage_univ,measure_univ] using he
  have hfinite : ∫⁻ x, rho x ≠ ⊤ := by rw [hmass]; exact ENNReal.one_ne_top
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfinite,?_,(fun _ => ENNReal.toReal_nonneg),?_⟩
  · change (∫ x, (rho x).toReal) = 1
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfinite),hmass,ENNReal.toReal_one]
  · calc
      _ = volume.withDensity rho := withDensity_congr_ae
        ((ae_lt_top hm hfinite).mono (fun x hx => ENNReal.ofReal_toReal hx.ne))
      _ = _ := hlabel t ht
end SqrtDiffusion.Diffusion


noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem integrable_scaled_test_coordinate {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (a : ℝ) (x : E) (i : ι) :
    Integrable (fun g : E => g i * f (x + a • g)) (stdGaussian E) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := compactTest_bounds hf hc
  have hi : Integrable (fun g : E => g i) (stdGaussian E) := by
    have hx : MemLp (fun g : E => g i) 2 (stdGaussian E) := by
      simpa only [EuclideanSpace.basisFun_inner,id_eq] using
        (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner (𝕜 := ℝ)
          (EuclideanSpace.basisFun ι ℝ i)
    exact hx.integrable (by norm_num)
  apply (hi.norm.mul_const C₀).mono' (by fun_prop : Continuous (fun g : E =>
    g i * f (x + a • g))).aestronglyMeasurable
  exact Eventually.of_forall fun g => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (b₀ _) (norm_nonneg _)

 theorem compactTest_scaled_stein_coordinate {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (a : ℝ) (x : E) (i : ι) :
    (∫ g : E, g i * f (x + a • g) ∂stdGaussian E) =
      a * ∫ g : E, fderiv ℝ f (x + a • g) (EuclideanSpace.basisFun ι ℝ i)
        ∂stdGaussian E := by
  classical
  have hd (g : E) : HasFDerivAt (fun w => f (x + a • w))
      (a • fderiv ℝ f (x + a • g)) g := by
    convert ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp g
      (((hasFDerivAt_id g).const_smul a).const_add x)) using 1 <;> simp [Function.comp_def]
  have h := stdGaussian_integral_coordinate_mul_of_hasFDerivAt i hd
    (integrable_compactTest_comp hf hc (by fun_prop))
    (by simpa using (integrable_compactTest_fderiv_apply hf hc (by fun_prop)
      (integrable_const (EuclideanSpace.basisFun ι ℝ i))).const_mul a)
    (integrable_scaled_test_coordinate hf hc a x i)
  simpa only [smul_apply, smul_eq_mul, integral_const_mul] using h

 theorem compactTest_scaled_stein_direction {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (a : ℝ) (x v : E) :
    (∫ g : E, ⟪v,g⟫ * f (x + a • g) ∂stdGaussian E) =
      a * ∫ g : E, fderiv ℝ f (x + a • g) v ∂stdGaussian E := by
  classical
  have heq (g : E) : ⟪v,g⟫ * f (x + a • g) =
      ∑ i, v i * (g i * f (x + a • g)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [heq, ← compactTest_fderiv_sum_coordinates f (x + a • _) v]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_scaled_test_coordinate hf hc a x i).const_mul (v i)),
    integral_finsetSum _ (fun i _ =>
      (integrable_compactTest_fderiv_apply hf hc (by fun_prop)
        (integrable_const (EuclideanSpace.basisFun ι ℝ i))).const_mul (v i)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, compactTest_scaled_stein_coordinate hf hc,
    integral_const_mul]
  ring
end SqrtDiffusion.Channel

namespace SqrtDiffusion.Simulation
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The positive source factor is exactly the directional derivative of the
actual heat average. Both integrals exist; the gap is strictly positive. -/
theorem compactTest_heatForwardFactor {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ)
    (v x : E) :
    Integrable (fun y => f y * heatForwardFactor d δ v x y) volume ∧
      (∫ g : E, fderiv ℝ f (x + Real.sqrt (2*δ) • g) v ∂stdGaussian E) =
        ∫ y, f y * heatForwardFactor d δ v x y := by
  let a := Real.sqrt (2*δ)
  let A := fun g : E => x + a • g
  let F := fun y : E => f y * (⟪v,y-x⟫/(2*δ))
  let ρ := fun y : E => ENNReal.ofReal (heatDensity d δ (y-x))
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hA : Measurable A := by fun_prop
  have hfc := hf.continuous
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hρ : Measurable ρ := ((measurable_heatDensity d).comp
    (measurable_const.prodMk (measurable_id.sub measurable_const))).ennreal_ofReal
  have hfin : ∀ᵐ y ∂(volume : Measure E), ρ y < ∞ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hρreal (y) : (ρ y).toReal = heatDensity d δ (y-x) :=
    ENNReal.toReal_ofReal (heatDensity_pos d hδ _).le
  have hmap : (stdGaussian E).map A = (volume : Measure E).withDensity ρ := by
    simpa only [A,a,ρ,heatDensity,Oracle.affineGaussianDensity,sub_zero] using
      Oracle.gaussian_affine_eq_withDensity a ha x
  have heq (g : E) : F (A g) = (⟪v,g⟫ * f (x+a • g))/a := by
    have hs : a^2 = 2*δ := Real.sq_sqrt (by positivity)
    change f (x+a • g) * (⟪v,x+a • g-x⟫/(2*δ)) = _
    rw [add_sub_cancel_left,inner_smul_right]
    field_simp [ha.ne',hδ.ne']
    rw [hs]
    ring
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hi : Integrable (fun y => f y * heatForwardFactor d δ v x y) volume := by
    apply ((integrable_heatForwardFactor_bound d hδ v x).1.norm.const_mul C₀).mono'
      ((hf.continuous.measurable.mul (measurable_heatForwardFactor d
        measurable_const measurable_const measurable_const measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      change ‖f y * heatForwardFactor d δ v x y‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (b₀ _) (norm_nonneg _)
  refine ⟨hi, ?_⟩
  have he : (∫ y, f y * heatForwardFactor d δ v x y) =
      (∫ g : E, ⟪v,g⟫ * f (x+a • g) ∂stdGaussian E)/a := by
    calc
      _ = ∫ y, (ρ y).toReal • F y := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change f y * heatForwardFactor d δ v x y = (ρ y).toReal • F y
          rw [hρreal]
          dsimp [F,heatForwardFactor]
          ring
      _ = ∫ y, F y ∂(volume : Measure E).withDensity ρ :=
        (integral_withDensity_eq_integral_toReal_smul hρ hfin F).symm
      _ = ∫ g, F (A g) ∂stdGaussian E := by
        rw [← hmap]
        exact integral_map hA.aemeasurable hF.aestronglyMeasurable
      _ = _ := by simp_rw [heq]; exact integral_div _ _
  rw [he, Channel.compactTest_scaled_stein_direction hf hc]
  exact (mul_div_cancel_left₀ _ ha.ne').symm
end SqrtDiffusion.Simulation

namespace SqrtDiffusion.Simulation
/-- Exact positive-time change of variables, including its Jacobian factor. -/
theorem rescaled_driftForwardKernel {d : ℕ} {eta s t : ℝ} (heta : 0 < eta)
    (hs : s ∈ Set.Ioo (0:ℝ) t) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z y : EuclideanSpace ℝ (Fin d)) :
    eta * driftForwardKernel d (fun u x => eta⁻¹ • f (u/eta) x) (eta*t) (eta*s) z y =
      heatForwardFactor d (eta*(t-s)) (f s z) z y := by
  have hmem : eta*s ∈ Set.Ioo (0:ℝ) (eta*t) :=
    ⟨mul_pos heta hs.1,mul_lt_mul_of_pos_left hs.2 heta⟩
  rw [driftForwardKernel,ite_eq_left hmem]
  have hdiv : eta*s/eta = s := mul_div_cancel_left₀ _ heta.ne'
  rw [hdiv, ← mul_sub]
  unfold heatForwardFactor
  rw [inner_smul_left]
  simp only [conj_trivial]
  field_simp [heta.ne']
end SqrtDiffusion.Simulation
/-! The actual positive-time conditional densities enter the original unit-diffusivity
forward operator after the explicit time change u = eta*s. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology
variable {d : ℕ} {L : Type*} [MeasurableSpace L] {T K : ℝ}
variable (hT : 0 ≤ T) (μ : Measure L) [IsProbabilityMeasure μ]
variable (Theta : Icc 0 T → L × VectorPath 0 T (Fin d) → EuclideanSpace ℝ (Fin d))
variable (hTheta : IsProgressive (brownianHistoryFiltration hT) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The same actual density, with time rescaled to the source operator convention. -/
def conditionalRescaledStateDensity (eta : ℝ) (label : L) (u : ℝ) (x : E) : ℝ :=
  brownianConditionalStateDensityReal hT μ Theta hTheta hK hbound lambda sigma
    (label, projIcc 0 T hT (u/eta)) x

/-- Genuine three-variable integrability for the actual density. The time and
coefficient rescalings are explicit; no evolution or uniqueness premise is used. -/
theorem conditionalRescaledStateDensity_forward_triple
    (hsigma : sigma ≠ 0) {eta β : ℝ} (heta : 0 < eta) (hβ : 0 ≤ β)
    (f : L → ℝ → E → E)
    (hf : ∀ label, Measurable (fun q : ℝ × E => f label q.1 q.2))
    (hfb : ∀ label u, u ∈ Icc (0:ℝ) T → ∀ x, ‖f label u x‖ ≤ β) :
    ∀ᵐ label ∂μ, ∀ t ∈ Ioc (0:ℝ) T,
      Integrable (fun q : ℝ × (E × E) =>
        conditionalRescaledStateDensity hT μ Theta hTheta hK hbound lambda sigma eta label q.1 q.2.1 *
        Simulation.driftForwardKernel d (fun u x => eta⁻¹ • f label (u/eta) x)
          (eta*t) q.1 q.2.1 q.2.2) (volume.prod (volume.prod volume)) ∧
      (∫ q : ℝ × (E × E),
        |conditionalRescaledStateDensity hT μ Theta hTheta hK hbound lambda sigma eta label q.1 q.2.1 *
        Simulation.driftForwardKernel d (fun u x => eta⁻¹ • f label (u/eta) x)
          (eta*t) q.1 q.2.1 q.2.2| ∂(volume.prod (volume.prod volume))) ≤
        (β/eta)*Real.sqrt (2*(eta*t)) := by
  filter_upwards [brownianConditionalStateDensityReal_properties hT μ Theta hTheta hK hbound
    lambda sigma hsigma] with label hlabel
  intro t ht
  have htime (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta*T)) : u/eta ∈ Ioc (0:ℝ) T :=
    ⟨div_pos hu.1 heta, (div_le_iff₀ heta).mpr (by nlinarith [hu.2])⟩
  have hproj (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta*T)) :
      0 < (projIcc 0 T hT (u/eta)).val := by
    rw [projIcc_of_mem hT ⟨(htime u hu).1.le,(htime u hu).2⟩]
    exact (htime u hu).1
  have hr : Measurable (Function.uncurry
      (conditionalRescaledStateDensity hT μ Theta hTheta hK hbound lambda sigma eta label)) := by
    change Measurable (fun q : ℝ × E => brownianConditionalStateDensityReal hT μ Theta hTheta hK hbound lambda sigma
      (label, projIcc 0 T hT (q.1/eta)) q.2)
    have hp : Measurable (fun q : ℝ × E => ((label, projIcc 0 T hT (q.1/eta)), q.2)) :=
      (measurable_const.prodMk ((continuous_projIcc (h := hT)).measurable.comp
        (measurable_fst.div_const eta))).prodMk measurable_snd
    exact Measurable.comp (g := Function.uncurry
      (brownianConditionalStateDensityReal hT μ Theta hTheta hK hbound lambda sigma))
      (f := fun q : ℝ × E => ((label, projIcc 0 T hT (q.1/eta)), q.2))
      (measurable_brownianConditionalStateDensityReal hT μ Theta hTheta hK hbound lambda sigma) hp
  have hrf (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta*T)) :=
    hlabel (projIcc 0 T hT (u/eta)) (hproj u hu)
  have hff : Measurable (fun q : Icc (0:ℝ) (eta*T) × E =>
      eta⁻¹ • f label (q.1.val/eta) q.2) :=
    ((hf label).comp ((measurable_fst.subtype_val.div_const eta).prodMk measurable_snd)).const_smul eta⁻¹
  have hffb : ∀ u ∈ Icc (0:ℝ) (eta*T), ∀ x : E,
      ‖eta⁻¹ • f label (u/eta) x‖ ≤ β/eta := by
    intro u hu x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr heta)]
    have hub : u/eta ∈ Icc (0:ℝ) T :=
      ⟨div_nonneg hu.1 heta.le,(div_le_iff₀ heta).mpr (by nlinarith [hu.2])⟩
    calc
      _ ≤ eta⁻¹ * β := mul_le_mul_of_nonneg_left (hfb label _ hub x) (inv_nonneg.mpr heta.le)
      _ = β/eta := by ring
  have h := Simulation.integrable_driftForward_triple_bound d
    (fun u x => eta⁻¹ • f label (u/eta) x)
    (H := eta*T) (t := eta*t) (β := β/eta) (M := 1)
    (mul_pos heta ht.1) (mul_le_mul_of_nonneg_left ht.2 heta.le)
    (div_nonneg hβ heta.le) (by norm_num) hff hffb
    (conditionalRescaledStateDensity hT μ Theta hTheta hK hbound lambda sigma eta label)
    hr.aestronglyMeasurable (fun u hu => (hrf u hu).1) (fun u hu => ?_)
  · simpa only [one_mul] using h
  · change (∫ x, |brownianConditionalStateDensityReal hT μ Theta hTheta hK hbound lambda sigma
        (label,projIcc 0 T hT (u/eta)) x|) ≤ 1
    simp_rw [abs_of_nonneg ((hrf u hu).2.2.1 _)]
    exact (hrf u hu).2.1.le
end SqrtDiffusion.Diffusion
/-! The literal corrector reply, with the entire stored cache retained in the label. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι L : Type*} [Fintype ι] [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ ι) (stored : L → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Exact executed program result. No averaging, cache replacement, or new path
functional is inserted into the state coefficient. -/
def correctorLabelStateDrift (label : L) (u : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (run score (correctorDriftProgram hJ s h eta R (z label) (m label) (stored label) u x)).1

 theorem measurable_correctorLabelStateDrift
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
    (hscore : Measurable (Function.uncurry score)) :
    Measurable (fun p : L × (ℝ × EuclideanSpace ℝ ι) =>
      correctorLabelStateDrift hJ s h eta R z m stored score p.1 p.2.1 p.2.2) :=
  (measurable_correctorDriftProgram_run hJ s h eta R
    (hz.comp measurable_fst) (hm.comp measurable_fst) measurable_snd.snd
    (hp.comp measurable_fst) measurable_snd.fst score hscore).fst

omit [MeasurableSpace L] in
 theorem correctorLabelStateDrift_eq_labelled {a b : ℝ} (u : ℝ)
    (ω : L × VectorPath a b ι) (x : EuclideanSpace ℝ ι) :
    correctorLabelStateDrift hJ s h eta R z m stored score ω.1 u x =
      labelledCorrectorDrift hJ s h eta R z m stored score u ω x := rfl

omit [MeasurableSpace L] in
 theorem correctorBaselineDrift_eq_label_state (u : Icc 0 (correctorClock eta h))
    (ω : L × VectorPath 0 (correctorClock eta h) ι) :
    correctorBaselineDrift hJ s h eta R z m stored score u ω =
      correctorLabelStateDrift hJ s h eta R z m stored score ω.1 u
        (correctorBrownianBaseline h eta u ω) := rfl

omit [MeasurableSpace L] in
 theorem norm_correctorLabelStateDrift_le (heta : 0 < eta) (hR : 0 ≤ R)
    (label : L) (u : ℝ) (x : EuclideanSpace ℝ ι) :
    ‖correctorLabelStateDrift hJ s h eta R z m stored score label u x‖ ≤ R :=
  correctorDriftProgram_replies_norm hJ s h eta R (z label) (m label) (stored label)
    heta hR u x (run_replies score _)

omit [MeasurableSpace L] in
 theorem correctorLabelStateDrift_offDomain (label : L) (u : ℝ)
    (hu : u ∉ Icc 0 (correctorClock eta h)) (x : EuclideanSpace ℝ ι) :
    correctorLabelStateDrift hJ s h eta R z m stored score label u x = 0 := by
  simp [correctorLabelStateDrift,run_correctorDriftProgram,hu]
end SqrtDiffusion.Algorithm.Execution

namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

/-- Actual corrector conditional density in the original unit-diffusivity clock. -/
def correctorForwardStateDensity (label : L) (u : ℝ) (x : E) : ℝ :=
  conditionalRescaledStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) eta label u x

/-- Full triple integrability for the literal clipped program, with all original
labels and stored coordinates fixed. No density evolution equation is an input. -/
theorem correctorForwardStateDensity_triple :
    ∀ᵐ label ∂μ, ∀ t ∈ Ioc (0:ℝ) (correctorClock eta h),
      Integrable (fun q : ℝ × (E × E) =>
        correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label q.1 q.2.1 *
        Simulation.driftForwardKernel d (fun u x => eta⁻¹ • D label (u/eta) x)
          (eta*t) q.1 q.2.1 q.2.2) (volume.prod (volume.prod volume)) ∧
      (∫ q : ℝ × (E × E),
        |correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label q.1 q.2.1 *
        Simulation.driftForwardKernel d (fun u x => eta⁻¹ • D label (u/eta) x)
          (eta*t) q.1 q.2.1 q.2.2| ∂(volume.prod (volume.prod volume))) ≤
        (R/eta)*Real.sqrt (2*(eta*t)) := by
  exact conditionalRescaledStateDensity_forward_triple horizon μ Θ hprog hK hbound 1
    (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) heta hR D
    (fun label => by
      have hmeas := measurable_correctorLabelStateDrift hJ s h eta R z m stored score hz hm hp hscore
      exact Measurable.comp (g := fun p : L × (ℝ × E) => D p.1 p.2.1 p.2.2)
        (f := fun q : ℝ × E => (label,q)) hmeas (measurable_const.prodMk measurable_id))
    (fun label u _ x => norm_correctorLabelStateDrift_le hJ s h eta R z m stored score heta hR label u x)
end SqrtDiffusion.Algorithm.Execution
/-! Bounded-test Fubini for the genuine integrable forward triple. -/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory ProbabilityTheory Filter
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A genuine triple-integrability proof justifies pairing the literal operator.
This is the Fubini step used by the actual conditional density consumer. -/
theorem driftForwardOperator_pairing_of_integrable
    (D : DriftFunction d) (r : ℝ → E → ℝ) (t : ℝ)
    (hi : Integrable (fun q : ℝ × (E × E) =>
      r q.1 q.2.1 * driftForwardKernel d D t q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume)))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∫ y, f y * driftForwardOperator d D r t y) =
      ∫ q : ℝ × E, r q.1 q.2 * (∫ y, f y * driftForwardKernel d D t q.1 q.2 y)
        ∂(volume.prod volume) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure E) (volume : Measure E)
  have hiA : Integrable (fun q : (ℝ × E) × E =>
      r q.1.1 q.1.2 * driftForwardKernel d D t q.1.1 q.1.2 q.2)
      ((volume.prod volume).prod volume) := hassoc.integrable_comp_of_integrable hi
  have hiF : Integrable (fun q : (ℝ × E) × E =>
      f q.2 * (r q.1.1 q.1.2 * driftForwardKernel d D t q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod volume) := by
    apply (hiA.norm.const_mul C₀).mono'
      ((hf.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hiA.aestronglyMeasurable)
    exact Eventually.of_forall fun q => by
      change ‖f q.2 * (r q.1.1 q.1.2 * driftForwardKernel d D t q.1.1 q.1.2 q.2)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (b₀ _) (norm_nonneg _)
  calc
    _ = ∫ y, ∫ q : ℝ × E, f y * (r q.1 q.2 * driftForwardKernel d D t q.1 q.2 y)
        ∂(volume.prod volume) := by
      unfold driftForwardOperator
      simp only [integral_const_mul]
    _ = ∫ q : ℝ × E, (∫ y : E, f y * (r q.1 q.2 * driftForwardKernel d D t q.1 q.2 y))
        ∂(volume.prod volume) := (integral_integral_swap hiF).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by
        change (∫ y : E, f y * (r q.1 q.2 * driftForwardKernel d D t q.1 q.2 y)) =
          r q.1 q.2 * (∫ y : E, f y * driftForwardKernel d D t q.1 q.2 y)
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by ring
end SqrtDiffusion.Simulation
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

/-- The literal forward operator pairs with the actual Gaussian directional
average, using the unchanged stored-label drift and genuine Fubini. -/
theorem correctorForwardStateDensity_pairing :
    ∀ᵐ label ∂μ, ∀ t ∈ Ioc (0:ℝ) (correctorClock eta h), ∀ (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ y, f y * Simulation.driftForwardOperator d
        (fun u x => eta⁻¹ • D label (u/eta) x)
        (correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label)
        (eta*t) y) =
      ∫ q : ℝ × E,
        correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label q.1 q.2 *
        (if q.1 ∈ Ioo (0:ℝ) (eta*t) then
          ∫ g : E, fderiv ℝ f (q.2 + Real.sqrt (2*(eta*t-q.1)) • g)
            (eta⁻¹ • D label (q.1/eta) q.2) ∂stdGaussian E else 0) ∂(volume.prod volume) := by
  filter_upwards [correctorForwardStateDensity_triple hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ] with label hlabel
  intro t ht f hf hc
  rw [Simulation.driftForwardOperator_pairing_of_integrable _ _ _ (hlabel t ht).1 hf hc]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    by_cases hu : q.1 ∈ Ioo (0:ℝ) (eta*t)
    · simp only [Simulation.driftForwardKernel,hu,ite_true]
      rw [← (Simulation.compactTest_heatForwardFactor hf hc (sub_pos.mpr hu.2)
        (eta⁻¹ • D label (q.1/eta) q.2) q.2).2]
    · simp only [Simulation.driftForwardKernel,hu,ite_false,mul_zero,integral_zero]
end SqrtDiffusion.Algorithm.Execution
/-! Actual conditional path-to-state transport for bounded measurable tests. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology
variable {ι L : Type*} [Fintype ι] [MeasurableSpace L] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure L) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → L × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "E" => EuclideanSpace ℝ ι
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "κ" => condDistrib (Prod.snd : L × VectorPath a b ι → VectorPath a b ι) Prod.fst Q
local notation "ρ" => brownianConditionalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma

/-- One good label set works for every positive time and every bounded measurable
state test. Both sides are genuine integrable functions of the original laws. -/
theorem brownianConditionalStateDensityReal_integral (hsigma : sigma ≠ 0) :
    ∀ᵐ label ∂μ, ∀ t : Icc a b, a < t.val → ∀ (F : E → ℝ),
      Measurable F → ∀ C : ℝ, (∀ x, ‖F x‖ ≤ C) →
      Integrable (fun p : VectorPath a b ι => F (sigma • p t)) (κ label) ∧
      Integrable (fun x => ρ (label,t) x * F x) volume ∧
      (∫ p, F (sigma • p t) ∂κ label) = ∫ x, ρ (label,t) x * F x := by
  filter_upwards [brownianConditionalStateDensityReal_properties hab μ Theta hTheta hK hbound lambda sigma hsigma]
    with label hlabel
  intro t ht F hF C hC
  obtain ⟨hiρ,hmass,hpos,hrep⟩ := hlabel t ht
  have hval : Measurable (fun p : VectorPath a b ι => sigma • p t) :=
    (ContinuousMap.measurable_eval t).const_smul sigma
  have hiF : Integrable (fun p : VectorPath a b ι => F (sigma • p t)) (κ label) :=
    (integrable_const C).mono' (hF.comp hval).aestronglyMeasurable
      (Eventually.of_forall fun p => hC _)
  have hmρ : Measurable (ρ (label,t)) :=
    (measurable_brownianConditionalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma).of_uncurry_left
  have hiρF : Integrable (fun x => ρ (label,t) x * F x) volume := by
    apply (hiρ.norm.mul_const C).mono' (hmρ.mul hF).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖ρ (label,t) x * F x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  refine ⟨hiF,hiρF,?_⟩
  calc
    _ = ∫ x, F x ∂(κ label).map (fun p => sigma • p t) :=
      (integral_map hval.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ x, F x ∂(volume : Measure E).withDensity
        (fun x => ENNReal.ofReal (ρ (label,t) x)) := by rw [hrep]
    _ = ∫ x, (ENNReal.ofReal (ρ (label,t) x)).toReal • F x :=
      integral_withDensity_eq_integral_toReal_smul hmρ.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F
    _ = _ := by simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
end SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

/-- The actual literal drift tested against the heat-evolved gradient. -/
def correctorHeatDriftAverage (f : E → ℝ) (label : L) (t u : ℝ) (x : E) : ℝ :=
  ∫ g : E, fderiv ℝ f (x + Real.sqrt (2*(eta*(t-u))) • g) (D label u x) ∂stdGaussian E

include hz hm hp hscore in
 theorem measurable_correctorHeatDriftAverage {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (label : L) (t : ℝ) :
    Measurable (fun q : ℝ × E => correctorHeatDriftAverage hJ s h eta R z m stored score f label t q.1 q.2) := by
  have hd := Channel.continuous_compactTest_fderiv hf
  have hD : Measurable (fun q : ℝ × E => D label q.1 q.2) := by
    exact Measurable.comp (g := fun p : L × (ℝ × E) => D p.1 p.2.1 p.2.2)
      (f := fun q : ℝ × E => (label,q))
      (measurable_correctorLabelStateDrift hJ s h eta R z m stored score hz hm hp hscore)
      (measurable_const.prodMk measurable_id)
  have hpos : Measurable (fun q : (ℝ × E) × E =>
      q.1.2 + Real.sqrt (2*(eta*(t-q.1.1))) • q.2) := by fun_prop
  have happ : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hmF : Measurable (fun q : (ℝ × E) × E =>
      fderiv ℝ f (q.1.2 + Real.sqrt (2*(eta*(t-q.1.1))) • q.2) (D label q.1.1 q.1.2)) :=
    happ.measurable.comp ((hd.measurable.comp hpos).prodMk (hD.comp measurable_fst))
  exact hmF.stronglyMeasurable.integral_prod_right'.measurable

include heta hR in
omit [MeasurableSpace L] in
 theorem norm_correctorHeatDriftAverage_le {f : E → ℝ} {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (hC0 : 0 ≤ C)
    (label : L) (t u : ℝ) (x : E) :
    ‖correctorHeatDriftAverage hJ s h eta R z m stored score f label t u x‖ ≤ C*R := by
  change ‖∫ g : E, fderiv ℝ f (x + Real.sqrt (2*(eta*(t-u))) • g) (D label u x) ∂stdGaussian E‖ ≤ C*R
  apply (norm_integral_le_of_norm_le_const (μ := stdGaussian E) (C := C*R) ?_).trans_eq
    (by simp)
  exact Eventually.of_forall fun g =>
    ((fderiv ℝ f (x + Real.sqrt (2*(eta*(t-u))) • g)).le_opNorm _).trans
      (mul_le_mul (hC _) (norm_correctorLabelStateDrift_le hJ s h eta R z m stored score heta hR label u x)
        (norm_nonneg _) hC0)
end SqrtDiffusion.Algorithm.Execution
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
/-- Actual physical-time state density, before the explicit eta time change. -/
def correctorStateDensity (label : L) (u : Icc 0 (correctorClock eta h)) (x : E) : ℝ :=
  brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) (label,u) x

/-- Path-to-state transport of the literal drift/heat-gradient test, with genuine
integrability on both sides and one common good-label set. -/
theorem correctorHeatDriftAverage_state_transport :
    ∀ᵐ label ∂μ, ∀ u : Icc 0 (correctorClock eta h), 0 < u.val → ∀ t : ℝ,
      ∀ (f : E → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (fun p => correctorHeatDriftAverage hJ s h eta R z m stored score f label t u (Y u (label,p))) (κ label) ∧
      Integrable (fun x => correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label u x *
        correctorHeatDriftAverage hJ s h eta R z m stored score f label t u x) volume ∧
      (∫ p, correctorHeatDriftAverage hJ s h eta R z m stored score f label t u (Y u (label,p)) ∂κ label) =
        ∫ x, correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label u x *
          correctorHeatDriftAverage hJ s h eta R z m stored score f label t u x := by
  filter_upwards [brownianConditionalStateDensityReal_integral horizon μ Θ hprog hK hbound 1
    (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label hlabel
  intro u hu t f hf hc
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hmA : Measurable (fun x : E => correctorHeatDriftAverage hJ s h eta R z m stored score f label t u x) := by
    exact Measurable.comp (g := fun q : ℝ × E => correctorHeatDriftAverage hJ s h eta R z m stored score f label t q.1 q.2)
      (f := fun x : E => (u.val,x))
      (measurable_correctorHeatDriftAverage hJ s h eta R z m stored score hz hm hp hscore hf label t)
      (measurable_const.prodMk measurable_id)
  exact hlabel u hu _ hmA (C₁*R)
    (fun x => norm_correctorHeatDriftAverage_le hJ s h eta R z m stored score heta hR b₁ h₁ label t u x)
end SqrtDiffusion.Algorithm.Execution
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
open SqrtDiffusion.Diffusion.ProgressiveAverage
include heta hh in
omit [MeasurableSpace L] in
 theorem correctorBaselineDrift_intervalZero_eq (u : ℝ)
    (ω : L × VectorPath 0 (correctorClock eta h) (Fin d)) :
    intervalZero (correctorBaselineDrift hJ s h eta R z m stored score) u ω =
      D ω.1 u (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u ω) := by
  by_cases hu : u ∈ Icc 0 (correctorClock eta h)
  · rw [intervalZero, dite_eq_left hu, correctorBaselineDrift_eq_label_state]
    simp only [brownianScaledExtendedValue,projIcc_of_mem horizon hu,
      correctorBrownianBaseline,brownianValue]
  · rw [intervalZero_of_not_mem _ hu]
    exact (correctorLabelStateDrift_offDomain hJ s h eta R z m stored score ω.1 u hu _).symm

include hR hz hm hp hscore in
 theorem correctorMildDriftTerm_eq_average {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (t : Icc 0 (correctorClock eta h))
    (ω : L × VectorPath 0 (correctorClock eta h) (Fin d)) :
    correctorMildDriftTerm hJ s h eta R z m stored score heta hh f ⟨0,le_rfl,horizon⟩ t ω =
      ∫ u in Icc (0:ℝ) t.val,
        correctorHeatDriftAverage hJ s h eta R z m stored score f ω.1 t u
          (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u ω) := by
  have hs : Real.sqrt (2*eta)^2/2 = eta := by rw [Real.sq_sqrt (by positivity)]; ring
  have hi := integrable_stability_gradient horizon Θ hprog hK hbound 1 (Real.sqrt (2*eta))
    hf hc ⟨0,le_rfl,horizon⟩ t ω
  simp only [hs,brownianTiltedDriftOnTime,mul_one,
    ← correctorBaselineDrift_zeroExtension hJ s h eta R z m stored score heta] at hi
  unfold correctorMildDriftTerm
  rw [integral_prod _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    simp only [correctorHeatDriftAverage,correctorBaselineDrift_intervalZero_eq hJ s h eta R z m stored score heta hh]

 theorem correctorMildDriftTerm_conditional_fubini {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (label : L) (t : Icc 0 (correctorClock eta h)) :
    (∫ p, correctorMildDriftTerm hJ s h eta R z m stored score heta hh f ⟨0,le_rfl,horizon⟩ t (label,p) ∂κ label) =
      ∫ u in Icc (0:ℝ) t.val, ∫ p,
        correctorHeatDriftAverage hJ s h eta R z m stored score f label t u
          (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u (label,p)) ∂κ label := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hX : Measurable (fun q : ℝ × VectorPath 0 (correctorClock eta h) (Fin d) =>
      brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) q.1 (label,q.2)) :=
    (measurable_brownianScaledExtendedValue horizon (Real.sqrt (2*eta))).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hmA := (measurable_correctorHeatDriftAverage hJ s h eta R z m stored score hz hm hp hscore hf label t).comp
    (measurable_fst.prodMk hX)
  have hi : Integrable (fun q : ℝ × VectorPath 0 (correctorClock eta h) (Fin d) =>
      correctorHeatDriftAverage hJ s h eta R z m stored score f label t q.1
        (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) q.1 (label,q.2)))
      ((volume.restrict (Icc (0:ℝ) t.val)).prod (κ label)) :=
    (integrable_const (C₁*R)).mono' hmA.aestronglyMeasurable
      (Eventually.of_forall fun q => norm_correctorHeatDriftAverage_le hJ s h eta R z m stored score heta hR b₁ h₁ label t q.1 _)
  simp_rw [correctorMildDriftTerm_eq_average hJ s h eta R z m stored score heta hh hR hz hm hp hscore hf hc]
  exact (integral_integral_swap hi).symm
/-- The actual conditional mild drift term is transported to the genuine
positive-time state densities. The open interval removes only null endpoints. -/
theorem correctorMildDriftTerm_state_transport :
    ∀ᵐ label ∂μ, ∀ (t : Icc 0 (correctorClock eta h)) (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ p, correctorMildDriftTerm hJ s h eta R z m stored score heta hh f ⟨0,le_rfl,horizon⟩ t (label,p) ∂κ label) =
        ∫ u in Ioo (0:ℝ) t.val, ∫ x,
          correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label (projIcc 0 (correctorClock eta h) horizon u) x *
          correctorHeatDriftAverage hJ s h eta R z m stored score f label t u x := by
  filter_upwards [correctorHeatDriftAverage_state_transport hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
    with label hlabel
  intro t f hf hc
  rw [correctorMildDriftTerm_conditional_fubini hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ hf hc,
    integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hU : u ∈ Icc (0:ℝ) (correctorClock eta h) := ⟨hu.1.le,hu.2.le.trans t.property.2⟩
  have hv := hlabel ⟨u,hU⟩ hu.1 t f hf hc
  simpa only [correctorBrownianBaseline,brownianValue,brownianScaledExtendedValue,
    projIcc_of_mem horizon hU] using hv.2.2

end SqrtDiffusion.Algorithm.Execution

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
/-- The actual conditional state density satisfies the weak mild identity.
This uses the literal clipped corrector field and exact diffusivity eta. -/
theorem correctorStateDensity_weak_mild :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), 0 < t.val → ∀ (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ x, correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label t x * f x) =
        Channel.heatCompactTest f (eta*t.val) 0 +
          ∫ u in Ioo (0:ℝ) t.val, ∫ x,
            correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label (projIcc 0 (correctorClock eta h) horizon u) x *
            correctorHeatDriftAverage hJ s h eta R z m stored score f label t u x := by
  filter_upwards [corrector_conditional_mild_all_times_tests hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    correctorMildDriftTerm_state_transport hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    brownianConditionalStateDensityReal_integral horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label hmild hdrift hstate
  intro t ht f hf hc
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hl := (hstate t ht f hf.continuous.measurable C₀ b₀).2.2
  calc
    _ = ∫ p, f (Y t (label,p)) ∂κ label := hl.symm
    _ = _ := (hmild t f hf hc).trans (congrArg
      (fun v => Channel.heatCompactTest f (eta*t.val) 0 + v) (hdrift t f hf hc))
end SqrtDiffusion.Algorithm.Execution
/-! Bounded-test Fubini for the genuine integrable forward triple. -/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory ProbabilityTheory Filter
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integrable_forwardTest_pairing
    (D : DriftFunction d) (r : ℝ → E → ℝ) (t : ℝ)
    (hi : Integrable (fun q : ℝ × (E × E) =>
      r q.1 q.2.1 * driftForwardKernel d D t q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume)))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (fun q : ℝ × E => r q.1 q.2 *
      (∫ y, f y * driftForwardKernel d D t q.1 q.2 y)) (volume.prod volume) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure E) (volume : Measure E)
  have hiA : Integrable (fun q : (ℝ × E) × E =>
      r q.1.1 q.1.2 * driftForwardKernel d D t q.1.1 q.1.2 q.2)
      ((volume.prod volume).prod volume) := hassoc.integrable_comp_of_integrable hi
  have hiF : Integrable (fun q : (ℝ × E) × E =>
      f q.2 * (r q.1.1 q.1.2 * driftForwardKernel d D t q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod volume) := by
    apply (hiA.norm.const_mul C₀).mono'
      ((hf.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hiA.aestronglyMeasurable)
    exact Eventually.of_forall fun q => by
      change ‖f q.2 * (r q.1.1 q.1.2 * driftForwardKernel d D t q.1.1 q.1.2 q.2)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (b₀ _) (norm_nonneg _)
  apply hiF.integral_prod_left.congr
  exact Eventually.of_forall fun q => by
    change (∫ y : E, f y * (r q.1 q.2 * driftForwardKernel d D t q.1 q.2 y)) =
      r q.1 q.2 * (∫ y : E, f y * driftForwardKernel d D t q.1 q.2 y)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring

private theorem integrable_forwardOperator_of_triple
    (D : DriftFunction d) (r : ℝ → E → ℝ) (t : ℝ)
    (hi : Integrable (fun q : ℝ × (E × E) =>
      r q.1 q.2.1 * driftForwardKernel d D t q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume))) :
    Integrable (driftForwardOperator d D r t) volume :=
  ((measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E)
    (volume : Measure E)).integrable_comp_of_integrable hi).integral_prod_right
end SqrtDiffusion.Simulation
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
/-- The exact already-integrated Gaussian test in the source's normalized clock. -/
def correctorForwardTestIntegrand (f : E → ℝ) (label : L) (t : ℝ) (q : ℝ × E) : ℝ :=
  correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label q.1 q.2 *
    (if q.1 ∈ Ioo (0:ℝ) (eta*t) then
      ∫ g : E, fderiv ℝ f (q.2 + Real.sqrt (2*(eta*t-q.1)) • g)
        (eta⁻¹ • D label (q.1/eta) q.2) ∂stdGaussian E else 0)

/-- Exact clock conversion, including its Jacobian, before any integration. -/
theorem correctorForwardTestIntegrand_time_change (f : E → ℝ) (label : L) (t u : ℝ) (x : E) :
    eta * correctorForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t (eta*u,x) =
      if u ∈ Ioo (0:ℝ) t then
        correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label (projIcc 0 (correctorClock eta h) horizon u) x *
        correctorHeatDriftAverage hJ s h eta R z m stored score f label t u x else 0 := by
  have he : eta*u ∈ Ioo (0:ℝ) (eta*t) ↔ u ∈ Ioo (0:ℝ) t := by
    constructor
    · intro hu; exact ⟨(mul_pos_iff_of_pos_left heta).mp hu.1,(mul_lt_mul_iff_right₀ heta).mp hu.2⟩
    · intro hu; exact ⟨mul_pos heta hu.1,mul_lt_mul_of_pos_left hu.2 heta⟩
  by_cases hu : u ∈ Ioo (0:ℝ) t
  · simp only [correctorForwardTestIntegrand,he,hu,ite_true,
      correctorForwardStateDensity,conditionalRescaledStateDensity,
      mul_div_cancel_left₀ _ heta.ne',correctorStateDensity,correctorHeatDriftAverage,
      ← mul_sub, map_smul,smul_eq_mul,integral_const_mul]
    field_simp [heta.ne']
  · simp only [correctorForwardTestIntegrand,he,hu,ite_false,mul_zero]

/-- The preceding exact Jacobian identity transports the full forward pairing. -/
theorem correctorForwardTestIntegrand_integral_time_change
    (f : E → ℝ) (label : L) (t : ℝ)
    (hi : Integrable (correctorForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t)
      (volume.prod volume)) :
    (∫ q : ℝ × E, correctorForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t q ∂(volume.prod volume)) =
      ∫ u in Ioo (0:ℝ) t, ∫ x,
        correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label (projIcc 0 (correctorClock eta h) horizon u) x *
        correctorHeatDriftAverage hJ s h eta R z m stored score f label t u x := by
  let F := correctorForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t
  have hchange : (∫ u : ℝ, ∫ x : E, F (u,x)) = ∫ u : ℝ, eta * (∫ x : E, F (eta*u,x)) := by
    have he := Measure.integral_comp_mul_left (fun u : ℝ => ∫ x : E, F (u,x)) eta
    simp only [abs_of_pos (inv_pos.mpr heta),smul_eq_mul] at he
    rw [integral_const_mul]
    calc
      _ = eta * (eta⁻¹ * (∫ u : ℝ, ∫ x : E, F (u,x))) := by
        rw [← mul_assoc,mul_inv_cancel₀ heta.ne',one_mul]
      _ = _ := congrArg (fun v => eta*v) he.symm
  rw [integral_prod _ hi,hchange]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    change eta * (∫ x : E, F (eta*u,x)) = _
    rw [← integral_const_mul]
    simp_rw [show ∀ x, eta * F (eta*u,x) = _ from fun x =>
      correctorForwardTestIntegrand_time_change hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t u x]
    by_cases hu : u ∈ Ioo (0:ℝ) t <;> simp [hu]
end SqrtDiffusion.Algorithm.Execution
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
theorem correctorForwardTestIntegrand_integrable :
    ∀ᵐ label ∂μ, ∀ t ∈ Ioc (0:ℝ) (correctorClock eta h), ∀ (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (correctorForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t)
        (volume.prod volume) := by
  filter_upwards [correctorForwardStateDensity_triple hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
    with label hlabel
  intro t ht f hf hc
  apply (Simulation.integrable_forwardTest_pairing _ _ _ (hlabel t ht).1 hf hc).congr
  exact Eventually.of_forall fun q => by
    unfold correctorForwardTestIntegrand
    by_cases hu : q.1 ∈ Ioo (0:ℝ) (eta*t)
    · simp only [Simulation.driftForwardKernel,hu,ite_true]
      rw [← (Simulation.compactTest_heatForwardFactor hf hc (sub_pos.mpr hu.2)
        (eta⁻¹ • D label (q.1/eta) q.2) q.2).2]
    · simp only [Simulation.driftForwardKernel,hu,ite_false,mul_zero,integral_zero]

theorem correctorForwardOperator_pairing_physical_time :
    ∀ᵐ label ∂μ, ∀ t ∈ Ioc (0:ℝ) (correctorClock eta h), ∀ (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ y, f y * Simulation.driftForwardOperator d (fun u x => eta⁻¹ • D label (u/eta) x)
        (correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label) (eta*t) y) =
      ∫ u in Ioo (0:ℝ) t, ∫ x,
        correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label (projIcc 0 (correctorClock eta h) horizon u) x *
        correctorHeatDriftAverage hJ s h eta R z m stored score f label t u x := by
  filter_upwards [correctorForwardStateDensity_pairing hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    correctorForwardTestIntegrand_integrable hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
    with label hpair hint
  intro t ht f hf hc
  rw [hpair t ht f hf hc]
  exact correctorForwardTestIntegrand_integral_time_change hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t
    (hint t ht f hf hc)

/-- Weak evolution expressed in the literal original forward operator after the
exact eta clock conversion. No Volterra uniqueness hypothesis is used. -/
theorem correctorStateDensity_weak_forward_operator :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), 0 < t.val → ∀ (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ x, correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label t x * f x) =
        Channel.heatCompactTest f (eta*t.val) 0 +
          ∫ y, f y * Simulation.driftForwardOperator d (fun u x => eta⁻¹ • D label (u/eta) x)
            (correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label) (eta*t.val) y := by
  filter_upwards [correctorStateDensity_weak_mild hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    correctorForwardOperator_pairing_physical_time hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
    with label hmild hpair
  intro t ht f hf hc
  rw [hmild t ht f hf hc, hpair t ⟨ht,t.property.2⟩ f hf hc]
end SqrtDiffusion.Algorithm.Execution
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integrable_heatDensity {r : ℝ} (hr : 0 < r) :
    Integrable (heatDensity d r) volume := by
  have hm : Measurable (heatDensity d r) := (measurable_heatDensity d).of_uncurry_left
  have he := congrArg (fun ν : Measure E => ν Set.univ) (heatGaussian_eq_withDensity d hr)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  simp only [Set.preimage_univ,measure_univ] at he
  have hi := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable
    (show (∫⁻ x, ENNReal.ofReal (heatDensity d r x)) ≠ ⊤ by rw [← he]; exact ENNReal.one_ne_top)
  simpa only [ENNReal.toReal_ofReal (heatDensity_pos d hr _).le] using hi

private theorem heatCompactTest_eq_heatDensity {f : E → ℝ} (hf : Measurable f)
    {r : ℝ} (hr : 0 < r) :
    Channel.heatCompactTest f r 0 = ∫ x, heatDensity d r x * f x := by
  have hm : Measurable (fun x => ENNReal.ofReal (heatDensity d r x)) :=
    (measurable_heatDensity d).of_uncurry_left.ennreal_ofReal
  calc
    _ = ∫ g : E, f (Real.sqrt (2*r) • g) ∂stdGaussian E := by
      simp only [Channel.heatCompactTest,Channel.gaussianScaleCompactTest,zero_add]
    _ = ∫ x, f x ∂(stdGaussian E).map (fun g => Real.sqrt (2*r) • g) :=
      (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂(volume : Measure E).withDensity (fun x => ENNReal.ofReal (heatDensity d r x)) := by
      rw [heatGaussian_eq_withDensity d hr]
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (heatDensity_pos d hr _).le,smul_eq_mul]
end SqrtDiffusion.Simulation
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
 theorem correctorForwardStateDensity_rescale (label : L)
    (t : Icc 0 (correctorClock eta h)) (x : E) :
    correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label (eta*t.val) x =
      correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label t x := by
  simp only [correctorForwardStateDensity,conditionalRescaledStateDensity,correctorStateDensity,
    mul_div_cancel_left₀ _ heta.ne',projIcc_of_mem horizon t.property]

/-- The actual retained-label density obeys the literal forward Volterra equation
in the eta-normalized clock. Smooth-test determination supplies spatial AE equality;
no mild-equation oracle or uniqueness hypothesis is present. -/
theorem correctorForwardStateDensity_equation :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), 0 < t.val → ∀ᵐ x ∂(volume : Measure E),
      correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label (eta*t.val) x =
        Simulation.heatDensity d (eta*t.val) x +
          Simulation.driftForwardOperator d (fun u y => eta⁻¹ • D label (u/eta) y)
            (correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label) (eta*t.val) x := by
  filter_upwards [correctorStateDensity_weak_forward_operator hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    brownianConditionalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),
    correctorForwardStateDensity_triple hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
    with label hweak hdensity htriple
  intro t ht
  simp only [correctorForwardStateDensity_rescale hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
  let rho := correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label t
  let O := Simulation.driftForwardOperator d (fun u y => eta⁻¹ • D label (u/eta) y)
    (correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label) (eta*t.val)
  have hiρ : Integrable rho volume := (hdensity t ht).1
  have hiO : Integrable O volume := Simulation.integrable_forwardOperator_of_triple _ _ _
    (htriple t ⟨ht,t.property.2⟩).1
  have hiH : Integrable (Simulation.heatDensity d (eta*t.val)) volume :=
    Simulation.integrable_heatDensity (mul_pos heta ht)
  apply ae_eq_of_integral_contDiff_smul_eq hiρ.locallyIntegrable (hiH.add hiO).locallyIntegrable
  intro g hg hgc
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hg2 hgc
  have hiHg := hiH.bdd_mul hg2.continuous.aestronglyMeasurable (Eventually.of_forall b₀)
  have hiOg := hiO.bdd_mul hg2.continuous.aestronglyMeasurable (Eventually.of_forall b₀)
  change (∫ x, g x * rho x) = ∫ x, g x * (Simulation.heatDensity d (eta*t.val) x + O x)
  simp_rw [mul_add]
  rw [integral_add hiHg hiOg]
  have he := hweak t ht g hg2 hgc
  rw [Simulation.heatCompactTest_eq_heatDensity hg2.continuous.measurable (mul_pos heta ht)] at he
  simpa only [rho,O,mul_comm] using he
end SqrtDiffusion.Algorithm.Execution

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation

private lemma cons_snoc_prefix {E : Type*} (n : ℕ) (x z y : E) (p : Fin n → E)
    (k : Fin (n+2)) :
    (Fin.cons x (Fin.snoc (Fin.snoc p z) y) : Fin (n+3) → E) k.castSucc =
      (Fin.cons x (Fin.snoc p z) : Fin (n+2) → E) k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]

/-- Appending the final internal state splits off the literal last heat factor. -/
theorem bridgeChainDensity_snoc (d n : ℕ) (h u : ℝ)
    (x z y : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ) (p : BridgePoints d n) :
    bridgeChainDensity d (n+1) h x y (Fin.snoc t u) (Fin.snoc p z) =
      bridgeChainDensity d n u x z t p * heatDensity d (h-u) (y-z) := by
  rw [bridgeChainDensity_eq_prod, bridgeChainDensity_eq_prod, Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    simp only [bridgeGrid, bridgeCompletePoints, Fin.succ_castSucc,
      cons_snoc_prefix]
  · simp only [bridgeGrid, bridgeCompletePoints, cons_snoc_prefix]
    simp

/-- The final coordinate retains the open-time guard, including order zero. -/
theorem orderedTimes_snoc_iff (n : ℕ) (h u : ℝ) (t : Fin n → ℝ) :
    Fin.snoc t u ∈ orderedTimes (n+1) h ↔
      t ∈ orderedTimes n u ∧ u ∈ Ioo (0:ℝ) h := by
  constructor
  · intro ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      simpa using ht.1 (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · intro j
      exact ⟨by simpa using (ht.2 j.castSucc).1,
        by simpa using ht.1 (Fin.castSucc_lt_last j)⟩
    · simpa using ht.2 (Fin.last n)
  · rintro ⟨ht, hu⟩
    refine ⟨?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · refine Fin.lastCases ?_ (fun l => ?_) i
        · intro hij; simp only [Fin.lt_def, Fin.val_last] at hij; omega
        · intro _; simpa using (ht.2 l).2
      · refine Fin.lastCases ?_ (fun l => ?_) i
        · intro hij; simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij; omega
        · intro hij; simpa using ht.1 (by simpa using hij)
    · intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa using hu
      · simpa using And.intro (ht.2 k).1 ((ht.2 k).2.trans hu.2)

/-- The exact signed integrand splits at its last time and internal state. -/
theorem driftCorrectionIntegrand_snoc (d n : ℕ) (f : DriftFunction d) (h u : ℝ)
    (x z y : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ) (p : BridgePoints d n) :
    driftCorrectionIntegrand d (n+1) f h x (y, Fin.snoc t u, Fin.snoc p z) =
      driftCorrectionIntegrand d n f u x (z,t,p) * driftForwardKernel d f h u z y := by
  by_cases ht : t ∈ orderedTimes n u
  · by_cases hu : u ∈ Ioo (0:ℝ) h
    · rw [driftCorrectionIntegrand, ite_eq_left ((orderedTimes_snoc_iff n h u t).mpr ⟨ht,hu⟩),
        driftCorrectionIntegrand, ite_eq_left ht, driftForwardKernel, ite_eq_left hu,
        bridgeChainDensity_snoc, Fin.prod_univ_castSucc]
      have hp : (∏ j : Fin n,
          ⟪f ((Fin.snoc t u : Fin (n+1) → ℝ) j.castSucc) ((Fin.snoc p z : Fin (n+1) → EuclideanSpace ℝ (Fin d)) j.castSucc),
            (Fin.snoc (Fin.snoc p z) y : Fin (n+2) → EuclideanSpace ℝ (Fin d)) j.castSucc.succ - (Fin.snoc p z : Fin (n+1) → EuclideanSpace ℝ (Fin d)) j.castSucc⟫ /
            (2 * forwardGap (n+1) h (Fin.snoc t u : Fin (n+1) → ℝ) j.castSucc)) =
          ∏ j : Fin n, ⟪f (t j) (p j), (Fin.snoc p z : Fin (n+1) → EuclideanSpace ℝ (Fin d)) j.succ-p j⟫ /
            (2 * forwardGap n u t j) := by
        apply Finset.prod_congr rfl
        intro j _
        simp only [forwardGap, nextTime, Fin.succ_castSucc, Fin.snoc_castSucc]
      rw [hp]
      simp only [forwardGap, nextTime, Fin.snoc_last, Fin.succ_last]
      unfold heatForwardFactor
      ring
    · simp [driftCorrectionIntegrand, orderedTimes_snoc_iff, ht, hu, driftForwardKernel]
  · simp [driftCorrectionIntegrand, orderedTimes_snoc_iff, ht]

end SqrtDiffusion.Simulation
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Simulation

private theorem volume_preserving_snoc_general (E : Type*) [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] (n : ℕ) :
    MeasurePreserving (fun q : E × (Fin n → E) => (Fin.snoc q.2 q.1 : Fin (n+1) → E))
      volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E) (Fin.last n)).symm
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_last, cast_eq, Equiv.coe_fn_mk] using h

private theorem volume_preserving_shuffle
    (A B C D : Type*) [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] [SigmaFinite (volume : Measure D)] :
    MeasurePreserving (fun q : (A×B)×(C×D) => ((q.1.1,q.2.1),(q.1.2,q.2.2)))
      volume volume := by
  have h1 := measurePreserving_prodAssoc (volume : Measure A) (volume : Measure B)
    (volume : Measure (C×D))
  have h2 := (MeasurePreserving.id (volume : Measure A)).prod
    (volume_preserving_prodAssoc (α₁ := B) (β₁ := C) (γ₁ := D)).symm
  have h3 := (MeasurePreserving.id (volume : Measure A)).prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure B)) (ν := (volume : Measure C))).prod
      (MeasurePreserving.id (volume : Measure D)))
  have h4 := (MeasurePreserving.id (volume : Measure A)).prod
    (volume_preserving_prodAssoc (α₁ := C) (β₁ := B) (γ₁ := D))
  have h5 := (volume_preserving_prodAssoc (α₁ := A) (β₁ := C) (γ₁ := B×D)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private theorem correction_last_transport (d n : ℕ) :
    MeasurePreserving
      (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ((Fin n → ℝ) × BridgePoints d n) =>
        ((Fin.snoc q.2.1 q.1.1 : Fin (n+1) → ℝ),
          (Fin.snoc q.2.2 q.1.2 : BridgePoints d (n+1)))) volume volume := by
  exact ((volume_preserving_snoc_general ℝ n).prod
    (volume_preserving_snoc_general (EuclideanSpace ℝ (Fin d)) n)).comp
      (volume_preserving_shuffle ℝ (EuclideanSpace ℝ (Fin d))
        (Fin n → ℝ) (BridgePoints d n))

/-- Genuine endpoint sections permit the exact last-coordinate Fubini split. -/
theorem driftSignedEndpointCorrection_succ (d n : ℕ) (f : DriftFunction d)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hb : ∀ u ∈ Icc (0:ℝ) h, ∀ z, ‖f u z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      driftSignedEndpointCorrection d (n+1) f h x y =
        driftForwardOperator d f (fun u z => driftSignedEndpointCorrection d n f u x z) h y := by
  filter_upwards [driftCorrection_sections_integrable_ae d (n+1) f hh hβ hf hb x] with y hi
  let F := fun q : (Fin (n+1) → ℝ) × BridgePoints d (n+1) =>
    driftCorrectionIntegrand d (n+1) f h x (y,q)
  have hm := correction_last_transport d n
  have hc := hm.integrable_comp_of_integrable hi
  have he := integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable F (Measure.map _ volume) from hm.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hm.map_eq] at he
  change (∫ q, F q ∂volume) = _
  rw [he]
  change (∫ q : (ℝ × EuclideanSpace ℝ (Fin d)) × ((Fin n → ℝ) × BridgePoints d n), F (Fin.snoc q.2.1 q.1.1, Fin.snoc q.2.2 q.1.2)
    ∂volume.prod volume) = _
  dsimp only [F]
  simp only [Function.comp_def] at hc
  rw [integral_prod _ hc]
  unfold driftForwardOperator
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun q => by
    simp only [driftCorrectionIntegrand_snoc]
    rw [integral_mul_const]
    rfl)

end SqrtDiffusion.Simulation

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation

/-- Joint time/endpoint measurability of the literal correction, without selecting L1 representatives. -/
theorem measurable_driftSignedEndpointCorrection (d n : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      driftSignedEndpointCorrection d n f q.1 x q.2) := by
  have hguard : MeasurableSet {q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      ((Fin n → ℝ) × BridgePoints d n) | q.2.1 ∈ orderedTimes n q.1.1} := by
    change MeasurableSet {q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      ((Fin n → ℝ) × BridgePoints d n) |
      (∀ i j, i < j → q.2.1 i < q.2.1 j) ∧ ∀ j, 0 < q.2.1 j ∧ q.2.1 j < q.1.1}
    simp only [ofPred_and, ofPred_forall]
    apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop)
    · exact MeasurableSet.iInter fun j =>
        (measurableSet_lt measurable_const (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) (by fun_prop))
  have hi : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
      ((Fin n → ℝ) × BridgePoints d n) =>
      driftCorrectionIntegrand d n f q.1.1 x (q.1.2,q.2)) := by
    unfold driftCorrectionIntegrand
    apply Measurable.ite hguard _ measurable_const
    apply (measurable_bridgeChainDensity d n measurable_fst.fst measurable_const
      measurable_fst.snd measurable_snd.fst measurable_snd.snd).mul
    apply Finset.measurable_prod
    intro j _
    have hm : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        ((Fin n → ℝ) × BridgePoints d n) =>
        (Fin.snoc q.2.2 q.1.2 : Fin (n+1) → EuclideanSpace ℝ (Fin d)) j.succ) := by
      simp only [Fin.snoc, cast_eq]
      split_ifs <;> fun_prop
    have hd : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        ((Fin n → ℝ) × BridgePoints d n) => 2 * forwardGap n q.1.1 q.2.1 j) := by
      unfold forwardGap nextTime
      simp only [Fin.snoc, cast_eq]
      split_ifs <;> fun_prop
    exact ((hf.comp (((measurable_pi_apply j).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd.snd))).inner
      (hm.sub ((measurable_pi_apply j).comp measurable_snd.snd))).div hd
  exact hi.stronglyMeasurable.integral_prod_right'.measurable

end SqrtDiffusion.Simulation
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Simulation

variable (d : ℕ) (f : DriftFunction d) {H β : ℝ}
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : EuclideanSpace ℝ (Fin d))

include hβ hf hb hs
/-- Uniform genuine L1 bounds on the literal coefficient sections at the original small scale. -/
theorem driftSignedEndpointCorrection_uniform (n : ℕ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) H) :
    Integrable (driftSignedEndpointCorrection d n f u x) volume ∧
      (∫ z, |driftSignedEndpointCorrection d n f u x z|) ≤ (1/8:ℝ)^n := by
  have hf' : Measurable (fun q : Icc (0:ℝ) u × EuclideanSpace ℝ (Fin d) => f q.1.val q.2) :=
    hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)
  have hi := integrable_driftSignedEndpointCorrection_bound d n f hu.1 hβ hf'
    (fun t ht z => hb t ⟨ht.1,ht.2.trans hu.2⟩ z) x
  refine ⟨hi.1, hi.2.trans (driftMomentCoefficient_le_geometric hu.1 hβ (by norm_num) ?_ n)⟩
  have := mul_le_mul_of_nonneg_left hu.2 (sq_nonneg β)
  nlinarith

/-- Every finite partial sum has actual integrable source-kernel sections. -/
theorem driftSignedEndpointCorrection_kernel_integrable (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) H) :
    ∀ᵐ y ∂volume, Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      driftSignedEndpointCorrection d n f q.1 x q.2 * driftForwardKernel d f t q.1 q.2 y)
      (volume.prod volume) := by
  exact (integrable_driftForwardOperator_bound d f ht.1 ht.2 hβ (by positivity)
    (hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)) hb
    (fun u z => driftSignedEndpointCorrection d n f u x z)
    (measurable_driftSignedEndpointCorrection d n f hf x).aestronglyMeasurable
    (fun u hu => (driftSignedEndpointCorrection_uniform d f hβ hf hb hs x n hu).1)
    (fun u hu => (driftSignedEndpointCorrection_uniform d f hβ hf hb hs x n hu).2)).1

/-- The exact finite heat-chain partial sum satisfies its finite Volterra recurrence. -/
theorem driftSignedEndpointPartial_succ (m : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) H) :
    ∀ᵐ y ∂volume,
      driftSignedEndpointPartial d f (h := t) x (m+1) y = heatDensity d t (y-x) +
        driftForwardOperator d f (fun u z => driftSignedEndpointPartial d f (h := u) x m z) t y := by
  have ha := ae_all_iff.mpr (fun n =>
    driftSignedEndpointCorrection_kernel_integrable d f hβ hf hb hs x n ht)
  have he := ae_all_iff.mpr (fun n => driftSignedEndpointCorrection_succ d n f ht.1 hβ
    (hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd))
    (fun u hu z => hb u ⟨hu.1,hu.2.trans ht.2⟩ z) x)
  filter_upwards [ha,he] with y hy hye
  unfold driftForwardOperator driftSignedEndpointPartial
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun n _ => hy n)]
  rw [Finset.sum_range_succ']
  simp only [driftSignedEndpointCorrection_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  exact hye n

end SqrtDiffusion.Simulation
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Simulation

variable (d : ℕ) (f : DriftFunction d) {H β : ℝ}
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hr : Measurable (Function.uncurry r))
    (hri : ∀ t ∈ Ioc (0:ℝ) H, Integrable (r t) volume)
    (hrb : ∀ t ∈ Ioc (0:ℝ) H, (∫ z, |r t z|) ≤ 1)
    (heq : ∀ t ∈ Ioc (0:ℝ) H, ∀ᵐ y ∂volume,
      r t y = heatDensity d t (y-x) + driftForwardOperator d f r t y)

include hβ hf hb hs hr hri hrb heq

/-- Finite residuals are the literal next Volterra iterates, with genuine kernel sections. -/
theorem driftSignedEndpointPartial_residual_succ (m : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) H) :
    ∀ᵐ y ∂volume,
      r t y - driftSignedEndpointPartial d f (h := t) x (m+1) y =
        driftForwardOperator d f
          (fun u z => r u z - driftSignedEndpointPartial d f (h := u) x m z) t y := by
  have hir := (integrable_driftForwardOperator_bound d f ht.1 ht.2 hβ (by norm_num)
    (hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)) hb
    r hr.aestronglyMeasurable hri hrb).1
  have hip := ae_all_iff.mpr (fun n =>
    driftSignedEndpointCorrection_kernel_integrable d f hβ hf hb hs x n ht)
  filter_upwards [hir,hip,heq t ht,
    driftSignedEndpointPartial_succ d f hβ hf hb hs x m ht] with y hyr hyp hye hyprec
  have hp : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      driftSignedEndpointPartial d f (h := q.1) x m q.2 * driftForwardKernel d f t q.1 q.2 y)
      (volume.prod volume) := by
    simp only [driftSignedEndpointPartial, Finset.sum_mul]
    exact integrable_finsetSum _ (fun n _ => hyp n)
  have hk : driftForwardOperator d f
      (fun u z => r u z - driftSignedEndpointPartial d f (h := u) x m z) t y =
      driftForwardOperator d f r t y -
        driftForwardOperator d f (fun u z => driftSignedEndpointPartial d f (h := u) x m z) t y := by
    unfold driftForwardOperator
    simp only [sub_mul]
    exact integral_sub hyr hp
  rw [hk,hye,hyprec]
  ring

omit hβ hb hs hri hrb heq in
private theorem measurable_partial_residual (m : ℕ) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      r q.1 q.2 - driftSignedEndpointPartial d f (h := q.1) x m q.2) := by
  apply hr.sub
  unfold driftSignedEndpointPartial
  exact Finset.measurable_sum _ (fun n _ => measurable_driftSignedEndpointCorrection d n f hf x)

/-- The actual finite residual has the contraction power bound, uniformly at every positive time. -/
theorem driftSignedEndpointPartial_residual_bound (m : ℕ) :
    ∀ t ∈ Ioc (0:ℝ) H,
      Integrable (fun y => r t y - driftSignedEndpointPartial d f (h := t) x m y) volume ∧
      (∫ y, |r t y - driftSignedEndpointPartial d f (h := t) x m y|) ≤
        (β * Real.sqrt (2*H))^(m+1) := by
  have hfH : Measurable (fun q : Icc (0:ℝ) H × EuclideanSpace ℝ (Fin d) => f q.1.val q.2) :=
    hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)
  induction m with
  | zero =>
    intro t ht
    have hi := integrable_driftForwardOperator_bound d f ht.1 ht.2 hβ (by norm_num)
      hfH hb r hr.aestronglyMeasurable hri hrb
    have he : (fun y => r t y - driftSignedEndpointPartial d f (h := t) x 0 y) =ᵐ[volume]
        driftForwardOperator d f r t := by
      filter_upwards [heq t ht] with y hy
      simp only [driftSignedEndpointPartial, Nat.zero_add, Finset.sum_range_one, driftSignedEndpointCorrection_zero]
      linarith
    refine ⟨hi.2.1.congr he.symm, ?_⟩
    have heabs := integral_congr_ae (he.fun_comp abs)
    dsimp only [Function.comp_def] at heabs
    rw [heabs]
    simp only [one_mul] at hi
    simpa only [Nat.zero_add, pow_one] using hi.2.2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2*t ≤ 2*H by linarith [ht.2])) hβ)
  | succ m ih =>
    intro t ht
    have hi := integrable_driftForwardOperator_bound d f ht.1 ht.2 hβ (by positivity)
      hfH hb (fun u z => r u z - driftSignedEndpointPartial d f (h := u) x m z)
      (measurable_partial_residual d f hf x r hr m).aestronglyMeasurable
      (fun u hu => (ih u hu).1) (fun u hu => (ih u hu).2)
    have he : (fun y => r t y - driftSignedEndpointPartial d f (h := t) x (m+1) y) =ᵐ[volume]
        driftForwardOperator d f (fun u z => r u z - driftSignedEndpointPartial d f (h := u) x m z) t :=
      driftSignedEndpointPartial_residual_succ d f hβ hf hb hs x r hr hri hrb heq m ht
    refine ⟨hi.2.1.congr he.symm, ?_⟩
    have heabs := integral_congr_ae (he.fun_comp abs)
    dsimp only [Function.comp_def] at heabs
    rw [heabs]
    apply hi.2.2.trans
    calc
      _ ≤ (β * Real.sqrt (2*H))^(m+1) * β * Real.sqrt (2*H) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show 2*t ≤ 2*H by linarith [ht.2])) (by positivity)
      _ = _ := by rw [pow_succ]; ring

end SqrtDiffusion.Simulation
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.Simulation

/-- Identification uses only the literal finite corrections and their genuine L1 limit. -/
theorem eq_driftSignedEndpointDensity_of_equation
    (d : ℕ) (f : DriftFunction d) {H β : ℝ}
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : EuclideanSpace ℝ (Fin d))
    (r : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hr : Measurable (Function.uncurry r))
    (hri : ∀ t ∈ Ioc (0:ℝ) H, Integrable (r t) volume)
    (hrb : ∀ t ∈ Ioc (0:ℝ) H, (∫ z, |r t z|) ≤ 1)
    (heq : ∀ t ∈ Ioc (0:ℝ) H, ∀ᵐ y ∂volume,
      r t y = heatDensity d t (y-x) + driftForwardOperator d f r t y)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) H) :
    r t =ᵐ[volume] driftSignedEndpointDensity d f ht.1 hβ
      (hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd))
      (fun u hu z => hb u ⟨hu.1,hu.2.trans ht.2⟩ z) x := by
  let hf' : Measurable (fun q : Icc (0:ℝ) t × EuclideanSpace ℝ (Fin d) => f q.1.val q.2) :=
    hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)
  let hb' := fun u (hu : u ∈ Icc (0:ℝ) t) z => hb u ⟨hu.1,hu.2.trans ht.2⟩ z
  let S := driftSignedEndpointDensity d f ht.1 hβ hf' hb' x
  have hS : Integrable S volume := integrable_driftSignedEndpointDensity d f ht.1 hβ hf' hb' x
  have hsmall : β^2*t*2 ≤ 1/128 := by
    have := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg β)
    nlinarith
  have hc0 : 0 ≤ β * Real.sqrt (2*H) := mul_nonneg hβ (Real.sqrt_nonneg _)
  have hc1 : β * Real.sqrt (2*H) < 1 := by
    have hH : 0 ≤ 2*H := by linarith [ht.1,ht.2]
    have hsqrt := Real.sq_sqrt hH
    nlinarith [sq_nonneg (β * Real.sqrt (2*H) - 1)]
  have hlim : Tendsto (fun m : ℕ => (β * Real.sqrt (2*H))^(m+1) + (1/2:ℝ)^m)
      atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul, zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const
        (β * Real.sqrt (2*H))).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hbound (m : ℕ) : (∫ y, |r t y - S y|) ≤
      (β * Real.sqrt (2*H))^(m+1) + (1/2:ℝ)^m := by
    have hrem := driftSignedEndpointPartial_residual_bound d f hβ hf hb hs x r hr hri hrb heq m t ht
    have htail := integral_abs_driftSignedEndpointDensity_sub_partial_le d f ht.1 hβ hf' hb' x hsmall m
    calc
      _ ≤ ∫ y, |r t y - driftSignedEndpointPartial d f (h := t) x m y| +
          |S y - driftSignedEndpointPartial d f (h := t) x m y| := by
        apply integral_mono ((hri t ht).sub hS).abs (hrem.1.abs.add htail.1.abs)
        intro y
        change |r t y-S y| ≤ |r t y-driftSignedEndpointPartial d f (h := t) x m y| +
          |S y-driftSignedEndpointPartial d f (h := t) x m y|
        have := abs_sub_le (r t y) (driftSignedEndpointPartial d f (h := t) x m y) (S y)
        simpa only [abs_sub_comm (driftSignedEndpointPartial d f (h := t) x m y) (S y)] using this
      _ = _ := integral_add hrem.1.abs htail.1.abs
      _ ≤ _ := add_le_add hrem.2 htail.2
  have hz : (∫ y, |r t y - S y|) = 0 := le_antisymm
    (ge_of_tendsto hlim (Eventually.of_forall hbound)) (integral_nonneg (fun _ => abs_nonneg _))
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => abs_nonneg (r t y-S y))
    ((hri t ht).sub hS).abs).mp hz
  filter_upwards [hae] with y hy
  exact sub_eq_zero.mp (abs_eq_zero.mp hy)

end SqrtDiffusion.Simulation
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
include hz hm hp hscore in
 theorem measurable_correctorNormalizedDrift (label : L) :
    Measurable (fun q : ℝ × E => eta⁻¹ • D label (q.1/eta) q.2) := by
  have hmD := measurable_correctorLabelStateDrift hJ s h eta R z m stored score hz hm hp hscore
  exact (Measurable.comp (g := fun p : L × (ℝ × E) => D p.1 p.2.1 p.2.2)
    (f := fun q : ℝ × E => (label,q.1/eta,q.2)) hmD
    (measurable_const.prodMk ((measurable_fst.div_const eta).prodMk measurable_snd))).const_smul eta⁻¹

include heta hR in
omit [MeasurableSpace L] in
 theorem norm_correctorNormalizedDrift_le (label : L) (u : ℝ) (y : E) :
    ‖eta⁻¹ • D label (u/eta) y‖ ≤ R/eta := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr heta)]
  calc
    _ ≤ eta⁻¹ * R := mul_le_mul_of_nonneg_left
      (norm_correctorLabelStateDrift_le hJ s h eta R z m stored score heta hR label _ y)
      (inv_nonneg.mpr heta.le)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The original signed L1 correction series at the exact normalized corrector clock. -/
def correctorSignedStateDensity (label : L) (t : Icc 0 (correctorClock eta h))
    (ht : 0 < t.val) : E → ℝ :=
  Simulation.driftSignedEndpointDensity d (fun u y => eta⁻¹ • D label (u/eta) y)
    (h := eta*t.val) (β := R/eta) (mul_pos heta ht) (div_nonneg hR heta.le)
    ((measurable_correctorNormalizedDrift hJ s h eta R z m stored score hz hm hp hscore label).comp
      (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd))
    (fun u _ y => norm_correctorNormalizedDrift_le hJ s h eta R z m stored score heta hR label u y) 0

/-- Actual retained-label conditional density equals the original signed parametrix
series. The smallness gate uses exactly R/eta and eta*correctorClock. -/
theorem correctorStateDensity_eq_signed
    (hsmall : (R/eta)^2 * (eta * correctorClock eta h) * 2 ≤ 1/128) :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), ∀ ht : 0 < t.val,
      correctorStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label t =ᵐ[volume]
        correctorSignedStateDensity hJ s h eta R z m stored score heta hR hz hm hp hscore label t ht := by
  filter_upwards [correctorForwardStateDensity_equation hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    brownianConditionalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label heq hρ
  let r := correctorForwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label
  have htime (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta * correctorClock eta h)) :
      u/eta ∈ Ioc (0:ℝ) (correctorClock eta h) :=
    ⟨div_pos hu.1 heta, (div_le_iff₀ heta).mpr (by nlinarith [hu.2])⟩
  have hproj (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta * correctorClock eta h)) :
      0 < (projIcc 0 (correctorClock eta h) horizon (u/eta)).val := by
    rw [projIcc_of_mem horizon ⟨(htime u hu).1.le,(htime u hu).2⟩]
    exact (htime u hu).1
  have hr : Measurable (Function.uncurry r) := by
    change Measurable (fun q : ℝ × E => brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (label,projIcc 0 (correctorClock eta h) horizon (q.1/eta)) q.2)
    exact Measurable.comp (g := Function.uncurry
      (brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta))))
      (f := fun q : ℝ × E => ((label,projIcc 0 (correctorClock eta h) horizon (q.1/eta)),q.2))
      (measurable_brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)))
      ((measurable_const.prodMk ((continuous_projIcc (h := horizon)).measurable.comp
        (measurable_fst.div_const eta))).prodMk measurable_snd)
  have hrf (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta * correctorClock eta h)) :=
    hρ (projIcc 0 (correctorClock eta h) horizon (u/eta)) (hproj u hu)
  have he (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta * correctorClock eta h)) :
      ∀ᵐ y ∂volume, r u y = Simulation.heatDensity d u (y-0) +
        Simulation.driftForwardOperator d (fun v y => eta⁻¹ • D label (v/eta) y) r u y := by
    have hEq := heq ⟨u/eta, (htime u hu).1.le,(htime u hu).2⟩ (htime u hu).1
    simpa only [mul_div_cancel₀ _ heta.ne',sub_zero] using hEq
  intro t ht
  have hid := Simulation.eq_driftSignedEndpointDensity_of_equation d
    (fun u y => eta⁻¹ • D label (u/eta) y) (div_nonneg hR heta.le)
    (measurable_correctorNormalizedDrift hJ s h eta R z m stored score hz hm hp hscore label)
    (fun u _ y => norm_correctorNormalizedDrift_le hJ s h eta R z m stored score heta hR label u y)
    hsmall 0 r hr (fun u hu => (hrf u hu).1)
    (fun u hu => by
      change (∫ y, |brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1
        (Real.sqrt (2*eta)) (label,projIcc 0 (correctorClock eta h) horizon (u/eta)) y|) ≤ 1
      simp_rw [abs_of_nonneg ((hrf u hu).2.2.1 _)]
      exact (hrf u hu).2.1.le) he
    (t := eta*t.val) ⟨mul_pos heta ht,mul_le_mul_of_nonneg_left t.property.2 heta.le⟩
  filter_upwards [hid] with y hy
  simpa only [r,correctorForwardStateDensity_rescale,correctorSignedStateDensity] using hy

end SqrtDiffusion.Algorithm.Execution
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => correctorBrownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => correctorLabelStateDrift hJ s h eta R z m stored score

local notation "Q" => correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_correctorAuxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
/-- The signed series represents the actual conditional endpoint probability law
under the unchanged tilted law, with the entire initial label retained. -/
theorem correctorSignedStateDensity_properties
    (hsmall : (R/eta)^2 * (eta * correctorClock eta h) * 2 ≤ 1/128) :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), ∀ ht : 0 < t.val,
      Integrable (correctorSignedStateDensity hJ s h eta R z m stored score
        heta hR hz hm hp hscore label t ht) volume ∧
      (∫ y, correctorSignedStateDensity hJ s h eta R z m stored score
        heta hR hz hm hp hscore label t ht y) = 1 ∧
      (∀ᵐ y ∂volume, 0 ≤ correctorSignedStateDensity hJ s h eta R z m stored score
        heta hR hz hm hp hscore label t ht y) ∧
      (volume : Measure E).withDensity
        (fun y => ENNReal.ofReal (correctorSignedStateDensity hJ s h eta R z m stored score
          heta hR hz hm hp hscore label t ht y)) =
        (κ label).map (fun p => Real.sqrt (2*eta) • p t) := by
  filter_upwards [correctorStateDensity_eq_signed hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ hsmall,
    brownianConditionalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label he hρ
  intro t ht
  have ha := he t ht
  refine ⟨(hρ t ht).1.congr ha, (integral_congr_ae ha).symm.trans (hρ t ht).2.1, ?_, ?_⟩
  · filter_upwards [ha] with y hy
    rw [← hy]
    exact (hρ t ht).2.2.1 y
  calc
    _ = (volume : Measure E).withDensity
        (fun y => ENNReal.ofReal (correctorStateDensity hJ s h eta R z m stored score
          heta hh hR hz hm hp hscore μ label t y)) := by
      apply withDensity_congr_ae
      filter_upwards [he t ht] with y hy
      exact congrArg ENNReal.ofReal hy.symm
    _ = _ := (hρ t ht).2.2.2

end SqrtDiffusion.Algorithm.Execution
