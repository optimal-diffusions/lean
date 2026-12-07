import SqrtDiffusion.Posterior.TiltConditioningPrecisionData

/-! # Bounded Gaussian precision estimates under the actual conditional law -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

section Precision
variable (a p c K R L : ℝ) (ha : 0 < a) (hp : 2 ≤ p)
    (hc : 0 < c) (hK1 : 1 ≤ K) (hR : 0 ≤ R) (hL1 : 1 ≤ L) (hLR : L ≤ R ^ 2)
    (β r : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hβ : ‖β‖ ^ 2 ≤ L)
    (hexp : Integrable (fun ω => Real.exp (c * eulerTiltStatistic r (U ω))) μ)
    (hK : ∫ ω, Real.exp (c * eulerTiltStatistic r (U ω)) ∂μ ≤ Real.exp K)
    (hE : Real.exp (K - c * R ^ 2 / 2) ≤ 1 / 2)
    (herror : (14 * K / c) * Real.exp (K - c * R ^ 2 / 2) ≤ L)
    (hcenter : ∫ ω, U ω ∂μ = 0)
    (hcov : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hsmall : a * p * R ^ 2 ≤ 1 / 16)
include ha hp hc hK1 hR hL1 hLR hU hβ hexp hK hE herror hcenter hcov hsmall

/-- The recentered conditional mean has its bounded even residual estimate at original scales. -/
theorem tiltConditioning_centered_even_projection_precision :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
      a (Real.sqrt a) (β - tiltConditioningMean μ r U R)
      (tiltConditioningCenteredSignal μ r U R)) g⟫)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
        a (Real.sqrt a) (β - tiltConditioningMean μ r U R)
        (tiltConditioningCenteredSignal μ r U R)) g⟫)
          (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (2304 * a * p * R ^ 2 * L) := by
  obtain ⟨hA, _, hb, hβs, _, hF, _⟩ := tiltConditioning_recentered_precision_data
    β r U hU c K R L hc hK1 hR hβ hexp hK hE herror hcenter hcov
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hcovsq : frobeniusSq (secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
      (tiltConditioningCenteredSignal μ r U R)) ≤ (4 * L) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hF 2
    rw [Real.sq_sqrt (by unfold frobeniusSq; positivity)] at h
    nlinarith
  have h := gaussianTiltMean_bounded_even_projection_precision a p ha hp
    (β - tiltConditioningMean μ r U R) r (tiltConditioningCenteredSignal μ r U R)
    (measurable_tiltConditioningCenteredSignal r U hU R) (2 * R) (4 * L)
    (by positivity) (by linarith) (by nlinarith) hβs (hb.mono fun _ h => h.1)
    (integral_tiltConditioningCenteredSignal r U hU R hA) (hb.mono fun _ h => h.2)
    (by nlinarith) hcovsq
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1
  ring

/-- The recentered conditional trace estimate keeps its actual conditional diagonal sum. -/
theorem tiltConditioning_centered_odd_trace_precision :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
      a (Real.sqrt a) (β - tiltConditioningMean μ r U R)
      (tiltConditioningCenteredSignal μ r U R)) g⟫ / Real.sqrt a -
        ∑ i, secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
          (tiltConditioningCenteredSignal μ r U R) i i)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
        a (Real.sqrt a) (β - tiltConditioningMean μ r U R)
        (tiltConditioningCenteredSignal μ r U R)) g⟫ / Real.sqrt a -
          ∑ i, secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
            (tiltConditioningCenteredSignal μ r U R) i i)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal (256 * p * L) := by
  obtain ⟨hA, _, hb, hβs, _, hF, _⟩ := tiltConditioning_recentered_precision_data
    β r U hU c K R L hc hK1 hR hβ hexp hK hE herror hcenter hcov
  have : IsProbabilityMeasure (tiltConditioningLaw μ r U R) := isProbabilityMeasure_tiltConditioningLaw r U R hA
  have hcovsq : frobeniusSq (secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
      (tiltConditioningCenteredSignal μ r U R)) ≤ (4 * L) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hF 2
    rw [Real.sq_sqrt (by unfold frobeniusSq; positivity)] at h
    nlinarith
  have h := gaussianTiltMean_bounded_odd_trace_precision a p ha hp
    (β - tiltConditioningMean μ r U R) (tiltConditioningCenteredSignal μ r U R)
    (measurable_tiltConditioningCenteredSignal r U hU R) (2 * R) (4 * L)
    (by positivity) (by linarith) (by nlinarith) hβs (hb.mono fun _ h => h.1)
    (integral_tiltConditioningCenteredSignal r U hU R hA) (by nlinarith) hcovsq
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1
  ring
/-- The actual restricted even projection retains the recentering mean explicitly. -/
theorem tiltConditioning_even_projection_precision :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
      a (Real.sqrt a) β U) g⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
        a (Real.sqrt a) β U) g⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (2304 * a * p * R ^ 2 * L + |⟪r, tiltConditioningMean μ r U R⟫|) := by
  have hd := tiltConditioning_recentered_precision_data β r U hU c K R L hc hK1 hR hβ
    hexp hK hE herror hcenter hcov
  have hrec (g : EuclideanSpace ℝ ι) := gaussianTiltMean_tiltConditioning_recenter
    (Real.sqrt a) β g r U hU R hR hd.1
  simp only [Real.sq_sqrt ha.le] at hrec
  let m := tiltConditioningMean μ r U R
  let F := gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a)
    (β - m) (tiltConditioningCenteredSignal μ r U R)
  have heq : (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
      a (Real.sqrt a) β U) g⟫) = fun g => ⟪r, gaussianEvenPart F g⟫ + ⟪r, m⟫ := by
    funext g
    unfold gaussianEvenPart
    rw [hrec g, hrec (-g)]
    change ⟪r, (2 : ℝ)⁻¹ • ((m + F g) + (m + F (-g)))⟫ = _
    rw [show (2 : ℝ)⁻¹ • ((m + F g) + (m + F (-g))) =
      (2 : ℝ)⁻¹ • (F g + F (-g)) + m by module, inner_add_right]
  obtain ⟨hm, hb⟩ := tiltConditioning_centered_even_projection_precision a p c K R L ha hp
    hc hK1 hR hL1 hLR β r U hU hβ hexp hK hE herror hcenter hcov hsmall
  rw [heq]
  refine ⟨hm.add (memLp_const _), ?_⟩
  calc
    _ ≤ eLpNorm (fun g => ⟪r, gaussianEvenPart F g⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) +
        eLpNorm (fun _ : EuclideanSpace ℝ ι => ⟪r, m⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
      eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))
    _ ≤ ENNReal.ofReal (2304 * a * p * R ^ 2 * L) + ENNReal.ofReal |⟪r, m⟫| := by
      apply add_le_add hb
      rw [eLpNorm_const _ (by simp [show 0 < p by linarith]) (NeZero.ne _)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs]
      exact le_rfl
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]

/-- The actual restricted odd trace is compared with the original trace using its scalar error. -/
theorem tiltConditioning_odd_trace_precision :
    MemLp (fun g => ⟪g, gaussianOddPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
      a (Real.sqrt a) β U) g⟫ / Real.sqrt a - ∑ i, secondMomentMatrix (μ := μ) U i i)
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪g, gaussianOddPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
        a (Real.sqrt a) β U) g⟫ / Real.sqrt a - ∑ i, secondMomentMatrix (μ := μ) U i i)
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (256 * p * L + (14 * K / c) * Real.exp (K - c * R ^ 2 / 2)) := by
  obtain ⟨hA, _, _, _, _, _, ht⟩ := tiltConditioning_recentered_precision_data β r U hU c K R L
    hc hK1 hR hβ hexp hK hE herror hcenter hcov
  have hrec (g : EuclideanSpace ℝ ι) := gaussianTiltMean_tiltConditioning_recenter
    (Real.sqrt a) β g r U hU R hR hA
  simp only [Real.sq_sqrt ha.le] at hrec
  let m := tiltConditioningMean μ r U R
  let F := gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a)
    (β - m) (tiltConditioningCenteredSignal μ r U R)
  let T := ∑ i, secondMomentMatrix (μ := tiltConditioningLaw μ r U R)
    (tiltConditioningCenteredSignal μ r U R) i i
  let T₀ := ∑ i, secondMomentMatrix (μ := μ) U i i
  have hodd (g : EuclideanSpace ℝ ι) : gaussianOddPart
      (gaussianTiltMean (tiltConditioningLaw μ r U R) a (Real.sqrt a) β U) g = gaussianOddPart F g := by
    unfold gaussianOddPart
    rw [hrec g, hrec (-g)]
    change (2 : ℝ)⁻¹ • ((m + F g) - (m + F (-g))) = _
    module
  have heq : (fun g => ⟪g, gaussianOddPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
      a (Real.sqrt a) β U) g⟫ / Real.sqrt a - T₀) =
      fun g => (⟪g, gaussianOddPart F g⟫ / Real.sqrt a - T) + (T - T₀) := by
    funext g
    rw [hodd]
    ring
  obtain ⟨hm, hb⟩ := tiltConditioning_centered_odd_trace_precision a p c K R L ha hp
    hc hK1 hR hL1 hLR β r U hU hβ hexp hK hE herror hcenter hcov hsmall
  change MemLp _ _ _ ∧ eLpNorm (fun g => _ - T₀) _ _ ≤ _
  rw [heq]
  refine ⟨hm.add (memLp_const _), ?_⟩
  calc
    _ ≤ eLpNorm (fun g => ⟪g, gaussianOddPart F g⟫ / Real.sqrt a - T) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) + eLpNorm (fun _ : EuclideanSpace ℝ ι => T - T₀)
          (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
      eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))
    _ ≤ ENNReal.ofReal (256 * p * L) + ENNReal.ofReal ((14 * K / c) * Real.exp (K - c * R ^ 2 / 2)) := by
      apply add_le_add hb
      rw [eLpNorm_const _ (by simp [show 0 < p by linarith]) (NeZero.ne _)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal ht
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
/-- The even residual consumer also discharges the actual recentering projection tail. -/
theorem tiltConditioning_even_projection_precision_tail :
    MemLp (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
      a (Real.sqrt a) β U) g⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (fun g => ⟪r, gaussianEvenPart (gaussianTiltMean (tiltConditioningLaw μ r U R)
        a (Real.sqrt a) β U) g⟫) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (2304 * a * p * R ^ 2 * L + (4 / c) * Real.exp (K - c * R ^ 2 / 2)) := by
  obtain ⟨hm, hb⟩ := tiltConditioning_even_projection_precision a p c K R L ha hp
    hc hK1 hR hL1 hLR β r U hU hβ hexp hK hE herror hcenter hcov hsmall
  have hcut := tiltConditioning_cutoff_of_exp_le_half c K R hE
  have hcut' : K + Real.log 2 ≤ c * R ^ 2 := by
    nlinarith [mul_nonneg hc.le (sq_nonneg R)]
  have ht := abs_inner_tiltConditioningMean_le r U hU c K R hc hR hexp hK hcut' hcenter
  exact ⟨hm, hb.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ht))⟩
end Precision

end SqrtDiffusion.Posterior
