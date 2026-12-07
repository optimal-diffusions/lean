import SqrtDiffusion.Predictor.NovemberFluxPotential
import SqrtDiffusion.Predictor.NovemberSignedTime

/-! Fixed-time integrated pre-test moment with explicit source-scale margins. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The fixed-time score moment, with exactly the pre-test retained
measure. The remaining numerical conditions are scalar inequalities.
Both signed injectivity conditions are proved from the two-start and size
controls rather than assumed as properties of a map. -/
theorem lintegral_picardStartScore_le_of_signed_caps (s p : ℝ) (t : ℂ) (n : ℕ)
    (R : Set E) (hR : MeasurableSet R)
    (hprior : MemLp id 2 prior) (hp : 0 < p)
    {A L k ε T J c K B : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hT : 0 ≤ T) (hJ : 0 ≤ J) (hJs : J ≤ 1/5) (hc : 0 < c)
    (hSize : ∀ z ∈ R, ‖centeredPicardIterate prior s z n t‖ ≤ A*‖t‖)
    (hPair : ∀ z₀ ∈ R, ∀ z₁ ∈ R,
      ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ k →
      ‖centeredPicardIterate prior s z₁ n t-centeredPicardIterate prior s z₀ n t‖ ≤
        L*‖t‖*‖z₁-z₀‖)
    (hDifferentiable : ∀ z ∈ R,
      DifferentiableAt ℝ (fun x => centeredPicardIterate prior s x n t) z)
    (hTrace : ∀ z ∈ R, |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ T)
    (hRadius : ∀ z ∈ R,
      Integrable (fun x => Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2))
        (Channel.posterior prior s z) ∧
      (∫ x, Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2)
        ∂Channel.posterior prior s z) ≤ Real.exp K)
    (hSigned : ∀ σ ∈ ({-1,1}:Set ℝ), ∀ β ∈ ({-1,1}:Set ℝ),
      let scale := 4*p
      let a := fluxLinearCoeff σ t
      let b := fluxQuadraticCoeff σ t
      let v := scale * |b| + scale^2*a^2
      let d := 2*‖Complex.exp t‖*(A*‖t‖)
      0 ≤ a ∧
      |-scale*β| * (2*‖Complex.exp t‖)*(L*‖t‖) ≤ ε ∧
      |-scale*β| * (2*‖Complex.exp t‖)*(2*A*‖t‖) ≤ ε*((scale*a)*k) ∧
      (∀ z ∈ R, |scale*a| * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
        |-scale*β| * 2*‖Complex.exp t‖*
          startFrobenius (fderiv ℝ (fun x => centeredPicardIterate prior s x n t) z) ≤ J) ∧
      v ≤ c ∧ scale * |b| * T+scale^2*β^2*d^2+6*J^2+v*K/c ≤ B) :
    (∫⁻ z in R, ENNReal.ofReal (Real.exp (picardStartScore prior s p n t z))
        ∂Channel.outputLaw prior s) ≤ 2*ENNReal.ofReal (Real.exp (B/2)) := by
  apply lintegral_picardStartScore_le_of_fluxMoments prior s p n t R _
    ENNReal.ofReal_lt_top
  intro σ hσ β hβ
  have hσ' : |σ| ≤ 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hσ
    rcases hσ with rfl|rfl <;> norm_num
  let scale := 4*p
  let a := fluxLinearCoeff σ t
  let b := fluxQuadraticCoeff σ t
  let v := scale * |b| + scale^2*a^2
  let d := 2*‖Complex.exp t‖*(A*‖t‖)
  obtain ⟨ha,hn,hf,hJac,hv,hB⟩ := hSigned σ hσ β hβ
  have hs : 0 < scale := by unfold scale; positivity
  have hd₀ : 0 ≤ d := by unfold d; positivity
  have hInj (y : E) := injOn_signedPicardObservationMap prior s t σ (scale*a) (-scale*β)
    n R y hσ' hprior hA hL hk (mul_nonneg hs.le ha) hε₀ hε hn hf hSize hPair
  have hD (z : E) (hz : z ∈ R) :
      ∃ D : E →L[ℝ] CF, HasFDerivAt (fun x => centeredPicardIterate prior s x n t) D z ∧
        |scale*a| * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
        |-scale*β| * 2*‖Complex.exp t‖*startFrobenius D ≤ 1/5 :=
    ⟨_,(hDifferentiable z hz).hasFDerivAt,(hJac z hz).trans hJs⟩
  have hRem (z : E) (hz : z ∈ R) :
      (∫⁻ x, ENNReal.ofReal (Real.exp
        (fluxTransportRemainder prior s t σ β scale n z x)) ∂Channel.posterior prior s z) ≤
        ENNReal.ofReal (Real.exp B) := by
    have hdSize : ‖signedPicardDisplacement prior s t σ n z‖ ≤ d := by
      unfold signedPicardDisplacement
      refine (norm_picardSignedPart_le σ hσ' _).trans ?_
      rw [norm_smul]
      unfold d
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hSize z hz) (by positivity)
    have hD' := (hDifferentiable z hz).hasFDerivAt
    obtain ⟨hi,hb⟩ := integrable_exp_fluxTransportRemainder_of_moments prior s t σ β scale n z
      hprior hσ' hs.le hD' hT hd₀ hJ hc (hTrace z hz) hdSize (hJac z hz) hJs
      (hRadius z hz).1 (hRadius z hz).2 hv
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb.trans (Real.exp_le_exp.mpr hB))
  have hh := lintegral_signedFlux_half_le prior s t σ β scale n R hR hprior hσ' hs.ne'
    hInj hD (ENNReal.ofReal (Real.exp B)) hRem
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),← Real.exp_mul,
    show B*(1/2:ℝ) = B/2 by ring] at hh
  have hscale : scale/2 = 2*p := by unfold scale; ring
  simpa only [hscale,fluxMoment] using hh

end SqrtDiffusion.Predictor.NovemberCausal
