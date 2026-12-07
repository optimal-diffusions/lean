import SqrtDiffusion.Predictor.NovemberTwoStartVelocity
import SqrtDiffusion.Predictor.NovemberPicardMomentCaps

/-! The endpoint-only secant can use the actual retained-slice bounds. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- At a retained slice point the true absolute mass is at most two and the
absolute Frobenius moment is controlled by the already checked cutoff tail. -/
theorem startTiltBounds_of_retainedSlice (s : ℝ) (z : E) (t : ℂ) (Δ : F)
    {p ℓ R L : ℝ} (hp : 4 ≤ p)
    (hΔ : Δ ∈ centeredPicardSlice prior s z t p ℓ R)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16)
    (hCaps : Real.exp 1 * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
      Real.sqrt (∫ x, ‖Channel.posteriorFluctuation prior s z x‖^4
          ∂Channel.posterior prior s z) *
      Real.sqrt (Real.exp (2-p) * ((4/3:ℝ)^p * Real.exp ℓ)) ≤ L) :
    StartTiltBounds prior s z (t,Δ) 2 L := by
  obtain ⟨_,hInt,hBd⟩ := hΔ
  let μ := Channel.posterior prior s z
  let ρ := channelComplexTiltDensity prior s z (t,Δ)
  obtain ⟨hZ,hdev⟩ := centeredLikelihood_normalizer prior s z (t,Δ) hp hInt hBd hSmall
  have hpZ : channelComplexTiltPartition prior s z (t,Δ) ≠ 0 := by
    intro h
    rw [centeredLikelihood_partition,h,mul_zero,norm_zero] at hZ
    norm_num at hZ
  have hρ := centeredLikelihood_density_memLp_two prior s z (t,Δ) hp hInt hBd hSmall
  have hdevLp : MemLp (fun x => ρ x-1) 2 μ := hρ.sub (memLp_const (1:ℂ))
  have hPower : Integrable (fun x => ‖ρ x-1‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hdevLp.aestronglyMeasurable).1 hdevLp
  have hBound (x : E) : ‖ρ x‖ ≤ (3/2:ℝ)+(1/2)*‖ρ x-1‖^2 := by
    calc
      _ ≤ ‖ρ x-1‖+1 := by
        simpa using norm_add_le (ρ x-1) (1:ℂ)
      _ ≤ _ := by nlinarith only [sq_nonneg (‖ρ x-1‖-1)]
  have hUpper : Integrable (fun x => (3/2:ℝ)+(1/2)*‖ρ x-1‖^2) μ :=
    (integrable_const _).add (hPower.const_mul _)
  refine ⟨hpZ,hρ,?_,(centeredLikelihood_absolute_frobenius prior s z (t,Δ) hp hInt hBd hSmall).trans hCaps⟩
  calc
    _ ≤ ∫ x, ((3/2:ℝ)+(1/2)*‖ρ x-1‖^2) ∂μ :=
      integral_mono (hρ.norm.integrable (by norm_num)) hUpper hBound
    _ = (3/2:ℝ)+(1/2)*(∫ x, ‖ρ x-1‖^2 ∂μ) := by
      rw [integral_add (integrable_const _) (hPower.const_mul _), integral_const_mul]
      simp
    _ ≤ _ := by linarith only [hdev,hSmall]

end SqrtDiffusion.Predictor.NovemberCausal
