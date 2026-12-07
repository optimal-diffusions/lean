import SqrtDiffusion.Diffusion.BrownianTiltedGeneratorCell
import SqrtDiffusion.Diffusion.BrownianTiltedGeneratorQuadrature

/-! # Bounded weak generator under the constructed actual terminal tilt -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

private theorem sum_fin_sub_eq {N : ℕ} (g : Fin (N+1) → ℝ) :
    ∑ k : Fin N, (g k.succ-g k.castSucc) = g (Fin.last N)-g 0 := by
  have h1 := Fin.sum_univ_succ g
  have h2 := Fin.sum_univ_castSucc g
  rw [Finset.sum_sub_distrib]
  linarith

variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "Y" => (fun (t : Icc a b) (ω : H × VectorPath a b ι) => sigma • brownianValue t ω)
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

theorem integral_tiltedGeneratorMesh (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    (∫ ω, f (Y t ω) ∂Q)-(∫ ω, f (Y s ω) ∂Q) =
      (∫ ω, tiltedDyadicGradientDrift Theta lambda sigma f s t hst n ω ∂Q) +
      (sigma^2/2)*tiltedDyadicExpectedLaplacian hab μ Theta hTheta hK hbound lambda sigma f s t hst n +
      (∫ ω, tiltedGeneratorMeshError hab Theta hTheta hK hbound lambda sigma f s t hst n ω ∂Q) := by
  let q := dyadicMeshTime s t hst n
  have hq0 : q 0=s := by ext; simp [q,dyadicMeshTime]
  have hqN : q (Fin.last (2^n))=t := by ext; simp [q,dyadicMeshTime]
  have hcell (k : Fin (2^n)) := integral_tiltedGeneratorCell hab μ Theta hTheta hK hbound lambda sigma hf hc
    (s := q k.castSucc) (t := q k.succ) (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))
  have hsum := congrArg (fun F : Fin (2^n) → ℝ => ∑ k, F k) (funext hcell)
  have htel := sum_fin_sub_eq (fun k => ∫ ω, f (Y (q k) ω) ∂Q)
  rw [hq0,hqN] at htel
  have hA (k : Fin (2^n)) := integrable_tiltedGeneratorDriftCell hab μ Theta hTheta hK hbound lambda sigma hf hc
    (s := q k.castSucc) (t := q k.succ) (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))
  have hE (k : Fin (2^n)) := integrable_tiltedGeneratorCellError hab μ Theta hTheta hK hbound lambda sigma hf hc
    (s := q k.castSucc) (t := q k.succ) (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))
  simp only [tiltedDyadicGradientDrift,tiltedGeneratorMeshError]
  rw [integral_finsetSum _ (fun k _ => hA k),integral_finsetSum _ (fun k _ => hE k)]
  unfold tiltedDyadicExpectedLaplacian
  simp only [Finset.sum_add_distrib] at hsum
  dsimp only [q,dyadicMeshTime] at hsum
  simp only [Fin.val_succ,Fin.val_castSucc,dyadicMeshPoint_succ_sub,← Finset.mul_sum] at hsum
  simpa only [q,dyadicMeshTime,Fin.val_succ,Fin.val_castSucc,mul_assoc] using htel.symm.trans hsum

/-- The genuine bounded static weak-generator identity under the actual Q.
Both raw endpoint values are retained; the drift is the literal original
progressive coefficient, with exact sigma*lambda and sigma²/2 factors. -/
theorem brownianEndpointTiltedMeasure_weak_generator_split (s t : Icc a b) (hst : s ≤ t) :
    (∫ ω, f (Y t ω) ∂Q)-(∫ ω, f (Y s ω) ∂Q) =
      (∫ u in s.val..t.val, ∫ ω, fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
        (brownianTiltedDriftOnTime Theta sigma lambda u ω) ∂Q) +
      (sigma^2/2)*(∫ u in s.val..t.val, ∫ ω, Channel.compactTestLaplacian f
        (brownianScaledExtendedValue hab sigma u ω) ∂Q) := by
  have hD := tendsto_integral_tiltedDyadicGradientDrift_timeIntegral hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst
  have hL := tendsto_tiltedDyadicExpectedLaplacian hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst
  have hE := tendsto_integral_tiltedGeneratorMeshError hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst
  have he := (hD.add (hL.const_mul (sigma^2/2))).add hE
  simp only [add_zero] at he
  have hconst := he.congr' (Eventually.of_forall (fun n =>
    (integral_tiltedGeneratorMesh hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst n).symm))
  exact tendsto_nhds_unique tendsto_const_nhds hconst


/-- Actual bounded weak generator in a single, integrable time expectation.
For the normalized corrector, lambda=1 and sigma=sqrt(2 eta), so the second
order coefficient is exactly eta and the drift is its literal program drift. -/
theorem brownianEndpointTiltedMeasure_weak_generator (s t : Icc a b) (hst : s ≤ t) :
    (∫ ω, f (Y t ω) ∂Q)-(∫ ω, f (Y s ω) ∂Q) =
      ∫ u in s.val..t.val, ∫ ω,
        fderiv ℝ f (brownianScaledExtendedValue hab sigma u ω)
          (brownianTiltedDriftOnTime Theta sigma lambda u ω) +
        (sigma^2/2)*Channel.compactTestLaplacian f (brownianScaledExtendedValue hab sigma u ω) ∂Q := by
  rw [brownianEndpointTiltedMeasure_weak_generator_split hab μ Theta hTheta hK hbound lambda sigma hf hc s t hst]
  have hG (u : ℝ) := integrable_tiltedGradientDrift_fixed hab μ Theta hTheta hK hbound lambda sigma hf hc u
  have hL (u : ℝ) := integrable_tiltedLaplacian_fixed hab μ Theta hTheta hK hbound lambda sigma hf hc u
  simp_rw [integral_add (hG _) ((hL _).const_mul (sigma^2/2)),integral_const_mul]
  rw [intervalIntegral.integral_add
    (intervalIntegrable_integral_tiltedTimeGradientDrift hab μ Theta hTheta hK hbound lambda sigma hf hc hst)
    ((continuous_integral_tilted_laplacian hab μ Theta hTheta hK hbound lambda sigma hf hc).intervalIntegrable _ _ |>.const_mul (sigma^2/2)),
    intervalIntegral.integral_const_mul]

end SqrtDiffusion.Diffusion
