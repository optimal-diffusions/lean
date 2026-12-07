import SqrtDiffusion.Predictor.NovemberRetainedMeasurable
import SqrtDiffusion.Predictor.NovemberPicardMomentCaps

/-! Recover genuine integral slices from chronological log-potential
retention. A divergent Bochner integral cannot pass the proof by default. -/
noncomputable section
open Set MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The previous finite tests, combined with genuine integrability from
starting moments, give the actual slice at every input and a size bound
for the next not-yet-tested iterate. -/
theorem retainedPicardSlices_and_size (initial : Set E) (s : ℝ) (z : E)
    {H γ τ p ℓ c K A : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hp : 0 ≤ p) (hc : 0 < c) (hK : 0 ≤ K) (hA : 0 ≤ A) (hAr : A ≤ Real.sqrt K)
    (hTrace : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ K)
    (hE : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hEbd : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K)
    (N : ℕ)
    (hz : z ∈ picardRetainedStart prior initial s H γ τ p ℓ N) :
    let T := centeredPicardTimeDomain H γ τ
    let H' := H+2*γ*(H+τ)
    let R := H'*Real.sqrt K
    H' ≤ 1 → 2*p*(Real.exp 1+(Real.exp 1)^2)*H' ≤ c/4 →
    (∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
      ‖centeredVelocity prior s z (t,Δ)‖ ≤ A) →
    (∀ j ≤ N, ∀ t ∈ T, ‖centeredPicardIterate prior s z j t‖ ≤ A*‖t‖) ∧
    (∀ j < N, ∀ t ∈ T, centeredPicardIterate prior s z j t ∈
      centeredPicardSlice prior s z t p ℓ R) := by
  dsimp only
  intro hH' hSmall hVel
  let T := centeredPicardTimeDomain H γ τ
  let H' := H+2*γ*(H+τ)
  let R := H'*Real.sqrt K
  let P := centeredPicardIterate prior s z
  have hHr : 0 ≤ H' := by unfold H'; positivity
  have hNorm (t : ℂ) (ht : t ∈ T) : ‖t‖ ≤ H' :=
    norm_le_of_mem_centeredPicardTimeDomain hγ.le ht
  have hRad (t : ℂ) (ht : t ∈ T) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      (r:ℂ)*t ∈ T := (centeredPicardTimeDomain_radial H γ τ hH hγ hτ).2.1 t ht r hr
  have hS (j : ℕ) (hj : j < N) (t : ℂ) (ht : t ∈ T) (hSize : ‖P j t‖ ≤ A*‖t‖) :
      P j t ∈ centeredPicardSlice prior s z t p ℓ R := by
    have hR : ‖P j t‖ ≤ R := hSize.trans
      ((mul_le_mul hAr (hNorm t ht) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
    have hInt := integrable_centeredPotential_on_unitDisk prior s z t (P j t)
      hp hc hK hHr hH' (hNorm t ht) hR hTrace hSmall hE hEbd
    have hlog : picardStartScore prior s p j t z ≤ ℓ-2 :=
      retainedStart_sublevel initial T (picardStartScore prior s p) (ℓ-2) hj hz t ht
    have hlog' : Real.log (∫ x, Real.exp (centeredPotentialIntegrand prior s z (t,P j t) p x)
        ∂Channel.posterior prior s z) ≤ ℓ := hlog.trans (by linarith)
    have hBound := (Real.log_le_iff_le_exp (integral_exp_pos hInt)).mp hlog'
    exact ⟨hR,hInt,hBound⟩
  have hSize : ∀ j ≤ N, ∀ t ∈ T, ‖P j t‖ ≤ A*‖t‖ := by
    intro j
    induction j with
    | zero =>
      intro _ t _
      change ‖(0:EuclideanSpace ℂ ι)‖ ≤ A*‖t‖
      exact (norm_zero.le.trans (mul_nonneg hA (norm_nonneg _)))
    | succ j ih =>
      intro hj t ht
      have hj' : j < N := by omega
      change ‖centeredPicardStep prior s z (P j) t‖ ≤ A*‖t‖
      have h := norm_centeredPicardStep_le prior s z (P j) t (A := A) (fun r hr =>
        hVel _ (hRad t ht r hr) _ (hS j hj' _ (hRad t ht r hr)
          (ih hj'.le _ (hRad t ht r hr))))
      simpa only [mul_comm A] using h
  exact ⟨hSize,fun j hj t ht => hS j hj t ht (hSize j hj.le t ht)⟩

end SqrtDiffusion.Predictor.NovemberCausal
