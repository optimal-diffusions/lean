import SqrtDiffusion.CurrentMatching.Picard.Initial

/-! The exact closed affine-radius taper, including its origin, compactness,
convexity, and positive Gaussian damping throughout the permitted times. -/
noncomputable section
open Set Metric
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal

theorem timeDomain_eq_closed_disks (h γ τ₀ : ℝ) :
    centeredPicardTimeDomain h γ τ₀=
      {t : ℂ | ∃ τ∈Icc (0:ℝ) h, ‖t-(τ:ℂ)‖≤2*γ*(τ+τ₀)} := by
  ext t
  simp only [centeredPicardTimeDomain,mem_ofPred_eq,mem_closedBall,dist_eq_norm]

theorem timeDomain_geometry {h γ τ₀ : ℝ} (hh : 0≤h) (hγ : 0<γ) (hτ : 0<τ₀) :
    IsCompact (centeredPicardTimeDomain h γ τ₀) ∧ Convex ℝ (centeredPicardTimeDomain h γ τ₀) ∧
      (0:ℂ)∈interior (centeredPicardTimeDomain h γ τ₀) :=
  ⟨isCompact_centeredPicardTimeDomain h γ τ₀ hγ hτ,
    convex_centeredPicardTimeDomain h γ τ₀,(centeredPicardTimeDomain_radial h γ τ₀ hh hγ hτ).1⟩

theorem timeDomain_norm_le_two {h γ τ₀ : ℝ} (hh : 0≤h) (hγ : 0≤γ) (hγ1 : γ≤1/4)
    (hτ : τ₀≤h) {t : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ₀) : ‖t‖≤2*h := by
  have H := norm_le_of_mem_centeredPicardTimeDomain hγ ht
  have hR := mul_le_mul_of_nonneg_left (add_le_add_left hτ h) (show 0≤2*γ by positivity)
  have hg := mul_le_mul_of_nonneg_right hγ1 hh
  nlinarith

theorem timeDomain_positive_damping {h γ τ₀ : ℝ} (hγ : 0≤γ)
    (hShort : h+2*γ*(h+τ₀)≤1/4) {t : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ₀) :
    0<((Complex.exp t)^2).re := centeredPicardTimeDomain_posDamping hγ hShort ht

end SqrtDiffusion.CurrentMatching.Picard
