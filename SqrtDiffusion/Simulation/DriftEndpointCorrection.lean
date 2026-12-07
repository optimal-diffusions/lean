import SqrtDiffusion.Simulation.DriftHeatAbsolute

/-! # Actual signed endpoint corrections and their genuine integrable sections

This endpoint density is distinct from driftEndpointDensity, the full sampling
density on endpoint/time/internal coordinates. No positivity is asserted.
-/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory Set

/-- Integrate the exact heat correction over its original time/internal coordinates. -/
def driftSignedEndpointCorrection (d n : ℕ) (f : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ q, driftCorrectionIntegrand d n f h x (y,q)
    ∂((volume : Measure (Fin n → ℝ)).prod (volume : Measure (BridgePoints d n)))

/-- Empty time and internal products retain the one original heat kernel. -/
@[simp] theorem driftSignedEndpointCorrection_zero (d : ℕ) (f : DriftFunction d)
    (h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    driftSignedEndpointCorrection d 0 f h x y = heatDensity d h (y-x) := by
  simp [driftSignedEndpointCorrection, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ),
    Measure.volume_pi_eq_dirac (0 : BridgePoints d 0)]

/-- Nonintegrable endpoint sections have zero measure, before using their Bochner values. -/
theorem driftCorrection_sections_integrable_ae (d n : ℕ) (f : DriftFunction d)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0:ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Integrable (fun q => driftCorrectionIntegrand d n f h x (y,q))
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (BridgePoints d n))) :=
  (integrable_driftCorrectionIntegrand_bound d n f hh hβ hf hf_bound x).1.prod_right_ae

/-- The signed endpoint correction is genuinely L1, with the conservative source L2 majorant. -/
theorem integrable_driftSignedEndpointCorrection_bound (d n : ℕ) (f : DriftFunction d)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0:ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (driftSignedEndpointCorrection d n f h x) volume ∧
      (∫ y, |driftSignedEndpointCorrection d n f h x y|) ≤ driftMomentCoefficient n h β 2 := by
  have hi := integrable_driftCorrectionIntegrand_bound d n f hh hβ hf hf_bound x
  have hprod := hi.1
  change Integrable _ ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
    ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (BridgePoints d n)))) at hprod
  refine ⟨hprod.integral_prod_left, ?_⟩
  calc
    _ ≤ ∫ y, ∫ q, |driftCorrectionIntegrand d n f h x (y,q)|
        ∂((volume : Measure (Fin n → ℝ)).prod (volume : Measure (BridgePoints d n))) := by
      apply integral_mono (hprod.integral_prod_left.abs)
        (by simpa only [Real.norm_eq_abs] using hprod.integral_norm_prod_left)
      intro y
      simpa only [Real.norm_eq_abs,driftSignedEndpointCorrection] using
        norm_integral_le_integral_norm (fun q => driftCorrectionIntegrand d n f h x (y,q))
    _ = ∫ q, |driftCorrectionIntegrand d n f h x q| ∂driftCorrectionVolume d n :=
      (integral_prod _ hprod.abs).symm
    _ ≤ _ := hi.2

/-- A bounded measurable signed endpoint test represents the same actual selected-order expectation. -/
theorem driftSignedEndpointCorrection_test_identity
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0:ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ)
    (L : ℝ) (hL : 0 ≤ L) (hφ_bound : ∀ y, |φ y| ≤ L) :
    Integrable (fun y => φ y * driftSignedEndpointCorrection d (ν i) f h x y) volume ∧
    Integrable (fun s => φ (sharedBatch d ν h x F s).1 * driftBaseTerm d ν f h x F s i)
      (sharedSeedLaw d ν) ∧
    (∫ s, φ (sharedBatch d ν h x F s).1 * driftBaseTerm d ν f h x F s i ∂sharedSeedLaw d ν) =
      ∫ y, φ y * driftSignedEndpointCorrection d (ν i) f h x y := by
  have ht := driftBaseTerm_tested_heat_identity d ν f hh hβ hf hf_bound x F i φ hφ L hL hφ_bound
  have hd := (integrable_driftSignedEndpointCorrection_bound d (ν i) f hh hβ hf hf_bound x).1
  have hi : Integrable (fun y => φ y * driftSignedEndpointCorrection d (ν i) f h x y) volume := by
    apply hd.bdd_mul (c := L) hφ.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hφ_bound y)
  refine ⟨hi,ht.2.1,ht.2.2.trans ?_⟩
  rw [integral_prod _ ht.1]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y =>
    integral_const_mul (φ y) (fun q => driftCorrectionIntegrand d (ν i) f h x (y,q)))

end SqrtDiffusion.Simulation
