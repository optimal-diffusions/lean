import SqrtDiffusion.Simulation.DriftHeatAbsolute

/-! # Genuine dimension-free absolute norm of one positive forward heat factor

This is the source's positive displacement divided by twice the positive gap.
Its bound comes from the actual scalar Gaussian projection and heat density.
-/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-- One source forward factor with fixed vector and positive elapsed gap. -/
def heatForwardFactor (d : ℕ) (δ : ℝ) (v z y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪v,y-z⟫/(2*δ)*heatDensity d δ (y-z)

/-- Joint parameter measurability of the original total scalar formula. -/
theorem measurable_heatForwardFactor {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    {δ : Ω → ℝ} {v z y : Ω → EuclideanSpace ℝ (Fin d)}
    (hδ : Measurable δ) (hv : Measurable v) (hz : Measurable z) (hy : Measurable y) :
    Measurable (fun ω => heatForwardFactor d (δ ω) (v ω) (z ω) (y ω)) :=
  ((hv.inner (hy.sub hz)).div (hδ.const_mul 2)).mul
    ((measurable_heatDensity d).comp (hδ.prodMk (hy.sub hz)))

/-- The actual Gaussian projection has dimension-free L1 norm, including v=0 and d=0. -/
lemma integral_abs_stdGaussian_inner_le (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ g, |⟪v,g⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ ‖v‖ := by
  have hi := (Posterior.memLp_two_gaussianProjection v).integrable (by norm_num)
  have hb : ENNReal.ofReal (∫ g, |⟪v,g⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal ‖v‖ := by
    calc
      _ = eLpNorm (fun g => ⟪v,g⟫) 1 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_enorm hi]
        simp only [Real.norm_eq_abs]
      _ ≤ eLpNorm (fun g => ⟪v,g⟫) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ ≤ _ := Posterior.eLpNorm_two_gaussianProjection v
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hb

/-- Positive-gap forward heat factors are genuinely integrable with the original dimension-free bound. -/
theorem integrable_heatForwardFactor_bound (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (v z : EuclideanSpace ℝ (Fin d)) :
    Integrable (heatForwardFactor d δ v z) volume ∧
      (∫ y, |heatForwardFactor d δ v z y|) ≤ ‖v‖/Real.sqrt (2*δ) := by
  let σ := Real.sqrt (2*δ)
  let A := fun g : EuclideanSpace ℝ (Fin d) => z+σ • g
  let G := fun y : EuclideanSpace ℝ (Fin d) => ⟪v,y-z⟫/(2*δ)
  let ρ := fun y : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (heatDensity d δ (y-z))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hA : Measurable A := by fun_prop
  have hG : Measurable G := by fun_prop
  have hρ : Measurable ρ := ((measurable_heatDensity d).comp
    (measurable_const.prodMk (measurable_id.sub measurable_const))).ennreal_ofReal
  have hfin : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ρ y < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hρreal (y) : (ρ y).toReal = heatDensity d δ (y-z) :=
    ENNReal.toReal_ofReal (heatDensity_pos d hδ _).le
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map A =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity ρ := by
    simpa only [A,σ,ρ,heatDensity,Oracle.affineGaussianDensity,sub_zero] using
      Oracle.gaussian_affine_eq_withDensity σ hσ z
  have heq (g) : G (A g) = ⟪v,g⟫/σ := by
    have hs : σ^2 = 2*δ := Real.sq_sqrt (by positivity)
    change ⟪v,z+σ • g-z⟫/(2*δ) = _
    rw [add_sub_cancel_left,inner_smul_right]
    field_simp [hσ.ne',hδ.ne']
    rw [hs]
    ring
  have hiA : Integrable (G ∘ A) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hi := ((Posterior.memLp_two_gaussianProjection v).integrable (by norm_num)).div_const σ
    change Integrable (fun g => G (A g)) _
    simp_rw [heq]
    exact hi
  have hiG : Integrable G ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity ρ) := by
    rw [← hmap]
    exact (integrable_map_measure hG.aestronglyMeasurable hA.aemeasurable).2 hiA
  have hw := (integrable_withDensity_iff_integrable_smul' hρ hfin).1 hiG
  have hi : Integrable (heatForwardFactor d δ v z) volume := by
    convert hw using 1
    funext y
    rw [hρreal]
    exact mul_comm _ _
  refine ⟨hi,?_⟩
  calc
    _ = ∫ y, (ρ y).toReal*|G y| := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        change |G y*heatDensity d δ (y-z)| = (ρ y).toReal*|G y|
        rw [abs_mul,abs_of_nonneg (heatDensity_pos d hδ _).le,hρreal]
        ring)
    _ = ∫ y, |G y| ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity ρ :=
      (integral_withDensity_eq_integral_toReal_smul hρ hfin _).symm
    _ = ∫ g, |G (A g)| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [← hmap]
      exact integral_map hA.aemeasurable (by simpa only [Real.norm_eq_abs] using hG.norm.aestronglyMeasurable)
    _ = (∫ g, |⟪v,g⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin d)))/σ := by
      simp_rw [heq,abs_div,abs_of_pos hσ]
      exact integral_div _ _
    _ ≤ _ := div_le_div_of_nonneg_right (integral_abs_stdGaussian_inner_le d v) hσ.le

end SqrtDiffusion.Simulation
