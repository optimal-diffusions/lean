import SqrtDiffusion.Oracle.Queries
import SqrtDiffusion.Posterior.GaussianTranslationDensity
import SqrtDiffusion.Posterior.GaussianHypercontractivity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Actual retained Gaussian translation and anchor reference law

These fixed-data statements precede adaptive retained-history integration.
No query domination of the implemented adaptive sampler is assumed or claimed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def retainedGaussianTranslation (ζ : E) : Set E := {g | ⟪g, ζ⟫ ≤ 1}

theorem shifted_retained_gaussian_le (ζ : E) :
    ((γ).restrict (retainedGaussianTranslation ζ)).map (fun g => ζ + g) ≤
      ENNReal.ofReal (Real.exp (1 + ‖ζ‖ ^ 2 / 2)) • γ := by
  let S : Set E := {h | ⟪h - ζ, ζ⟫ ≤ 1}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hpre : (MeasurableEquiv.addLeft ζ) ⁻¹' S = retainedGaussianTranslation ζ := by
    ext g
    simp [S, retainedGaussianTranslation, MeasurableEquiv.addLeft]
  have hmap : ((γ).restrict (retainedGaussianTranslation ζ)).map (fun g => ζ + g) =
      ((γ).map (fun g => ζ + g)).restrict S := by
    rw [← hpre]
    exact ((MeasurableEquiv.addLeft ζ).restrict_map γ S).symm
  rw [hmap, Posterior.map_add_stdGaussian_eq_withDensity, restrict_withDensity hS]
  calc
    _ ≤ ((γ).restrict S).withDensity (fun _ =>
        ENNReal.ofReal (Real.exp (1 + ‖ζ‖ ^ 2 / 2))) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hS] with h hh
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hh' : ⟪h - ζ, ζ⟫ ≤ 1 := hh
      have he : ⟪ζ, h⟫ = ⟪h - ζ, ζ⟫ + ‖ζ‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm ζ h]
        ring
      simp only [one_mul, one_pow]
      rw [he]
      linarith
    _ = ENNReal.ofReal (Real.exp (1 + ‖ζ‖ ^ 2 / 2)) • (γ).restrict S :=
      withDensity_const _
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- Uniform Chernoff bound, with no inverse of the displacement norm. -/
theorem gaussian_translation_exception_bound (ζ : E) (L c : ℝ)
    (hL : 0 < L) (hc : 0 < c) (hζ : ‖ζ‖ ^ 2 ≤ c / L) :
    γ {g | 1 < ⟪g, ζ⟫} ≤ ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
  let tChernoff : ℝ := L / c
  have htChernoff : 0 < tChernoff := div_pos hL hc
  let f : E → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (tChernoff * ⟪ζ, g⟫))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hi := Posterior.integrable_exp_inner_stdGaussian ζ tChernoff
  have hmgf : (∫⁻ g, f g ∂γ) = ENNReal.ofReal (Real.exp (tChernoff ^ 2 * ‖ζ‖ ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards [] with g; positivity),
      Posterior.integral_exp_inner_stdGaussian]
  have hmarkov := meas_ge_le_lintegral_div (μ := γ) hf.aemeasurable
    (show ENNReal.ofReal (Real.exp tChernoff) ≠ 0 from (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    ENNReal.ofReal_ne_top
  have hincl : {g : E | 1 < ⟪g, ζ⟫} ⊆ {g | ENNReal.ofReal (Real.exp tChernoff) ≤ f g} := by
    intro g hg
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    change 1 < ⟪g, ζ⟫ at hg
    rw [← real_inner_comm g ζ] at hg
    nlinarith
  have hexp : tChernoff ^ 2 * ‖ζ‖ ^ 2 / 2 - tChernoff ≤ -L / (2 * c) := by
    have hz := (le_div_iff₀ hL).mp hζ
    dsimp [tChernoff]
    field_simp
    nlinarith
  calc
    _ ≤ γ {g | ENNReal.ofReal (Real.exp tChernoff) ≤ f g} := measure_mono hincl
    _ ≤ _ := hmarkov
    _ = ENNReal.ofReal (Real.exp (tChernoff ^ 2 * ‖ζ‖ ^ 2 / 2 - tChernoff)) := by
      rw [hmgf, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)

/-- Adding fresh Gaussian noise gives the actual earlier-time output law. -/
theorem anchor_query_reference_law (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) :
    ((Channel.outputLaw prior u).prod γ).map (fun p => anchorQuery a p.1 p.2) =
      Channel.outputLaw prior (u - Real.log (queryScale a)) := by
  let mix : E × E → E := fun p => (queryScale a)⁻¹ • p.1 +
    (Real.sqrt a * (queryScale a)⁻¹) • p.2
  have hrotation : ((queryScale a)⁻¹) ^ 2 + (Real.sqrt a * (queryScale a)⁻¹) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt ha.le, inv_pow]
    field_simp [(queryScale_pos ha).ne']
    rw [queryScale_sq ha]
  have hmix : MeasurePreserving mix ((γ).prod γ) γ :=
    Posterior.measurePreserving_gaussianMix _ _ hrotation
  have hmixprod : (prior.prod ((γ).prod γ)).map (Prod.map id mix) = prior.prod γ :=
    ((MeasurePreserving.id prior).prod hmix).map_eq
  have hprod : (Channel.outputLaw prior u).prod γ =
      ((prior.prod γ).prod γ).map (fun p : (E × E) × E =>
        (Real.exp u • p.1.1 + p.1.2, p.2)) := by
    have h := Measure.map_prod_map (prior.prod γ) γ
      (f := fun p : E × E => Real.exp u • p.1 + p.2) (g := id)
      (by fun_prop) measurable_id
    rw [Measure.map_id] at h
    convert h using 1
    · rfl
    · apply congrArg (fun f : (E × E) × E → E × E => ((prior.prod γ).prod γ).map f)
      funext p
      rfl
  have htime : Real.exp (u - Real.log (queryScale a)) = (queryScale a)⁻¹ * Real.exp u := by
    rw [Real.exp_sub, Real.exp_log (queryScale_pos ha)]
    ring
  calc
    _ = (prior.prod ((γ).prod γ)).map (fun p : E × (E × E) =>
        anchorQuery a (Real.exp u • p.1 + p.2.1) p.2.2) := by
      rw [hprod, Measure.map_map (by unfold anchorQuery; fun_prop) (by fun_prop),
        ← Measure.prodAssoc_prod, Measure.map_map (by unfold anchorQuery; fun_prop) (by fun_prop)]
      rfl
    _ = ((prior.prod ((γ).prod γ)).map (Prod.map id mix)).map
        (fun p : E × E => Real.exp (u - Real.log (queryScale a)) • p.1 + p.2) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext p
      change (queryScale a)⁻¹ • (Real.exp u • p.1 + p.2.1 + Real.sqrt a • p.2.2) =
        Real.exp (u - Real.log (queryScale a)) • p.1 + mix p.2
      rw [htime]
      dsimp [mix]
      module
    _ = _ := by rw [hmixprod]; rfl

end SqrtDiffusion.Oracle
