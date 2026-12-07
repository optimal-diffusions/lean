import SqrtDiffusion.Posterior.GaussianProjectionMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation

variable {ι : Type*} [Fintype ι]

/-- One adapted Gaussian factor has the sharp dimension-free real-order bound. -/
theorem adaptedGaussianFactor_memLp_bound (p β : ℝ) (hp : 2 ≤ p)
    (_hβ : 0 ≤ β) (u : EuclideanSpace ℝ ι) (hu : ‖u‖ ≤ β) :
    MemLp (fun g => ⟪u, g⟫ / Real.sqrt 2) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => ⟪u, g⟫ / Real.sqrt 2) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (β * Real.sqrt (p - 1) / Real.sqrt 2) := by
  have h := Posterior.gaussianProjection_memLp_bound p hp u
  refine ⟨?_, ?_⟩
  · simpa only [div_eq_mul_inv, mul_comm] using h.1.const_mul (Real.sqrt 2)⁻¹
  simp_rw [div_eq_mul_inv, mul_comm _ (Real.sqrt 2)⁻¹]
  change eLpNorm ((Real.sqrt 2)⁻¹ • (fun g : EuclideanSpace ℝ ι => ⟪u, g⟫)) _ _ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt 2)⁻¹ *
        ENNReal.ofReal (Real.sqrt (p - 1) * ‖u‖) := mul_le_mul_right h.2 _
    _ ≤ ENNReal.ofReal (Real.sqrt 2)⁻¹ *
        ENNReal.ofReal (Real.sqrt (p - 1) * β) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg 2))]; congr 1; ring

/-- Tonelli form of the conditional real moment estimate. -/
theorem adaptedGaussianFactor_lintegral_bound (p β : ℝ) (hp : 2 ≤ p)
    (hβ : 0 ≤ β) (u : EuclideanSpace ℝ ι) (hu : ‖u‖ ≤ β) :
    (∫⁻ g, ‖⟪u, g⟫ / Real.sqrt 2‖ₑ ^ p ∂stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (β * Real.sqrt (p - 1) / Real.sqrt 2) ^ p := by
  have h := adaptedGaussianFactor_memLp_bound p β hp hβ u hu
  have hp0 : 0 < p := by linarith
  have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal
    (show ENNReal.ofReal p ≠ 0 by positivity) ENNReal.ofReal_ne_top h.1.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp0.le] at heq
  have heq' : (∫⁻ g, ‖⟪u, g⟫ / Real.sqrt 2‖ₑ ^ p ∂stdGaussian (EuclideanSpace ℝ ι)) =
      eLpNorm (fun g => ⟪u, g⟫ / Real.sqrt 2) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ^ p := by
    rw [heq, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  rw [heq']
  exact ENNReal.rpow_le_rpow h.2 hp0.le

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A backward-conditioning step, valid before any integrability has been established. -/
theorem adaptedGaussianStep_lintegral_bound (p β : ℝ) (hp : 2 ≤ p)
    (hβ : 0 ≤ β) (w : α → ℝ) (u : α → EuclideanSpace ℝ ι)
    (hw : Measurable w) (hu : Measurable u) (hub : ∀ a, ‖u a‖ ≤ β) :
    (∫⁻ z, ‖w z.1 * (⟪u z.1, z.2⟫ / Real.sqrt 2)‖ₑ ^ p
      ∂μ.prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
    (∫⁻ a, ‖w a‖ₑ ^ p ∂μ) *
      ENNReal.ofReal (β * Real.sqrt (p - 1) / Real.sqrt 2) ^ p := by
  rw [lintegral_prod _ (by fun_prop)]
  dsimp only
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ p by linarith)]
  have hc (a : α) :
      (∫⁻ y, ‖w a‖ₑ ^ p * ‖⟪u a, y⟫ / Real.sqrt 2‖ₑ ^ p
        ∂stdGaussian (EuclideanSpace ℝ ι)) =
      ‖w a‖ₑ ^ p * ∫⁻ y, ‖⟪u a, y⟫ / Real.sqrt 2‖ₑ ^ p
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
    apply lintegral_const_mul
    fun_prop
  simp_rw [hc]
  calc
    _ ≤ ∫⁻ a, ‖w a‖ₑ ^ p *
        ENNReal.ofReal (β * Real.sqrt (p - 1) / Real.sqrt 2) ^ p ∂μ := by
      apply lintegral_mono
      intro a
      exact mul_le_mul_right (adaptedGaussianFactor_lintegral_bound p β hp hβ (u a) (hub a)) _
    _ = _ := lintegral_mul_const _ (by fun_prop)

/-- The conditional Gaussian step multiplies the previous Lᵖ bound by the Gaussian scale. -/
theorem adaptedGaussianStep_memLp_bound (p β C : ℝ) (hp : 2 ≤ p)
    (hβ : 0 ≤ β) (hC : 0 ≤ C) (w : α → ℝ) (u : α → EuclideanSpace ℝ ι)
    (hw : Measurable w) (hu : Measurable u) (hub : ∀ a, ‖u a‖ ≤ β)
    (hwlp : eLpNorm w (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    MemLp (fun z => w z.1 * (⟪u z.1, z.2⟫ / Real.sqrt 2)) (ENNReal.ofReal p)
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) ∧
    eLpNorm (fun z => w z.1 * (⟪u z.1, z.2⟫ / Real.sqrt 2)) (ENNReal.ofReal p)
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
      ENNReal.ofReal (C * (β * Real.sqrt (p - 1) / Real.sqrt 2)) := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := by positivity
  have hwp := eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top
    hw.aestronglyMeasurable (μ := μ)
  rw [ENNReal.toReal_ofReal hp0.le] at hwp
  have hwint : (∫⁻ a, ‖w a‖ₑ ^ p ∂μ) ≤ ENNReal.ofReal C ^ p := by
    have := ENNReal.rpow_le_rpow hwlp hp0.le
    rw [hwp, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at this
    exact this
  have hbound : eLpNorm (fun z => w z.1 * (⟪u z.1, z.2⟫ / Real.sqrt 2))
      (ENNReal.ofReal p) (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
      ENNReal.ofReal (C * (β * Real.sqrt (p - 1) / Real.sqrt 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top (by fun_prop),
      ENNReal.toReal_ofReal hp0.le]
    calc
      _ ≤ ((ENNReal.ofReal C ^ p) *
          ENNReal.ofReal (β * Real.sqrt (p - 1) / Real.sqrt 2) ^ p) ^ (1 / p) := by
        apply ENNReal.rpow_le_rpow _ (by positivity)
        exact (adaptedGaussianStep_lintegral_bound p β hp hβ w u hw hu hub).trans
          (mul_le_mul_left hwint _)
      _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ← ENNReal.ofReal_mul hC]
  exact ⟨hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

/-- Once the moment bound has established integrability, the last Gaussian factor has mean zero. -/
theorem adaptedGaussianStep_integral_eq_zero [IsFiniteMeasure μ]
    (p β C : ℝ) (hp : 2 ≤ p) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (w : α → ℝ) (u : α → EuclideanSpace ℝ ι)
    (hw : Measurable w) (hu : Measurable u) (hub : ∀ a, ‖u a‖ ≤ β)
    (hwlp : eLpNorm w (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    Integrable (fun z => w z.1 * (⟪u z.1, z.2⟫ / Real.sqrt 2))
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) ∧
    (∫ z, w z.1 * (⟪u z.1, z.2⟫ / Real.sqrt 2)
      ∂μ.prod (stdGaussian (EuclideanSpace ℝ ι))) = 0 := by
  have hm := (adaptedGaussianStep_memLp_bound p β C hp hβ hC w u hw hu hub hwlp).1
  have hi := hm.integrable (show 1 ≤ ENNReal.ofReal p by
    exact ENNReal.one_le_ofReal.mpr (by linarith))
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  have hz (a : α) : (∫ g, w a * (⟪u a, g⟫ / Real.sqrt 2)
      ∂stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    rw [integral_const_mul, integral_div,
      show (∫ g, ⟪u a, g⟫ ∂stdGaussian (EuclideanSpace ℝ ι)) = 0 from
        integral_strongDual_stdGaussian (innerSL ℝ (u a))]
    simp
  simp only [hz, integral_zero]

/-- Appending one independent Gaussian realizes the next finite Gaussian array. -/
theorem gaussianSnoc_preserving (n : ℕ) :
    MeasurePreserving
      (fun z : (Fin n → EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι => Fin.snoc z.1 z.2)
      ((Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι)).prod
        (stdGaussian (EuclideanSpace ℝ ι)))
      (Measure.pi fun _ : Fin (n + 1) => stdGaussian (EuclideanSpace ℝ ι)) := by
  have hh := ((measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => stdGaussian (EuclideanSpace ℝ ι)) (Fin.last n)).symm).comp
      (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))
        (ν := stdGaussian (EuclideanSpace ℝ ι)))
  convert hh using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- The independent last Gaussian can be appended while retaining arbitrary history. -/
theorem adaptedGaussianSnoc_preserving [SFinite μ] (n : ℕ) :
    MeasurePreserving
      (fun z : (α × (Fin n → EuclideanSpace ℝ ι)) × EuclideanSpace ℝ ι =>
        (z.1.1, Fin.snoc z.1.2 z.2))
      ((μ.prod (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))).prod
        (stdGaussian (EuclideanSpace ℝ ι)))
      (μ.prod (Measure.pi fun _ : Fin (n + 1) => stdGaussian (EuclideanSpace ℝ ι))) := by
  exact ((MeasurePreserving.id μ).prod (gaussianSnoc_preserving n)).comp
    (measurePreserving_prodAssoc μ (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))
      (stdGaussian (EuclideanSpace ℝ ι)))

end SqrtDiffusion.Simulation
