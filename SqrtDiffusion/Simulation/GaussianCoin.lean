import SqrtDiffusion.Simulation.GaussianSquares
import SqrtDiffusion.Simulation.ClippedAcceptance

/-!
# An actual uniform coin from four Gaussian draws

Two independent sums of two squared standard normals have chi-square(2)
laws. Their ratio is interval-uniform. The half scaling in both sums cancels
from the ratio. We retain an explicit denominator-validity flag so the
sampler can return its fallback on every exceptional input.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace SqrtDiffusion.Simulation

abbrev GaussianCoinSeed := (ℝ × ℝ) × (ℝ × ℝ)

/-- Four mutually independent scalar standard Gaussian draws. -/
noncomputable def gaussianCoinLaw : Measure GaussianCoinSeed :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
    ((gaussianReal 0 1).prod (gaussianReal 0 1))

instance : IsProbabilityMeasure gaussianCoinLaw := by
  unfold gaussianCoinLaw
  infer_instance

-- Explicit finite-to-sigma-finite route avoids a large unrelated topological search.
instance : SigmaFinite gaussianCoinLaw := IsFiniteMeasure.toSigmaFinite gaussianCoinLaw

/-- One half of the two-coordinate chi-square statistic; the gamma rate is one. -/
def gaussianPairEnergy (g : ℝ × ℝ) : ℝ := (g.1^2 + g.2^2) / 2

theorem gaussianPairEnergy_nonneg (g : ℝ × ℝ) : 0 ≤ gaussianPairEnergy g := by
  unfold gaussianPairEnergy
  positivity

theorem measurable_gaussianPairEnergy : Measurable gaussianPairEnergy := by
  unfold gaussianPairEnergy
  fun_prop

def gaussianCoinDenominator (g : GaussianCoinSeed) : ℝ :=
  gaussianPairEnergy g.1 + gaussianPairEnergy g.2

def gaussianCoinValid (g : GaussianCoinSeed) : Prop := 0 < gaussianCoinDenominator g

noncomputable def gaussianCoin (g : GaussianCoinSeed) : ℝ :=
  if gaussianCoinDenominator g = 0 then 0 else gaussianPairEnergy g.1 / gaussianCoinDenominator g

theorem gaussianCoinDenominator_nonneg (g : GaussianCoinSeed) : 0 ≤ gaussianCoinDenominator g :=
  add_nonneg (gaussianPairEnergy_nonneg g.1) (gaussianPairEnergy_nonneg g.2)

theorem gaussianCoinValid_iff_ne_zero (g : GaussianCoinSeed) :
    gaussianCoinValid g ↔ gaussianCoinDenominator g ≠ 0 := by
  exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (gaussianCoinDenominator_nonneg g) (Ne.symm h)⟩

theorem measurable_gaussianCoinDenominator : Measurable gaussianCoinDenominator :=
  (measurable_gaussianPairEnergy.comp measurable_fst).add
    (measurable_gaussianPairEnergy.comp measurable_snd)

theorem measurableSet_gaussianCoinValid : MeasurableSet {g | gaussianCoinValid g} :=
  measurableSet_lt measurable_const measurable_gaussianCoinDenominator

theorem gaussianCoin_eq_ratio (g : GaussianCoinSeed) :
    gaussianCoin g = gaussianPairEnergy g.1 / gaussianCoinDenominator g := by
  unfold gaussianCoin
  split_ifs with h
  · simp [h]
  · rfl

theorem measurable_gaussianCoin : Measurable gaussianCoin := by
  simp_rw [funext gaussianCoin_eq_ratio]
  exact (measurable_gaussianPairEnergy.comp measurable_fst).div measurable_gaussianCoinDenominator

theorem gaussianCoin_nonneg (g : GaussianCoinSeed) : 0 ≤ gaussianCoin g := by
  rw [gaussianCoin_eq_ratio]
  exact div_nonneg (gaussianPairEnergy_nonneg g.1)
    (add_nonneg (gaussianPairEnergy_nonneg g.1) (gaussianPairEnergy_nonneg g.2))

theorem gaussianCoin_le_one (g : GaussianCoinSeed) : gaussianCoin g ≤ 1 := by
  by_cases h : gaussianCoinDenominator g = 0
  · simp [gaussianCoin, h]
  · rw [gaussianCoin_eq_ratio]
    have hd : 0 < gaussianCoinDenominator g := lt_of_le_of_ne
      (add_nonneg (gaussianPairEnergy_nonneg g.1) (gaussianPairEnergy_nonneg g.2)) (Ne.symm h)
    apply (div_le_one hd).2
    exact le_add_of_nonneg_right (gaussianPairEnergy_nonneg g.2)

private theorem gaussianPairEnergy_preserving :
    MeasurePreserving gaussianPairEnergy ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (gammaMeasure 1 1) :=
  ⟨measurable_gaussianPairEnergy, gaussian_pair_square_half_law⟩

/-- The denominator is positive almost surely, proved from the actual gamma laws. -/
theorem gaussianCoinValid_ae : ∀ᵐ g ∂gaussianCoinLaw, gaussianCoinValid g := by
  have hp := gaussianPairEnergy_preserving.prod gaussianPairEnergy_preserving
  have hg := gamma_prod_ae_domain 1 1 (by norm_num)
  rw [← hp.map_eq] at hg
  have h := ae_of_ae_map hp.measurable.aemeasurable hg
  filter_upwards [h] with g hg
  exact add_pos hg.1 hg.2

/-- The exact exceptional denominator event is null, while the definition remains total there. -/
theorem gaussianCoin_zero_denominator :
    gaussianCoinLaw {g | gaussianCoinDenominator g = 0} = 0 := by
  apply measure_mono_null (t := {g | ¬gaussianCoinValid g})
  · intro g hg
    change gaussianCoinDenominator g = 0 at hg
    change ¬0 < gaussianCoinDenominator g
    rw [hg]
    exact lt_irrefl 0
  · exact ae_iff.mp gaussianCoinValid_ae

/-- Beta(1,1) agrees with the closed-unit-interval uniform law, including null endpoints. -/
theorem beta_one_one_eq_uniformCoin : betaMeasure 1 1 = uniformCoin := by
  rw [betaMeasure_restrict_density, uniformCoin,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1)]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (betaPDF_measurable _ _) hf]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change 0 < x ∧ x < 1 at hx
  simp [betaPDF, betaPDFReal, hx, beta, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_one]

/-- The four-Gaussian construction has exactly the uniform acceptance-coin law. -/
theorem gaussianCoin_law : gaussianCoinLaw.map gaussianCoin = uniformCoin := by
  have hp := gaussianPairEnergy_preserving.prod gaussianPairEnergy_preserving
  have h := (gamma_ratio_preserving (a := 1) (b := 1) (by norm_num) (by norm_num)).comp hp
  rw [← beta_one_one_eq_uniformCoin]
  convert h.map_eq using 1
  congr 1
  funext g
  exact gaussianCoin_eq_ratio g

/-- Appending the Gaussian block retains an arbitrary raw seed and its dependence structure. -/
theorem gaussianCoin_raw_seed_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (μ.prod gaussianCoinLaw).map (fun w : Ω × GaussianCoinSeed => (w.1, gaussianCoin w.2)) = μ.prod uniformCoin := by
  have hc : MeasurePreserving gaussianCoin gaussianCoinLaw uniformCoin :=
    ⟨measurable_gaussianCoin, gaussianCoin_law⟩
  exact ((MeasurePreserving.id μ).prod hc).map_eq

end SqrtDiffusion.Simulation
