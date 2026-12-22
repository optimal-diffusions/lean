import DiffusionLower.Revision20261203.PreprocessingSineActualRatio
import DiffusionLower.Revision20261203.PreprocessingSineRetention

/-! An exact coordinate readout of the ambient original small-smoothing
target. Its scalar payload noise is the actual independent Gaussian of
variance δ, not a change of data law. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {r : ℕ}

def physicalSineCoordinates (y : Euc (r+1)) : Euc r × ℝ :=
  let p := physicalBlockSplit r 1 y
  (p.1,p.2 0)

theorem physicalSineCoordinates_measurable : Measurable (physicalSineCoordinates (r:=r)) := by
  have hx : Measurable (fun p : Euc r × Euc 1 => p.2 0) := by fun_prop
  exact (measurable_fst.prodMk hx).comp (physicalBlockSplit r 1).continuous.measurable

theorem physicalSineCoordinates_add_smul (a : ℝ) (y y' : Euc (r+1)) :
    physicalSineCoordinates (y+a • y') =
      ((physicalSineCoordinates y).1+a • (physicalSineCoordinates y').1,
        (physicalSineCoordinates y).2+a*(physicalSineCoordinates y').2) := by
  unfold physicalSineCoordinates
  simp [map_add,map_smul]

theorem physicalSine_standardGaussian_coordinates :
    (stdGaussian (Euc (r+1))).map physicalSineCoordinates=
      (stdGaussian (Euc r)).prod (gaussianReal 0 1) := by
  let e := physicalBlockSplit r 1
  let proj : Euc 1 → ℝ := fun a => a 0
  let p : Euc r × Euc 1 → Euc r × ℝ := Prod.map id proj
  let G := stdGaussian (Euc (r+1))
  have hp : Measurable p := measurable_id.prodMap (by unfold proj; fun_prop)
  change G.map (p ∘ e)=_
  rw [← Measure.map_map hp e.continuous.measurable]
  unfold G e p
  rw [native_referenceGaussian_blocks_independent,
    ← Measure.map_prod_map _ _ measurable_id (by unfold proj; fun_prop),Measure.map_id]
  exact congrArg (fun μ => (stdGaussian (Euc r)).prod μ)
    (Ambiguity.stdGaussian_map_coordinate (0 : Fin 1))

theorem physicalSinePrior_coordinates (h : ℝ) (sg : Orthant r → Bool) (freq : Orthant r → ℝ) :
    (physicalSinePrior h sg freq).map physicalSineCoordinates=orthantSinePrior h sg freq := by
  let p := physicalSineCoordinates (r:=r)
  let G := stdGaussian (Euc (r+1))
  let H := fun y : Euc r × ℝ => ENNReal.ofReal (orthantSineRatio h sg freq y.1 y.2)
  have hp : Measurable p := physicalSineCoordinates_measurable
  have hH : Measurable H := (orthantSineRatio_measurable h sg freq).ennreal_ofReal
  ext E hE
  rw [Measure.map_apply hp hE,physicalSinePrior,orthantSinePrior,
    withDensity_apply _ (hp hE),withDensity_apply _ hE]
  change (∫⁻ y in p ⁻¹' E, H (p y) ∂G)=_
  rw [← lintegral_indicator (hp hE),← lintegral_indicator hE]
  have hEq :
      (p ⁻¹' E).indicator (fun y => H (p y))=(E.indicator H) ∘ p := by
    ext y
    by_cases hy : p y∈E <;> simp [hy]
  rw [hEq]
  change (∫⁻ y, E.indicator H (p y) ∂G)=_
  rw [← lintegral_map (hH.indicator hE) hp,physicalSine_standardGaussian_coordinates]

def splitSineNoising (δ : ℝ) (p : (Euc r × ℝ) × (Euc r × ℝ)) : Euc r × ℝ :=
  (p.1.1+sqrt δ • p.2.1,p.1.2+sqrt δ*p.2.2)

theorem true_smoothed_sine_coordinates (h : ℝ) (hh : 0<h)
    (sg : Orthant r → Bool) (freq : Orthant r → ℝ) (δ : ℝ) :
    (smoothed (physicalSinePrior h sg freq) δ).map physicalSineCoordinates =
      ((orthantSinePrior h sg freq).prod ((stdGaussian (Euc r)).prod (gaussianReal 0 1))).map
        (splitSineNoising δ) := by
  let G := stdGaussian (Euc (r+1))
  let P := physicalSinePrior h sg freq
  let _ : IsProbabilityMeasure P := physicalSinePrior_probability hh sg freq
  let p := physicalSineCoordinates (r:=r)
  have hp : Measurable p := physicalSineCoordinates_measurable
  let f := fun q : Euc (r+1) × Euc (r+1) => q.1+sqrt δ • q.2
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable (splitSineNoising (r:=r) δ) := by unfold splitSineNoising; fun_prop
  unfold smoothed
  change ((P.prod G).map f).map p = _
  rw [Measure.map_map hp hf,← physicalSinePrior_coordinates,
    ← physicalSine_standardGaussian_coordinates, Measure.map_prod_map _ _ hp hp,
    Measure.map_map hg (hp.prodMap hp)]
  congr 1

end
end DiffusionLower.Revision20261203
