import SqrtDiffusion.November.PersistenceContinuousHellinger

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι

instance persistencePR_isProbability (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T R : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s η : ℝ)
    (hH : 0≤H) (hR : 0≤R) (hT : 0≤T) (z : E) : IsProbabilityMeasure (persistencePR π₀ hD hm s H η R T hH hR hT z) :=
  persistenceWeakLaw_prob hT (physicalClipFieldData π₀ hD hm s H η R T hH hR z) z _

def persistenceOverflow (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s η R : ℝ) (hH : 0≤H)
    (hT : 0≤T) (z : E) (w : Path T) :=
  (1/η)*∫ r in (0:ℝ)..T,max (‖(1+η) • posteriorMean π₀ (s+r) (forcingExtension hT w r)-
    persistenceForce π₀ hD hm s H η hH z r‖-R) 0^2

theorem persistence_named_energy (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T η R : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s : ℝ) (he : 0<η) (hR : 0≤R)
    (hH : 0≤H) (hT : 0≤T) (z : E) (w : Path T) :
    persistencePathEnergy hT (fun r => reverseDrift π₀ η (s+r)) (persistencePhysicalDrift π₀ hD hm s H η R hH z)
      (sqrt (2*η)) w = persistenceOverflow π₀ hD hm s η R hH hT z w/2 := by
  have energy := physical_exact_clipped_energy π₀ hD hm s η R T hH hR z (forcingExtension hT w)
  rw [persistencePathEnergy,sq_sqrt (by positivity),intervalIntegral.integral_div]
  refine Eq.trans ?_ energy
  ring

/-- The named exact path P and exact-score clipped path P_R compared on their
entire physical window, with bounded loss transferred back to the Gaussian
guide. The prior needs only the existing second-moment assumption. -/
theorem persistence_named_hellinger (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T η R p : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s : ℝ) (he : 0<η) (hR : 0≤R)
    (hp : 0≤p) (hH : 0≤H) (hT : 0<T) (z : E) (budget : (1+2*p)*(T*R^2/(2*η))≤1) :
    let P := persistenceWeakLaw hT.le (persistenceExactField π₀ hD hm s η T he.le) z (sqrt (2*η))
    let Q := persistencePR π₀ hD hm s H η R T hH hR hT.le z
    let G := persistencePR π₀ hD hm s H η 0 T hH le_rfl hT.le z
    let loss := fun w => min 1 (persistenceOverflow π₀ hD hm s η R hH hT.le z w/2)
    squaredHellinger P Q≤4*(∫ w,loss w ∂Q) ∧
      (∫ w,loss w ∂Q)≤exp 1*(∫ w,loss w ∂G)+exp (-p) := by
  intro P Q G loss
  let a := persistenceExactField π₀ hD hm s η T he.le
  let b := physicalClipFieldData π₀ hD hm s H η R T hH hR z
  let g := physicalClipFieldData π₀ hD hm s H η 0 T hH le_rfl z
  let σ := sqrt (2*η)
  have sp : 0<σ := sqrt_pos.mpr (by positivity)
  let V := persistencePathEnergy hT.le (fun r => reverseDrift π₀ η (s+r)) (persistencePhysicalDrift π₀ hD hm s H η R hH z) σ
  have same (w : Path T) : V w=persistenceOverflow π₀ hD hm s η R hH hT.le z w/2 := persistence_named_energy π₀ hD hm s he hR hH hT.le z w
  have funEq : (fun w => min 1 (V w))=loss := funext (fun w => congrArg (min 1) (same w))
  have cost := persistence_path_hellinger hT a b z sp
  change squaredHellinger P Q≤4*(∫ w,min 1 (V w) ∂Q) at cost
  rw [funEq] at cost
  refine ⟨cost,?_⟩
  have ml : Measurable loss := funEq ▸ (continuous_const.min (continuous_persistencePathEnergy hT.le a b σ)).measurable
  have bd (r : ℝ) (_hr : r∈Icc 0 T) (x : E) :
      ‖persistencePhysicalDrift π₀ hD hm s H η R hH z r x-persistencePhysicalDrift π₀ hD hm s H η 0 hH z r x‖≤R := by
    dsimp only [persistencePhysicalDrift,persistenceClipField]
    simp only [windowClip,zero_div,min_eq_right zero_le_one,zero_smul,add_zero,add_sub_cancel_left]
    exact (windowClip_norm hR _).trans_le (min_le_left _ _)
  apply persistence_bounded_drift_loss hT b g z sp hp hR bd (by simpa only [σ,sq_sqrt (show 0≤2*η by positivity)] using budget) loss ml
  intro w
  rw [←funEq];exact ⟨le_min zero_le_one (persistencePathEnergy_nonneg _ _ _ _ _),min_le_left _ _⟩

/-- Direct event transfer avoids the extra factor from converting H² back
to events. The set may depend on the whole continuous path. -/
theorem persistence_named_event (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T η R p : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s : ℝ) (he : 0<η) (hR : 0≤R)
    (hp : 0≤p) (hH : 0≤H) (hT : 0<T) (z : E) (budget : (1+2*p)*(T*R^2/(2*η))≤1)
    (A : Set (Path T)) (mA : MeasurableSet A) :
    let P := persistenceWeakLaw hT.le (persistenceExactField π₀ hD hm s η T he.le) z (sqrt (2*η))
    let Q := persistencePR π₀ hD hm s H η R T hH hR hT.le z
    let G := persistencePR π₀ hD hm s H η 0 T hH le_rfl hT.le z
    P.real A≤2*Q.real A+4*(exp 1*(∫ w,min 1 (persistenceOverflow π₀ hD hm s η R hH hT.le z w/2) ∂G)+exp (-p)) := by
  intro P Q G
  let a := persistenceExactField π₀ hD hm s η T he.le
  let b := physicalClipFieldData π₀ hD hm s H η R T hH hR z
  let σ := sqrt (2*η)
  have sp : 0<σ := sqrt_pos.mpr (by positivity)
  let V := persistencePathEnergy hT.le (fun r => reverseDrift π₀ η (s+r)) (persistencePhysicalDrift π₀ hD hm s H η R hH z) σ
  let B := 4*(∫ w,min 1 (V w) ∂Q)
  have meas := persistence_borel_loss P Q (show (0:ℝ)≤2 by norm_num) (k:=B)
    (fun f cf uf => persistence_continuous_capped_loss hT a b z sp f cf uf)
    (A.indicator (fun _ => (1:ℝ))) (measurable_const.indicator mA) (fun w => by by_cases h : w∈A <;> simp [h])
  simp only [integral_indicator mA,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at meas
  have comp := (persistence_named_hellinger π₀ hD hm s he hR hp hH hT z budget).2
  change _≤exp 1*(∫ w,min 1 (persistenceOverflow π₀ hD hm s η R hH hT.le z w/2) ∂G)+exp (-p) at comp
  have eq (w : Path T) : V w=persistenceOverflow π₀ hD hm s η R hH hT.le z w/2 := persistence_named_energy π₀ hD hm s he hR hH hT.le z w
  dsimp only [B] at meas;simp_rw [eq] at meas
  linarith

end SqrtDiffusion.November
