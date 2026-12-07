import SqrtDiffusion.November.PersistenceAdditiveSolution
import SqrtDiffusion.November.PersistenceDriftRegular

open MeasureTheory ProbabilityTheory Set Real Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι
local notation "Pth" => VectorPath 0

theorem persistenceDriver_past {f : ℝ → E → E} {S T : ℝ} (hS : 0≤S) (hST : S≤T)
    (cf : Continuous (uncurry f)) (x : Pth T ι) :
    vectorPast hST (persistenceDriver (hS.trans hST) cf x) =
      persistenceDriver hS cf (vectorPast hST x) := by
  ext t : 1
  change x ⟨t,t.2.1,t.2.2.trans hST⟩-_=x ⟨t,t.2.1,t.2.2.trans hST⟩-_
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  change r∈uIcc 0 t.val at hr
  rw [uIcc_of_le t.2.1] at hr
  have rs : r∈Icc 0 S := ⟨hr.1,hr.2.trans t.2.2⟩
  have rt : r∈Icc 0 T := ⟨rs.1,rs.2.trans hST⟩
  change f r (forcingExtension (hS.trans hST) x r)=f r (forcingExtension hS (vectorPast hST x) r)
  rw [forcingExtension_of_mem _ _ rt,forcingExtension_of_mem _ _ rs]
  rfl

theorem persistenceSolve_past {f : ℝ → E → E} {S T : ℝ} (hS : 0≤S) (hST : S≤T)
    (hf : PersistenceField f T) (w : Pth T ι) :
    vectorPast hST (persistenceSolve (hS.trans hST) hf w) =
      persistenceSolve hS (hf.restrict hST) (vectorPast hST w) := by
  apply (persistenceSolve hS (hf.restrict hST)).symm.injective
  rw [MeasurableEquiv.symm_apply_apply]
  change persistenceDriver hS hf.continuous _=_
  rw [←persistenceDriver_past]
  exact congrArg (vectorPast hST) ((persistenceSolve (hS.trans hST) hf).symm_apply_apply w)

def persistenceNoisePath {T : ℝ} (hT : 0≤T) (z : E) (σ : ℝ) (w : Pth T ι) : Pth T ι :=
  ContinuousMap.const _ z+σ • (w-ContinuousMap.const _ (w ⟨0,le_rfl,hT⟩))

theorem measurable_persistenceNoisePath {T : ℝ} (hT : 0≤T) (z : E) (σ : ℝ) :
    Measurable (persistenceNoisePath hT z σ) := by
  apply ContinuousMap.measurable_iff_eval.mpr;intro t
  exact measurable_const.add (((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval _)).const_smul σ)

theorem persistenceSolve_brownian_adapted {f : ℝ → E → E} {T : ℝ} (hT : 0≤T)
    (hf : PersistenceField f T) (z : E) (σ : ℝ) (t : Icc 0 T) :
    Measurable[brownianHistoryFiltration hT t] (fun w : U × Pth T ι =>
      persistenceSolve hT hf (persistenceNoisePath hT z σ w.2) t) := by
  let t' : Icc 0 t.val := ⟨t,t.2.1,le_rfl⟩
  have m := (ContinuousMap.measurable_eval t').comp (((persistenceSolve t.2.1 (hf.restrict t.2.2)).measurable).comp
    ((measurable_persistenceNoisePath t.2.1 z σ).comp (measurable_prefixObservation_at (H:=U) (ι:=ι) hT t).snd))
  convert m using 1
  funext w
  exact congrArg (fun q : Pth t.val ι => q t') (persistenceSolve_past t.2.1 t.2.2 hf (persistenceNoisePath hT z σ w.2))

def persistenceWeakLaw {T : ℝ} {f : ℝ → E → E} (hT : 0≤T) (hf : PersistenceField f T) (z : E) (σ : ℝ) :=
  (vectorPathLaw hT ι).map (persistenceSolve hT hf ∘ persistenceNoisePath hT z σ)

theorem persistenceWeakLaw_unique {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : ℝ} {f : ℝ → E → E} (hT : 0≤T) (hf : PersistenceField f T) (z : E) (σ : ℝ)
    (B X : Ω → Pth T ι) (mB : Measurable B) (law : μ.map B=vectorPathLaw hT ι)
    (eq : ∀ᵐ w ∂μ,∀ t : Icc 0 T,X w t=z+σ • (B w t-B w ⟨0,le_rfl,hT⟩)+
      ∫ r in (0:ℝ)..t.val,f r (forcingExtension hT (X w) r)) :
    μ.map X=persistenceWeakLaw hT hf z σ := by
  have ae : X=ᵐ[μ] (persistenceSolve hT hf ∘ persistenceNoisePath hT z σ) ∘ B := by
    filter_upwards [eq] with w hw
    apply (persistenceSolve hT hf).symm.injective
    change persistenceDriver hT hf.continuous (X w)=(persistenceSolve hT hf).symm ((persistenceSolve hT hf) _)
    rw [MeasurableEquiv.symm_apply_apply]
    ext t : 1
    exact sub_eq_iff_eq_add.mpr (hw t)
  rw [Measure.map_congr ae,←Measure.map_map ((persistenceSolve hT hf).measurable.comp (measurable_persistenceNoisePath hT z σ)) mB,law]
  rfl

theorem physicalClipFieldData (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η R T : ℝ) (hH : 0≤H) (hR : 0≤R) (z : E) :
    PersistenceField (persistencePhysicalDrift π₀ hD hm s H η R hH z) T := by
  obtain ⟨c,l,g⟩ := persistencePhysicalDrift_regular π₀ hD hm s H η R T hH hR z
  exact ⟨c,l,g⟩

/-- Named exact-score clipped law in eq:exact-clipped-laws on elapsed physical time. -/
def persistencePR (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η R T : ℝ) (hH : 0≤H) (hR : 0≤R) (hT : 0≤T) (z : E) :=
  persistenceWeakLaw hT (physicalClipFieldData π₀ hD hm s H η R T hH hR z) z (sqrt (2*η))

end SqrtDiffusion.November
