import SqrtDiffusion.November.PersistenceNamedEndpoint

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

instance persistenceWeakLaw_prob {T : ℝ} {f : ℝ → E → E} (hT : 0≤T) (hf : PersistenceField f T)
    (z : E) (σ : ℝ) : IsProbabilityMeasure (persistenceWeakLaw hT hf z σ) :=
  (Measure.isProbabilityMeasure_map_iff ((persistenceSolve hT hf).measurable.comp
    (measurable_persistenceNoisePath hT z σ)).aemeasurable).mpr inferInstance

theorem persistenceWeakLaw_past {S T : ℝ} {f : ℝ → E → E} (hS : 0≤S) (st : S≤T) (hf : PersistenceField f T)
    (z : E) (σ : ℝ) :
    (persistenceWeakLaw (hS.trans st) hf z σ).map (vectorPast st) = persistenceWeakLaw hS (hf.restrict st) z σ := by
  have cut := congrArg (fun m : Measure (VectorPath 0 S ι × VectorPath S T ι) => m.map Prod.fst)
    (vectorPathLaw_cut (ι:=ι) hS st)
  rw [Measure.map_map measurable_fst ((measurable_vectorPast st).prodMk (measurable_vectorFuture hS st)),
    Measure.map_fst_prod,measure_univ,one_smul] at cut
  have prior : (vectorPathLaw (hS.trans st) ι).map (vectorPast st)=vectorPathLaw hS ι := cut
  let full := (persistenceSolve (hS.trans st) hf) ∘ persistenceNoisePath (hS.trans st) z σ
  let short := (persistenceSolve hS (hf.restrict st)) ∘ persistenceNoisePath hS z σ
  have ss : Measurable short := (persistenceSolve hS _).measurable.comp (measurable_persistenceNoisePath hS z σ)
  have sf : Measurable full := (persistenceSolve _ hf).measurable.comp (measurable_persistenceNoisePath _ z σ)
  have eq : vectorPast st ∘ full=short ∘ vectorPast st :=
    funext fun w => persistenceSolve_past hS st hf (persistenceNoisePath _ z σ w)
  change ((vectorPathLaw _ ι).map full).map _=(vectorPathLaw _ ι).map short
  rw [Measure.map_map (measurable_vectorPast st) sf,eq,←Measure.map_map ss (measurable_vectorPast st),prior]

/-- Numerical persistence row for the named clipped law on the *whole*
window, evaluated at an arbitrary positive lag at most h. -/
theorem persistencePR_scheduled_high (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s T η p ch C L K : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : 0<ch) (hL : 0<L) (he : 0<η) (he1 : η≤1) (hC : 0≤C)
    (small : 3*ch*C^2≤2) (hT : 0<T) (z : E) :
    let sh := ch/(4*p)
    let h := 4*sh/L
    let R := C*(2*sqrt (η*sh/h))
    ∀ lag : T≤h,
    let nn := hT.le.trans lag
    let hR : 0≤R := (persistence_schedule_energy hp hc hL he hC lag small).1
    let high := {x | K<sqrt (covarianceEnergy π₀ (s+T) x)}
    (persistencePR π₀ hD hm s h η R h nn hR nn z).real
      {w | w ⟨T,hT.le,lag⟩∈high} ≤ exp 1*(regularStartAffineEndpoint π₀ hD hm s h nn η T z).real high+exp (-p) := by
  intro sh h R lag nn hR high
  let dat := physicalClipFieldData π₀ hD hm s h η R h nn hR z
  let σ := sqrt (2*η)
  have mhigh : MeasurableSet high := (isOpen_persistence_high π₀ (memLp_prior_of_nn_moment π₀ hm) _ _).measurableSet
  have hfull := persistenceWeakLaw_past hT.le lag dat z σ
  let S := persistencePR π₀ hD hm s h η R T nn hR hT.le z
  let W := persistencePR π₀ hD hm s h η R h nn hR nn z
  let e := fun w : VectorPath 0 h ι => w ⟨T,hT.le,lag⟩
  let eS := fun w : VectorPath 0 T ι => w ⟨T,hT.le,le_rfl⟩
  have laws : W.map e = S.map eS := by
    rw [show e=eS ∘ vectorPast lag from rfl,←Measure.map_map (ContinuousMap.measurable_eval _) (measurable_vectorPast lag)]
    exact congrArg (fun m => m.map eS) hfull
  have cap := persistencePR_endpoint_high (s:=s) (K:=K) π₀ hD hm hT lag he he1 hR (zero_le_one.trans hp) z
    (persistence_schedule_energy hp hc hL he hC lag small).2
  change S.map eS high≤_ at cap
  rw [←laws,Measure.map_apply (ContinuousMap.measurable_eval _) mhigh] at cap
  let G := regularStartAffineEndpoint π₀ hD hm s h nn η T z
  let prob : IsProbabilityMeasure G := (Measure.isProbabilityMeasure_map_iff (by
    fun_prop)).mpr inferInstance
  change W (e ⁻¹' high)≤windowExp 1*G high+windowExp (-p) at cap
  have le := ENNReal.toReal_mono (show windowExp 1*G high+windowExp (-p)≠∞ by
    unfold windowExp;finiteness) cap
  rw [ENNReal.toReal_add (show windowExp 1*G high≠∞ by unfold windowExp;finiteness) (show windowExp (-p)≠∞ by unfold windowExp;finiteness)] at le
  change (W (e ⁻¹' high)).toReal≤exp 1*(G high).toReal+exp (-p)
  simpa only [windowExp,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] using le

end SqrtDiffusion.November
