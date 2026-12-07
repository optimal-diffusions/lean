import SqrtDiffusion.November.PersistencePathInterpolation

open MeasureTheory ProbabilityTheory Real Set Filter Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι
local notation "Hist" => WindowHistory E
local notation "G" n => windowHistoryReference ι n

def persistenceMeshPath {T : ℝ} (ht : 0<T) (b : ℝ → E → E) (z : E) (σ : ℝ) (n : ℕ) :=
  persistenceSamplePath ht (persistenceEulerState b (dyadicMeshPoint 0 T n) (dyadicMeshWidth 0 T n) (σ*sqrt (dyadicMeshWidth 0 T n)) z) (2^n)

def persistenceMeshShift (T : ℝ) (a b : ℝ → E → E) (z : E) (σ : ℝ) (n : ℕ) :=
  persistenceEulerShift a b (dyadicMeshPoint 0 T n) (dyadicMeshWidth 0 T n) (σ*sqrt (dyadicMeshWidth 0 T n)) z

def persistencePathEnergy {T : ℝ} (ht : 0≤T) (a b : ℝ → E → E) (σ : ℝ) (w : Path T) :=
  ∫ r in (0:ℝ)..T,‖a r (forcingExtension ht w r)-b r (forcingExtension ht w r)‖^2/σ^2

theorem continuous_persistencePathEnergy {T : ℝ} (ht : 0≤T) {a b : ℝ → E → E} (ha : PersistenceField a T)
    (hb : PersistenceField b T) (σ : ℝ) : Continuous (persistencePathEnergy ht a b σ) := by
  let x := fun q : (Path T) × ℝ => q.1 (projIcc 0 T ht q.2)
  have cx : Continuous x := continuous_fst.eval (continuous_projIcc.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun w r => ‖a r (forcingExtension ht w r)-b r (forcingExtension ht w r)‖^2/σ^2)
    ((((ha.continuous.comp (continuous_snd.prodMk cx)).sub (hb.continuous.comp (continuous_snd.prodMk cx))).norm.pow 2).div_const _) _ _

theorem persistencePathEnergy_nonneg {T : ℝ} (ht : 0≤T) (a b : ℝ → E → E) (σ : ℝ) (w : Path T) :
    0≤persistencePathEnergy ht a b σ w := intervalIntegral.integral_nonneg ht (fun _ _ => by positivity)

theorem measurable_persistenceMeshPath {T : ℝ} (ht : 0<T) {b : ℝ → E → E} (hb : PersistenceField b T) (z : E) (σ : ℝ) (n : ℕ) :
    Measurable (persistenceMeshPath ht b z σ n) := measurable_persistenceSamplePath _ _ (measurable_persistenceEulerState _ (fun _ =>
      (hb.continuous.comp (continuous_const.prodMk continuous_id)).measurable) _ _ _ _) _

theorem measurable_persistenceMeshShift {T : ℝ} {a b : ℝ → E → E} (ha : PersistenceField a T)
    (hb : PersistenceField b T) (z : E) (σ : ℝ) (n j : ℕ) : Measurable (persistenceMeshShift T a b z σ n j) := by
  let t := dyadicMeshPoint 0 T n
  let d := dyadicMeshWidth 0 T n
  let Y := persistenceEulerState b t d (σ*sqrt d) z
  have mb r : Measurable (b r) := (hb.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have ma r : Measurable (a r) := (ha.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have my := measurable_persistenceEulerState b mb t d (σ*sqrt d) z j
  exact (((ma (t j)).comp my).sub ((mb (t j)).comp my)).const_smul (d/(σ*sqrt d))

theorem persistenceMeshPath_recenter {T : ℝ} (ht : 0<T) (a b : ℝ → E → E) (z : E) {σ : ℝ} (sp : 0<σ) (n : ℕ) (w : Hist (2^n)) :
    persistenceMeshPath ht b z σ n (persistenceRecenter (persistenceMeshShift T a b z σ n) (2^n) w)=
      persistenceMeshPath ht a z σ n w := by
  let d := dyadicMeshWidth 0 T n
  have h : σ*sqrt d≠0 := (mul_pos sp (sqrt_pos.mpr (by dsimp [d,dyadicMeshWidth];positivity))).ne'
  ext r : 1
  dsimp only [persistenceMeshPath,persistenceSamplePath,ContinuousMap.comp_apply,persistenceBernstein,ContinuousMap.coe_mk]
  apply Finset.sum_congr rfl;intro k _
  apply congrArg (_ • ·)
  exact persistenceNode_recenter _ _ _ (persistenceEulerState_recenter a b _ d _ h z) k _ w

private theorem measurableObs {T : ℝ} (ht : 0<T) (n j : ℕ) :
    Measurable (persistenceObserved (persistenceObsCell (U:=Unit) (ι:=ι) ht.le n) j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have eval (r : Icc 0 T) : Measurable (fun w : Unit × Path T => w.2 r) := (ContinuousMap.measurable_eval (Y:=E) r).comp (measurable_snd (α:=Unit))
    exact ih.prodMk (((eval _).sub (eval _)).const_smul ((sqrt (dyadicMeshWidth 0 T n))⁻¹))

private theorem bounded_expectation_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ) (mf : ∀ n,Measurable (f n)) (g : Ω → ℝ)
    (bounds : ∀ n w,f n w∈Icc 0 1) (conv : ∀ w,Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Tendsto (fun n => ∫ w,f n w ∂μ) atTop (𝓝 (∫ w,g w ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun n => (mf n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (fun w => by rw [Real.norm_of_nonneg (bounds n w).1];exact (bounds n w).2))
    (ae_of_all _ conv)

private theorem mesh_integral_transport {T : ℝ} (ht : 0<T) (n : ℕ) (f : Hist (2^n) → ℝ) (mf : Measurable f) :
    (∫ x,f x ∂G (2^n))=∫ w,f (persistenceObserved (persistenceObsCell ht.le n) (2^n) w) ∂(Measure.dirac ()).prod (vectorPathLaw ht.le ι) := by
  rw [←persistenceObserved_law ht (Measure.dirac ()) n (2^n) le_rfl,integral_map (measurableObs ht n _).aemeasurable mf.aestronglyMeasurable]

theorem persistenceMeshPath_loss_limit {T : ℝ} (ht : 0<T) {b : ℝ → E → E} (hb : PersistenceField b T)
    (z : E) (σ : ℝ) (φ : (Path T) → ℝ) (cφ : Continuous φ) (unit : ∀ w,φ w∈Icc 0 1) :
    Tendsto (fun n => ∫ x,φ (persistenceMeshPath ht b z σ n x) ∂G (2^n)) atTop
      (𝓝 (∫ w,φ w ∂persistenceWeakLaw ht.le hb z σ)) := by
  let obs n := persistenceObserved (persistenceObsCell (U:=Unit) (ι:=ι) ht.le n) (2^n)
  let F n := persistenceMeshPath ht b z σ n
  let X := persistenceSolve ht.le hb ∘ persistenceNoisePath ht.le z σ
  have mX := (persistenceSolve ht.le hb).measurable.comp (measurable_persistenceNoisePath ht.le z σ)
  have mf n := cφ.measurable.comp (measurable_persistenceMeshPath ht hb z σ n)
  have eq n := mesh_integral_transport ht n (fun x => φ (F n x)) (mf n)
  change Tendsto (fun n => ∫ x,φ (F n x) ∂G (2^n)) _ _
  simp_rw [eq]
  have h := bounded_expectation_limit ((Measure.dirac ()).prod (vectorPathLaw ht.le ι))
    (fun n w => φ (F n (obs n w))) (fun n => (mf n).comp (measurableObs ht n _))
    (fun w => φ (X w.2)) (fun _ _ => unit _) (fun w => cφ.continuousAt.tendsto.comp (persistenceSamplePath_limit ht hb z σ w))
  convert h using 2
  rw [persistenceWeakLaw,integral_map mX.aemeasurable cφ.aestronglyMeasurable,integral_fun_snd (fun w => φ (X w))]
  simp [X]

theorem persistenceMeshBudget_mean_limit {T : ℝ} (ht : 0<T) {a b : ℝ → E → E} (ha : PersistenceField a T)
    (hb : PersistenceField b T) (z : E) {σ : ℝ} (sp : 0<σ) :
    let v := persistenceMeshShift T a b z σ
    Tendsto (fun n => ∫ x,persistenceBudget (v n) (2^n) x ∂G (2^n)) atTop
      (𝓝 (∫ w,min 1 (persistencePathEnergy ht.le a b σ w) ∂persistenceWeakLaw ht.le hb z σ)) := by
  intro v
  let obs n := persistenceObserved (persistenceObsCell (U:=Unit) (ι:=ι) ht.le n) (2^n)
  let X := persistenceSolve ht.le hb ∘ persistenceNoisePath ht.le z σ
  have mX := (persistenceSolve ht.le hb).measurable.comp (measurable_persistenceNoisePath ht.le z σ)
  have mb n : Measurable (persistenceBudget (v n) (2^n)) := measurable_const.min
    (measurable_persistenceAccum (v n) (measurable_persistenceMeshShift ha hb z σ n) _)
  have eq n := mesh_integral_transport ht n (persistenceBudget (v n) (2^n)) (mb n)
  simp_rw [eq]
  have h := bounded_expectation_limit ((Measure.dirac ()).prod (vectorPathLaw ht.le ι))
    (fun n w => persistenceBudget (v n) (2^n) (obs n w)) (fun n => (mb n).comp (measurableObs ht n _))
    (fun w => min 1 (persistencePathEnergy ht.le a b σ (X w.2))) (fun n x => ⟨le_min zero_le_one (persistenceAccum_nonneg _ _ _),min_le_left _ _⟩)
    (fun w => persistenceBudget_limit ht ha hb z sp w)
  convert h using 2
  rw [persistenceWeakLaw,integral_map mX.aemeasurable (continuous_const.min (continuous_persistencePathEnergy ht.le ha hb σ)).aestronglyMeasurable,
    integral_fun_snd (fun w => min 1 (persistencePathEnergy ht.le a b σ (X w)))]
  simp [X]

/-- Comparison for continuous path losses. Both laws solve the named SDEs,
and the bounded cost is integrated only on the second physical path law. -/
theorem persistence_continuous_capped_loss {T : ℝ} (ht : 0<T) {a b : ℝ → E → E}
    (ha : PersistenceField a T) (hb : PersistenceField b T) (z : E) {σ : ℝ} (sp : 0<σ)
    (φ : (Path T) → ℝ) (cφ : Continuous φ) (unit : ∀ w,φ w∈Icc 0 1) :
    (∫ w,φ w ∂persistenceWeakLaw ht.le ha z σ)≤2*(∫ w,φ w ∂persistenceWeakLaw ht.le hb z σ)+
      4*(∫ w,min 1 (persistencePathEnergy ht.le a b σ w) ∂persistenceWeakLaw ht.le hb z σ) := by
  have cost := persistenceMeshBudget_mean_limit ht ha hb z sp
  apply le_of_tendsto_of_tendsto' (persistenceMeshPath_loss_limit ht ha z σ φ cφ unit)
    (((persistenceMeshPath_loss_limit ht hb z σ φ cφ unit).const_mul 2).add (cost.const_mul 4))
  intro n
  let loss := fun x => φ (persistenceMeshPath ht b z σ n x)
  have h := persistence_capped_loss (persistenceMeshShift T a b z σ n) (measurable_persistenceMeshShift ha hb z σ n) (2^n)
    loss (cφ.measurable.comp (measurable_persistenceMeshPath ht hb z σ n)) (fun _ => unit _)
  dsimp only [loss] at h
  simpa only [persistenceMeshPath_recenter ht a b z sp] using h

end SqrtDiffusion.November
