import SqrtDiffusion.November.PersistenceSynchronous
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory Real Set Function
open SqrtDiffusion.Diffusion
open scoped NNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => C(Icc (0:ℝ) T,E)

structure PersistenceField (f : ℝ → E → E) (T : ℝ) : Prop where
  continuous : Continuous (uncurry f)
  localLip : ∀ M : ℝ,∃ K : ℝ≥0,∀ t∈Icc 0 T,LipschitzOnWith K (f t) (Metric.closedBall 0 M)
  growth : ∃ A C : ℝ,0≤A ∧ 0≤C ∧ ∀ t∈Icc 0 T,∀ x,‖f t x‖≤A+C*‖x‖

theorem PersistenceField.restrict {f : ℝ → E → E} {S T : ℝ} (h : PersistenceField f T) (le : S≤T) :
    PersistenceField f S := by
  refine ⟨h.continuous,fun M => ?_,?_⟩
  · obtain ⟨K,lip⟩ := h.localLip M
    exact ⟨K,fun t ht => lip t ⟨ht.1,ht.2.trans le⟩⟩
  · obtain ⟨A,C,ha,hc,b⟩ := h.growth
    exact ⟨A,C,ha,hc,fun t ht => b t ⟨ht.1,ht.2.trans le⟩⟩

def persistencePrimitive {f : ℝ → E → E} {T : ℝ} (hT : 0≤T) (cf : Continuous (uncurry f))
    (x : Path T) : Path T :=
  let g := fun r => f r (forcingExtension hT x r)
  have cg : Continuous g := cf.comp (continuous_id.prodMk (forcingExtension hT x).continuous)
  ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ),g r,
    (intervalIntegral.differentiable_integral_of_continuous (a:=(0:ℝ)) cg).continuous.comp continuous_subtype_val⟩

def persistenceDriver {f : ℝ → E → E} {T : ℝ} (hT : 0≤T) (cf : Continuous (uncurry f))
    (x : Path T) : Path T := x-persistencePrimitive hT cf x

theorem measurable_persistenceDriver {f : ℝ → E → E} {T : ℝ} (hT : 0≤T) (cf : Continuous (uncurry f)) :
    Measurable (persistenceDriver hT cf) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have c : Continuous (fun q : (Path T) × ℝ => f q.2 (q.1 (projIcc 0 T hT q.2))) :=
    cf.comp (continuous_snd.prodMk (continuous_fst.eval (continuous_projIcc.comp continuous_snd)))
  exact (ContinuousMap.measurable_eval t).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun x r => f r (forcingExtension hT x r))
      c 0 t.val).measurable

/-- Global additive-noise existence by an inactive coordinate truncation. -/
theorem persistenceDriver_surjective {f : ℝ → E → E} {T : ℝ} (hT : 0≤T) (hf : PersistenceField f T) :
    Surjective (persistenceDriver hT hf.continuous) := by
  intro w
  let W := forcingExtension hT w
  obtain ⟨A,C,hA,hC,growth⟩ := hf.growth
  let B := A+C*‖w‖
  have b0 : 0≤B := by dsimp [B];positivity
  let M := gronwallBound 0 C B T
  have m0 : 0≤M := gronwallBound_nonneg le_rfl hC b0 hT
  let U := sqrt (Fintype.card ι)*M+‖w‖
  have u0 : 0≤U := by dsimp [U];positivity
  let F := fun t (y : E) => f t (coordinateClamp M y+W t)
  have inball (t : ℝ) (y : E) : coordinateClamp M y+W t∈Metric.closedBall 0 U := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add (coordinateClamp_norm_bound m0 y) (forcingExtension_norm_le hT w t))
  obtain ⟨K,lip⟩ := hf.localLip U
  have kl t (ht : t∈Icc 0 T) : LipschitzWith K (F t) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    exact ((lip t ht).dist_le_mul _ (inball t y) _ (inball t z)).trans
      (mul_le_mul_of_nonneg_left (by simpa using (coordinateClamp_lipschitz M).dist_le_mul y z) K.coe_nonneg)
  let bound : ℝ≥0 := ⟨A+C*U,by positivity⟩
  obtain ⟨y,hy,cy,dy⟩ := exists_bounded_interval_ode F hT (0:E) bound K kl
    (fun y => (hf.continuous.comp (continuous_id.prodMk (continuous_const.add W.continuous))).continuousOn)
    (fun t ht y => (growth t ht _).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using inball t y) hC) A))
  have ng := interval_ode_norm_le (δ:=0) (C:=C) (ε:=B) cy dy (by simp [hy]) (fun t ht => by
    apply (growth t ht _).trans
    have eq := (norm_add_le (coordinateClamp M (y t)) (W t)).trans
      (add_le_add (coordinateClamp_norm_le m0 _) (forcingExtension_norm_le hT w t))
    dsimp [B]
    linarith only [mul_le_mul_of_nonneg_left eq hC])
  have inactive t (ht : t∈Icc 0 T) : coordinateClamp M (y t)=y t := by
    apply coordinateClamp_eq_self
    exact (ng t ht).trans (gronwallBound_mono le_rfl b0 hC (by simpa using ht.2 : t-0≤T))
  let x : Path T := ⟨fun t => y t+w t,cy.domRestrict.add w.continuous⟩
  have eqx r (hr : r∈Icc 0 T) : forcingExtension hT x r=y r+W r := by
    rw [forcingExtension_of_mem hT x hr];dsimp only [W];rw [forcingExtension_of_mem hT w hr];rfl
  refine ⟨x,ContinuousMap.ext (fun t => ?_)⟩
  have cg : Continuous (fun r => f r (forcingExtension hT x r)) :=
    hf.continuous.comp (continuous_id.prodMk (forcingExtension hT x).continuous)
  have J : (∫ r in (0:ℝ)..t.val,f r (forcingExtension hT x r))=y t-y 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1 (cy.mono (Icc_subset_Icc_right t.2.2)) ?_ (cg.intervalIntegrable _ _)
    intro r hr
    have hr' : r∈Icc 0 T := ⟨hr.1.le,hr.2.le.trans t.2.2⟩
    have d := (hasDerivWithinAt_Ici_of_Icc (show r∈Ico 0 T from ⟨hr.1.le,hr.2.trans_le t.2.2⟩)
      (dy r hr')).mono Ioi_subset_Ici_self
    simpa only [F,inactive r hr',eqx r hr'] using d
  change y t+w t-(∫ r in (0:ℝ)..t.val,f r (forcingExtension hT x r))=w t
  rw [J,hy,sub_zero];abel

theorem persistenceDriver_injective {f : ℝ → E → E} {T : ℝ} (hT : 0≤T) (hf : PersistenceField f T) :
    Injective (persistenceDriver hT hf.continuous) := by
  intro x y same
  let X := forcingExtension hT x
  let Y := forcingExtension hT y
  let v := fun t => f t (X t)-f t (Y t)
  have cv : Continuous v := (hf.continuous.comp (continuous_id.prodMk X.continuous)).sub
    (hf.continuous.comp (continuous_id.prodMk Y.continuous))
  let d := fun t => ∫ r in (0:ℝ)..t,v r
  have cd : Continuous d := (intervalIntegral.differentiable_integral_of_continuous (a:=(0:ℝ)) cv).continuous
  have eq t (ht : t∈Icc 0 T) : X t-Y t=d t := by
    have e := congrArg (fun z : Path T => z ⟨t,ht⟩) same
    change x ⟨t,ht⟩-(∫ r in (0:ℝ)..t,f r (X r))=y ⟨t,ht⟩-(∫ r in (0:ℝ)..t,f r (Y r)) at e
    dsimp [d,v]
    have cx : Continuous (fun r => f r (X r)) := hf.continuous.comp (continuous_id.prodMk X.continuous)
    have cy : Continuous (fun r => f r (Y r)) := hf.continuous.comp (continuous_id.prodMk Y.continuous)
    rw [intervalIntegral.integral_sub (cx.intervalIntegrable 0 t) (cy.intervalIntegrable 0 t)]
    change forcingExtension hT x t-forcingExtension hT y t=_
    rw [forcingExtension_of_mem hT x ht,forcingExtension_of_mem hT y ht]
    linear_combination (norm := abel) e
  obtain ⟨K,lip⟩ := hf.localLip (‖x‖+‖y‖)
  have gr := interval_ode_norm_le (a:=0) (b:=T) (y:=d) (y':=v) (C:=(K:ℝ)) (δ:=0) (ε:=0) cd.continuousOn
    (fun t _ => (intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 t)
      cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt).hasDerivWithinAt)
    (by simp [d]) (fun t ht => by
      have Xb : X t∈Metric.closedBall 0 (‖x‖+‖y‖) := by
        rw [Metric.mem_closedBall,dist_zero_right];exact (forcingExtension_norm_le hT x t).trans (le_add_of_nonneg_right (norm_nonneg _))
      have Yb : Y t∈Metric.closedBall 0 (‖x‖+‖y‖) := by
        rw [Metric.mem_closedBall,dist_zero_right];exact (forcingExtension_norm_le hT y t).trans (le_add_of_nonneg_left (norm_nonneg _))
      simpa only [v,eq t ht,add_zero] using lipschitzOnWith_iff_norm_sub_le.mp (lip t ht) Xb Yb)
  ext t : 1
  have z := gr t t.2
  simp only [gronwallBound_ε0,zero_mul,norm_le_zero_iff] at z
  have e := sub_eq_zero.mp ((eq t t.2).trans z)
  simpa only [X,Y,forcingExtension_of_mem hT x t.2,forcingExtension_of_mem hT y t.2] using e

def persistenceSolve {f : ℝ → E → E} {T : ℝ} (hT : 0≤T) (hf : PersistenceField f T) :
    (Path T) ≃ᵐ (Path T) := by
  let e := Equiv.ofBijective (persistenceDriver hT hf.continuous)
    ⟨persistenceDriver_injective hT hf,persistenceDriver_surjective hT hf⟩
  have m := measurable_persistenceDriver hT hf.continuous
  have em := m.measurableEmbedding (persistenceDriver_injective hT hf)
  exact ⟨e.symm,em.measurable_comp_iff.mp (show Measurable (e ∘ e.symm) by simpa using measurable_id),m⟩

theorem persistenceSolve_equation {f : ℝ → E → E} {T : ℝ} (hT : 0≤T) (hf : PersistenceField f T)
    (w : Path T) (t : Icc 0 T) :
    persistenceSolve hT hf w t=w t+∫ r in (0:ℝ)..t.val,f r (forcingExtension hT (persistenceSolve hT hf w) r) := by
  have e := congrArg (fun x : Path T => x t) ((persistenceSolve hT hf).symm_apply_apply w)
  change persistenceSolve hT hf w t-_=w t at e
  exact sub_eq_iff_eq_add.mp e

end SqrtDiffusion.November
