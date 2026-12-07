import SqrtDiffusion.November.PersistenceNamedTransfer

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def persistenceAbsoluteTime (s T : ℝ) : C(Icc (0:ℝ) T,Icc s (s+T)) :=
  ⟨fun t => ⟨s+t,by linarith [t.2.1],by linarith [t.2.2]⟩,by fun_prop⟩

theorem persistence_brownian_elapsed (s : ℝ) {T : ℝ} (ht : 0≤T) :
    let st : s≤s+T := by linarith
    (vectorPathLaw st ι).map (fun w => w.comp (persistenceAbsoluteTime s T))=vectorPathLaw ht ι := by
  intro st
  let u := persistenceAbsoluteTime s T
  let F := fun w : ScalarPath s (s+T) => w.comp u
  have mf : Measurable F := (ContinuousMap.continuous_precomp u).measurable
  have scal : (scalarPathLaw st).map F=scalarPathLaw ht := by
    rw [scalarPathLaw,Measure.map_map mf (measurable_timeScaledPath _)]
    apply congrArg (Measure.map · unitPathLaw)
    funext w;ext t
    change sqrt (s+T-s)*w (normalizeTime st (u t))=sqrt (T-0)*w (normalizeTime ht t)
    have eq : normalizeTime st (u t)=normalizeTime ht t := by
      ext;change (s+t.val-s)/(s+T-s)=(t.val-0)/(T-0);simp
    rw [eq];simp
  let piF := fun w : ι → ScalarPath s (s+T) => fun i => F (w i)
  have mp : Measurable piF := Measurable.of_eval (fun i => mf.comp (measurable_pi_apply i))
  change ((Measure.pi (fun _ : ι => scalarPathLaw st)).map assemblePath).map (fun w => w.comp u)=_
  rw [Measure.map_map (ContinuousMap.continuous_precomp u).measurable measurable_assemblePath]
  calc
    _=((Measure.pi (fun _ : ι => scalarPathLaw st)).map piF).map assemblePath := by
      rw [Measure.map_map measurable_assemblePath mp];rfl
    _=vectorPathLaw ht ι := by
      rw [show (Measure.pi (fun _ : ι => scalarPathLaw st)).map piF=Measure.pi (fun _ : ι => scalarPathLaw ht) from by
        rw [Measure.pi_map_pi (fun _ => mf.aemeasurable)];simp only [scal]]
      rfl

/-- The elapsed exact law is literally the monitored project's reverse
path kernel at a deterministic absolute-time start. -/
theorem persistence_exact_reverseKernel (π₀ : Measure E) [IsProbabilityMeasure π₀] {D T η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s : ℝ) (he : 0≤η) (ht : 0≤T) (z : E) :
    let st : s≤s+T := by linarith
    (reversePathKernel π₀ hD hm he st z).map (fun w => w.comp (persistenceAbsoluteTime s T)) =
      persistenceWeakLaw ht (persistenceExactField π₀ hD hm s η T he) z (sqrt (2*η)) := by
  intro st
  let u := persistenceAbsoluteTime s T
  let Y := fun w : VectorPath s (s+T) ι => reverseSolutionPath π₀ hD hm he st (z,w)
  have my : Measurable Y := (measurable_reverseSolutionPath π₀ hD hm he st).comp (measurable_const.prodMk measurable_id)
  let B := fun w : VectorPath s (s+T) ι => w.comp u
  have mb : Measurable B := (ContinuousMap.continuous_precomp u).measurable
  rw [reversePathKernel_apply,Measure.map_map mb my]
  apply persistenceWeakLaw_unique _ ht _ z _ B (B ∘ Y) mb (persistence_brownian_elapsed s ht)
  filter_upwards with w
  intro t
  have orig := reverseSolutionPath_equation π₀ hD hm he st (z,w) (u t)
  change Y w (u t)=z+sqrt (2*η) • (w (u t)-w (u ⟨0,le_rfl,ht⟩))+_
  have zero : u ⟨0,le_rfl,ht⟩=⟨s,le_rfl,st⟩ := by ext;change s+0=s;ring
  rw [zero,orig]
  congr 1
  let g := fun r => reverseDrift π₀ η r (forcingExtension st (Y w) r)
  have shift := intervalIntegral.integral_comp_add_left (a:=0) (b:=t.val) g s
  change (∫ r in s..s+t.val,g r)=_
  rw [add_zero] at shift
  rw [←shift]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le t.2.1] at hr
  have tr : r∈Icc 0 T := ⟨hr.1,hr.2.trans t.2.2⟩
  have sr : s+r∈Icc s (s+T) := ⟨by linarith [tr.1],by linarith [tr.2]⟩
  change reverseDrift π₀ η (s+r) (forcingExtension st (Y w) (s+r))=reverseDrift π₀ η (s+r) (forcingExtension ht (B (Y w)) r)
  rw [forcingExtension_of_mem _ _ sr,forcingExtension_of_mem _ _ tr];rfl

end SqrtDiffusion.November
