import SqrtDiffusion.CurrentMatching.Auxiliary.BoundedApproximation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The bounded approximation kernel approximates every original weak-solution
endpoint, at every label; no measurable selection of solutions is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Auxiliary
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation.OneCoin (subdivisionSeedLaw)
variable {L Ω : Type*} [MeasurableSpace L] [MeasurableSpace Ω] {d : ℕ} {h eta : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

variable {hh : 0≤h} {x : EuclideanSpace ℝ (Fin d)}
variable {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B X : Ω → VectorPath 0 h (Fin d)}

def weakEndpointLaw (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) : ProbabilityMeasure E :=
  ⟨(weakPathLaw hsol).map (fun w => w ⟨h,hh,le_rfl⟩),(Measure.isProbabilityMeasure_map_iff (continuous_eval_const (⟨h,hh,le_rfl⟩ : Icc (0:ℝ) h)).measurable.aemeasurable).2 inferInstance⟩

theorem weakEndpointLaw_eq (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    (weakEndpointLaw hsol : Measure E)=Q.map (fun omega => X omega ⟨h,hh,le_rfl⟩) := by
  change (weakPathLaw hsol).map (fun w => w ⟨h,hh,le_rfl⟩)=_
  rw [weakPathLaw,Measure.map_map (continuous_eval_const (⟨h,hh,le_rfl⟩ : Icc (0:ℝ) h)).measurable hsol.measurable]
  rfl

theorem boundedApproximation_tv (hh : 0≤h) (heta : 0<eta)
    (f : L → ℝ → E → E) (start : L → E) (beta epsilon : ℝ)
    (hbeta : 0≤beta) (hepsilon : 0<epsilon) (hepsilonhi : epsilon<1/4)
    (hf : Measurable (fun p : (L × Icc (0:ℝ) h) × E => f p.1.1 p.1.2 p.2)) (hx : Measurable start)
    (hbound : ∀ l (t : Icc (0:ℝ) h) y,‖f l t y‖≤beta) (l : L)
    (hsol : IsWeakAdditiveSolution hh eta (start l) (f l) F Q B X) :
    SqrtDiffusion.totalVariationDistance (weakEndpointLaw hsol)
      (boundedApproximationKernel hh f start beta eta epsilon hf hx l)≤epsilon := by
  have hfl : Measurable (fun p : Icc (0:ℝ) h × E => f l p.1 p.2):=
    hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => start l) 0 h:=
    (LipschitzWith.const (start l)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hsol' : IsWeakAdditiveSolution hh eta ((fun _ : ℝ => start l) 0)
      (intervalACReferenceDrift h 0 (fun _ => start l) (f l)) F Q B X := by
    simpa only [intervalACReferenceDrift_const] using hsol
  have H:=bounded_drift_intervalAC_borel_weak_source eta 0 h beta heta (le_refl 0) hh hbeta
    (fun _ => start l) hAC (f l) hfl (hbound l) hsol' 512 epsilon (le_refl 512) hepsilon hepsilonhi
  dsimp only at H
  rcases H with ⟨hP,hS,_hAbs,_hInt,_hLog,hTV,_hCount,_hZero⟩
  have hRun (q : ApproximationSeed d beta eta h epsilon) :
      (run (intervalDriftOracle hh (f l))
        (physPrescribedProgram d (fun u y => intervalDriftAsk (projIcc 0 h hh u) y)
          eta 0 (intervalACExtension h (fun _ => start l)) 512 beta h
          (approximationOrder beta eta h epsilon) (start l) q)).1.1=
        boundedApproximationEndpoint hh f start beta eta epsilon (l,q) := by
    simp only [boundedApproximationEndpoint,physPrescribedProgram_eq,
      PhysicalTime.run_executeSubdivisionOracle,run_intervalDriftAsk,intervalACExtension_const,run,projectedField]
  let nu:=subdivisionSeedLaw d (approximationDepth beta eta h epsilon) (approximationBlocks beta eta h epsilon)
  have hnu : IsProbabilityMeasure nu := by dsimp [nu]; unfold subdivisionSeedLaw; infer_instance
  let : IsProbabilityMeasure nu:=hnu
  have hEndpoint : Measurable (fun q : ApproximationSeed d beta eta h epsilon =>
      boundedApproximationEndpoint hh f start beta eta epsilon (l,q)):=
    (measurable_boundedApproximationEndpoint hh f start beta eta epsilon hf hx).comp measurable_prodMk_left
  have hLaw : ((Measure.dirac ()).prod nu).map (fun v =>
      (run (intervalDriftOracle hh (f l))
        (physPrescribedProgram d (fun u y => intervalDriftAsk (projIcc 0 h hh u) y)
          eta 0 (intervalACExtension h (fun _ => start l)) 512 beta h
          (approximationOrder beta eta h epsilon) (start l) v.2)).1.1)=
      boundedApproximationKernel hh f start beta eta epsilon hf hx l := by
    simp only [boundedApproximationKernel,SqrtDiffusion.CurrentMatching.OutputRandomization.kernel_apply]
    change _=nu.map (fun q => boundedApproximationEndpoint hh f start beta eta epsilon (l,q))
    have he : (fun v : Unit × ApproximationSeed d beta eta h epsilon =>
        (run (intervalDriftOracle hh (f l))
          (physPrescribedProgram d (fun u y => intervalDriftAsk (projIcc 0 h hh u) y)
            eta 0 (intervalACExtension h (fun _ => start l)) 512 beta h
            (approximationOrder beta eta h epsilon) (start l) v.2)).1.1)=
        (fun q => boundedApproximationEndpoint hh f start beta eta epsilon (l,q)) ∘ Prod.snd:=
      funext (fun v => hRun v.2)
    rw [he,← Measure.map_map hEndpoint measurable_snd,Measure.map_snd_prod]
    simp
  let _:=hP
  let _:=hS
  apply SqrtDiffusion.totalVariationDistance_le_of_forall
  intro A hA
  rw [weakEndpointLaw_eq hsol,← hLaw]
  exact (SqrtDiffusion.abs_measureReal_sub_le_totalVariationDistance _ _ A hA).trans hTV

end SqrtDiffusion.CurrentMatching.Auxiliary
