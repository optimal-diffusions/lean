import SqrtDiffusion.Algorithm.IntervalACTargetLaw
import SqrtDiffusion.Algorithm.V3GeneralBoundedMain

/-! The actual physical subdivision sampler approximates the endpoint of ANY
original interval-AC weak solution. Source program data live only on the
original closed time interval; every law identity is derived. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation.OneCoin (E subdivisionSeedLaw)

/-- The actual reduced field ignores all original outside-time field values. -/
theorem reducedDrift_intervalDriftExtension {ι : Type*} [Fintype ι] {alpha h : ℝ}
    (halpha : 0≤alpha) (G : Unit → ℝ → EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    reducedDrift alpha h G (fun _ => intervalDriftExtension (h := h) f)=
      reducedDrift alpha h G (fun _ => f) := by
  funext l sigma y
  simp only [reducedDrift]
  split_ifs with hs
  · have hu := (bdInv_mem_iff halpha hs.1).mp hs
    rw [intervalDriftExtension_of_mem f ⟨bdInv alpha sigma,hu⟩]
  · rfl

/-- Actual endpoint accuracy and actual reply trace counts for an arbitrary
original weak solution, with a genuinely AC guide and finite-interval source
program. Count constants depend on beta² h / eta and not on damping or guide. -/
theorem bounded_drift_intervalAC_weak_source {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (eta alpha h beta : ℝ) (heta : 0<eta) (halpha : 0≤alpha) (hh : 0≤h) (hbeta : 0≤beta)
    (gamma : ℝ → E d) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (drift : Icc (0 : ℝ) h → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × E d => (run score (drift p.1 p.2)).1))
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖(run score (drift t y)).1‖≤beta)
    (hcall : ∀ (t : Icc (0 : ℝ) h) y, ExactCalls 1 (drift t y))
    {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h (Fin d)}
    (hsol : SqrtDiffusion.Diffusion.IsWeakAdditiveSolution hh eta (gamma 0)
      (intervalACReferenceDrift h alpha gamma (fun u y => (run score (drift (projIcc 0 h hh u) y)).1)) F Q B X)
    (C epsilon : ℝ) (hC : 512≤C) (hepsilon : 0<epsilon) (hepsilonhi : epsilon<1/4) :
    let D := fun u y => drift (projIcc 0 h hh u) y
    let G := intervalACExtension h gamma
    let p := physMomentOrder C beta eta h epsilon
    let k := physBlockCount C beta eta h p
    let m := physDepth C p
    let P := Q.map (fun omega => X omega ⟨h,hh,le_rfl⟩)
    let S := ((Measure.dirac ()).prod (subdivisionSeedLaw d m k)).map (fun v =>
      (run score (physPrescribedProgram d D eta alpha G C beta h p (gamma 0) v.2)).1.1)
    ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure S),
      P≪S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal)^2) S ∧
      Real.log (∫ y,((P.rnDeriv S y).toReal)^2 ∂S)≤epsilon^2 ∧
      totalVariationDistance P S≤epsilon ∧
      (∀ (q : PhysPrescribedSeeds d C beta eta h p) (out : SubdivisionResult d)
        (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d D eta alpha G C beta h p (gamma 0) q) out trace →
        (trace.length : ℝ)≤(C+1)*p+C*(C+1)*(beta^2*h/eta)*p^2) ∧
      (h=0 → ∀ (q : PhysPrescribedSeeds d C beta eta h p) (out : SubdivisionResult d)
        (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d D eta alpha G C beta h p (gamma 0) q) out trace → trace.length=0) := by
  intro D G p k m P S
  let f : ℝ → E d → E d := fun u y => (run score (D u y)).1
  have hfg : Measurable (Function.uncurry f) :=
    hfm.comp ((continuous_projIcc (h := hh)).measurable.comp measurable_fst |>.prodMk measurable_snd)
  have hfr : Measurable (fun q : Icc (0 : ℝ) h × E d => f q.1 q.2) :=
    hfg.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hbound : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta := by
    intro t y
    simpa only [f,D,projIcc_of_mem hh t.property] using hfb t y
  have hGm : Measurable (fun q : Unit × ℝ => G q.2) :=
    (continuous_intervalACExtension h hh gamma hAC).measurable.comp measurable_snd
  have hfglobal : Measurable (fun q : (Unit × ℝ) × E d => f q.1.2 q.2) :=
    hfg.comp (measurable_fst.snd.prodMk measurable_snd)
  have hfbglobal : ∀ (_l : Unit) u y,u∈Icc (0 : ℝ) h → ‖f u y‖≤beta := by
    intro _l u y hu
    exact hbound ⟨u,hu⟩ y
  have hcglobal : ∀ (_l : Unit) u,u∈Icc (0 : ℝ) h → ∀ y,ExactCalls 1 (D u y) := by
    intro _l u _hu y
    exact hcall _ y
  have hfmExt : Measurable (fun q : (Unit × ℝ) × E d => intervalDriftExtension (h := h) f q.1.2 q.2) :=
    (measurable_intervalDriftExtension f hfr).comp (measurable_fst.snd.prodMk measurable_snd)
  have hfbExt : ∀ (_l : Unit) u y,u∈Icc (0 : ℝ) h → ‖intervalDriftExtension (h := h) f u y‖≤beta := by
    intro _l u y hu
    rw [intervalDriftExtension_of_mem f ⟨u,hu⟩]
    exact hbound ⟨u,hu⟩ y
  have htarget := endpointLaw_eq_intervalACTarget halpha hh eta beta heta hbeta gamma hAC f hfr hbound hsol
  have htilt := genTilt_congr eta (bdClock alpha h) beta
    (reducedDrift alpha h (fun _ : Unit => G) (fun _ => intervalDriftExtension (h := h) f))
    (reducedDrift alpha h (fun _ : Unit => G) (fun _ => f))
    (reducedDrift_intervalDriftExtension halpha (fun _ => G) f)
    (bdClock_nonneg halpha hh) hbeta
    (measurable_reducedDrift alpha h (fun _ => G) _ hGm hfmExt)
    (measurable_reducedDrift alpha h (fun _ => G) _ hGm hfglobal)
    (norm_reducedDrift_le halpha hbeta (fun _ => G) _ hfbExt)
    (norm_reducedDrift_le halpha hbeta (fun _ => G) _ hfbglobal) (Measure.dirac ())
  have hP : P=(genTilt eta (bdClock alpha h) beta (reducedDrift alpha h (fun _ => G) (fun _ => f))
      (bdClock_nonneg halpha hh) hbeta
      (measurable_reducedDrift alpha h (fun _ => G) _ hGm hfglobal)
      (norm_reducedDrift_le halpha hbeta (fun _ => G) _ hfbglobal) (Measure.dirac ())).map
        (fun omega => PhysicalBlock.bdPhysState halpha hh le_rfl (fun _ => G) eta omega h) :=
    htarget.trans (congrArg (Measure.map (fun omega => PhysicalBlock.bdPhysState halpha hh le_rfl (fun _ => G) eta omega h)) htilt)
  have hb := bounded_drift_physical_nonnegative eta alpha h beta (fun _ : Unit => G) (fun _ => D)
    score heta halpha hh hbeta hGm hfglobal hfbglobal hcglobal (Measure.dirac ()) C epsilon hC hepsilon hepsilonhi
  dsimp only at hb
  have hGzero : G 0=gamma 0 := intervalACExtension_zero h gamma
  simp only [hGzero] at hb
  rw [← hP] at hb
  rcases hb with ⟨hprob,hS,habs,hi,hlog,htv,hcount⟩
  refine ⟨hprob,hS,habs,hi,hlog,htv,?_,?_⟩
  · exact hcount ()
  · intro hz
    subst h
    intro q out trace hr
    have hc : ExactCalls 0 (physPrescribedProgram d D eta alpha G C beta 0 p (gamma 0) q) :=
      equalBlocksProgram_zero_horizon_exactCalls d m k D eta alpha G (gamma 0) q
    exact hc.replies_length hr

end SqrtDiffusion.Algorithm.V3General
