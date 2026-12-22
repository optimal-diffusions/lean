import SqrtDiffusion.Algorithm.IntervalACWeakSampler
import SqrtDiffusion.Algorithm.IntervalACBorelOracle

/-! The literal standalone Borel bounded-drift sampler contract for an arbitrary
original interval-AC weak solution. All program/oracle premises are derived
from a single actual raw evaluation encoding of the original field. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation.OneCoin (E subdivisionSeedLaw)

/-- Original arbitrary Borel-f source theorem, with no supplied program,
run measurability, count, derivative bound, target law or prior premise. -/
theorem bounded_drift_intervalAC_borel_weak_source {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (eta alpha h beta : ℝ) (heta : 0<eta) (halpha : 0≤alpha) (hh : 0≤h) (hbeta : 0≤beta)
    (gamma : ℝ → E d) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → E d → E d)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × E d => f p.1 p.2))
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta)
    {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h (Fin d)}
    (hsol : SqrtDiffusion.Diffusion.IsWeakAdditiveSolution hh eta (gamma 0)
      (intervalACReferenceDrift h alpha gamma f) F Q B X)
    (C epsilon : ℝ) (hC : 512≤C) (hepsilon : 0<epsilon) (hepsilonhi : epsilon<1/4) :
    let score := intervalDriftOracle hh f
    let D := fun u y => intervalDriftAsk (projIcc 0 h hh u) y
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
  intro score D G p k m P S
  have hrun : Measurable (fun q : Icc (0 : ℝ) h × E d =>
      (run score (intervalDriftAsk q.1 q.2)).1) := by
    simpa only [score,run_intervalDriftAsk] using hfm
  have hbound : ∀ (t : Icc (0 : ℝ) h) y, ‖(run score (intervalDriftAsk t y)).1‖≤beta := by
    intro t y
    simpa only [score,run_intervalDriftAsk] using hfb t y
  have he : ∀ (t : Icc (0 : ℝ) h) y,
      intervalACReferenceDrift h alpha gamma f t y=
        intervalACReferenceDrift h alpha gamma
          (fun u x => (run score (intervalDriftAsk (projIcc 0 h hh u) x)).1) t y := by
    intro t y
    simp only [intervalACReferenceDrift,score,run_intervalDriftAsk,projIcc_of_mem hh t.property]
  have hsol' := hsol.congr_on_interval he
  exact bounded_drift_intervalAC_weak_source eta alpha h beta heta halpha hh hbeta gamma hAC
    intervalDriftAsk score hrun hbound intervalDriftAsk_exactCalls hsol' C epsilon hC hepsilon hepsilonhi

end SqrtDiffusion.Algorithm.V3General
