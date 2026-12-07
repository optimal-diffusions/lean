import SqrtDiffusion.Corrector.NovemberPhysicalOneScore
import SqrtDiffusion.Corrector.NovemberComputedReference
import SqrtDiffusion.Corrector.NovemberComputedField
import SqrtDiffusion.Algorithm.V3GeneralPhysicalMain

/-! Specialize the existing **equal physical block** simulator to the revised
one-score clipped residual. Equal blocks of transformed Brownian time would
not be the algorithm specified by the November appendix. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation.OneCoin (subdivisionSeedLaw)
open SqrtDiffusion.Predictor.NovemberCausal
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem tv_first_eq {α : Type*} [MeasurableSpace α] {P P' S : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure S] (h : P = P') :
    totalVariationDistance P S = totalVariationDistance P' S := by subst P'; rfl

private theorem measurable_unit_ignore (f : ℝ → E → E) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun v : (Unit × ℝ) × E => f v.1.2 v.2) :=
  hf.comp (measurable_fst.snd.prodMk measurable_snd)

set_option maxHeartbeats 1600000 in
/-- The actual program run (one normalized score per residual) has total
variation error `ε` against the positive-damping Girsanov physical endpoint.
The deterministic cost is in `R²h/η`, not a transformed-clock budget. -/
theorem physicalLearned_equalBlock_TV (s : ℝ) {η h R : ℝ} (hη : 0 < η) (hh : 0 < h)
    (hR : 0 ≤ R) (γ force : ℝ → E) (hγ : Measurable γ) (hF : Measurable force)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    (C ε : ℝ) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let gamma := fun (_ : Unit) => γ
    let drift := physicalLearnedResidualProgram s η R force
    let f := fun (_ : Unit) u x => (run score (drift u x)).1
    let hgm : Measurable (fun p : Unit × ℝ => gamma p.1 p.2) := hγ.comp measurable_snd
    let hfm : Measurable (fun q : (Unit × ℝ) × E => f q.1.1 q.1.2 q.2) :=
      measurable_unit_ignore (fun u y => (run score (drift u y)).1)
        (physicalLearnedResidualProgram_measurable s η R force hF score hscore)
    let hfb : ∀ l u x, u ∈ Icc 0 h → ‖f l u x‖ ≤ R := fun _ u x _ =>
      physicalLearnedResidualProgram_bound s η hR force score u x
    let p := physMomentOrder C R η h ε
    let k := physBlockCount C R η h p
    let M := physDepth C p
    let T := redTilt hη hR hh.le hgm hfm hfb η (Measure.dirac ())
    let P := T.map (fun v => physState (η := η) hη hh.le gamma v h)
    let S := ((Measure.dirac ()).prod (subdivisionSeedLaw d M k)).map (fun v =>
      (run score (physPrescribedProgram d drift η η γ C R h p (γ 0) v.2)).1.1)
    ∃ (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure S),
      totalVariationDistance P S ≤ ε ∧
      ∀ (q : PhysPrescribedSeeds d C R η h p) (out : SubdivisionResult d)
        (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d drift η η γ C R h p (γ 0) q) out trace →
          (trace.length : ℝ) ≤ (C+1)*p+C*(C+1)*(R^2*h/η)*p^2 := by
  intro gamma drift f hgm hfm hfb p k M T P S
  have hb := bounded_drift_physical η η h R gamma (fun _ : Unit => drift) score hη hη.le hh hR
    hgm hfm hfb (fun _ u _ x => physicalLearnedResidualProgram_exactCalls s η R force u x)
    (Measure.dirac ()) C ε hC hε hεhi
  obtain ⟨hp,hs,_,_,_,htv,hcount⟩ := hb
  have he := physicalTarget_endpoint_eq_redTilt_pos η η h R gamma f hη.le hη hh.le hR
    hgm hfm hfb (Measure.dirac ())
  let _ := hp
  let _ := hs
  change _ = P at he
  have hp' : IsProbabilityMeasure P := by rw [← he]; exact hp
  let _ := hp'
  exact ⟨hp',hs,(tv_first_eq he).symm.le.trans htv,fun q out trace hr => hcount () q out trace hr⟩

end SqrtDiffusion.Corrector.November
