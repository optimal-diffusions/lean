import SqrtDiffusion.CurrentUpper.SourceProgramConfig

/-! The actual capped source sampler uses Cclip=256, the original cap and
ceil(2 ell) depth. Readout includes exact ties at the cap and pure terminal
padding; the score-evaluation bound concerns the same raw program. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Digestion
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def sourceNativeSampler (c : ProgramConfig) (d N J q : ℕ)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m) : CountedSampler d:=
  (sourceProgramConfig c).nativeCountedSamplerRight d N J q hab hN hm hr

theorem sourceNativeSampler_run (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (w : c.NativeTape d N J q) :
    (run score ((sourceNativeSampler c d N J q hab hN hm hr).program w)).1=
      c.nativeReadout (Simulation.FiniteSeedIteration.run
        ((sourceProgramConfig c).rightAddressedStep hab hN hm hr score)
        (c.cap N J) (startTag w.1) w.2) :=
  (sourceProgramConfig c).nativeProgramRight_run hab hN hm hr score w

theorem sourceNativeSampler_trace_bound (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (w : c.NativeTape d N J q) {y : X} {tr : List (ScoreEvent (Fin d))}
    (ht : Replies ((sourceNativeSampler c d N J q hab hN hm hr).program w) y tr) :
    tr.length≤c.cap N J*(1+q+c.Jp*c.m+Nat.ceil (2*c.ell)) :=
  (sourceProgramConfig c).nativeSamplerRight_trace_bound d N J q hab hN hm hr w ht

theorem sourceNativeSampler_terminal_padding (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (x : State N X) (hx : x.1=terminal N)
    (seed : AddressedRowSeed c d N J q) :
    (sourceProgramConfig c).rightAddressedStep hab hN hm hr score x seed=x :=
  (sourceProgramConfig c).rightAddressedStep_terminal hab hN hm hr score x hx seed

/-- A terminal state attained on the final permitted row is returned. -/
theorem sourceNativeSampler_cap_tie (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (w : c.NativeTape d N J q)
    (ht : (Simulation.FiniteSeedIteration.run
      ((sourceProgramConfig c).rightAddressedStep hab hN hm hr score)
      (c.cap N J) (startTag w.1) w.2).1=terminal N) :
    (run score ((sourceNativeSampler c d N J q hab hN hm hr).program w)).1=
      Real.exp (-c.b) • (Simulation.FiniteSeedIteration.run
        ((sourceProgramConfig c).rightAddressedStep hab hN hm hr score)
        (c.cap N J) (startTag w.1) w.2).2 := by
  rw [sourceNativeSampler_run,ProgramConfig.nativeReadout,ite_eq_left ht]

theorem sourceNativeSampler_timeout (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m)
    (score : ℝ → X → X) (w : c.NativeTape d N J q)
    (ht : (Simulation.FiniteSeedIteration.run
      ((sourceProgramConfig c).rightAddressedStep hab hN hm hr score)
      (c.cap N J) (startTag w.1) w.2).1≠terminal N) :
    (run score ((sourceNativeSampler c d N J q hab hN hm hr).program w)).1=0 := by
  rw [sourceNativeSampler_run,ProgramConfig.nativeReadout,ite_eq_right ht]

theorem sourceNativeSampler_outputLaw (c : ProgramConfig)
    (hab : c.a<c.b) (hN : 0<N) (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (heta : c.eta≤1)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) :
    (sourceNativeSampler c d N J q hab hN hm hr).outputLaw score=
      (((stdGaussian X).map (startTag (N:=N))).bind
        ((sourceProgramConfig c).nativeStateKernel hab hN hm hr score hs J q ^ c.cap N J)).map c.nativeReadout := by
  exact ((sourceProgramConfig c).nativeSamplerRight_output_law_eq d N J q hab hN hm hr heta score).trans
    ((sourceProgramConfig c).nativeSampler_outputLaw_eq_iteratedKernel hab hN hm hr score hs J q)

end SqrtDiffusion.CurrentUpper
