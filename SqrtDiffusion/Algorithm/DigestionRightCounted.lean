import SqrtDiffusion.Algorithm.DigestionRightSampler
import SqrtDiffusion.Algorithm.DigestionRightSeamTransfer

/-! Joint raw measured/counting artifact for the literal right-cell
program. Both its measurable output and true reference-law equality
use exactly the new raw tree on the authorized common physical tape. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Corrector.November SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Digestion
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d N J q : ℕ}
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000

set_option maxHeartbeats 1300000 in
theorem ProgramConfig.liveRowRight_run_eq_rightAddressedStep (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (score : ℝ → V[d] → V[d])
    (x : State N V[d]) (hx : x.1.val < N) (g : AddressedRowSeed c d N J q) :
    (run score (liveRowRight c hab hN hm hr x hx g.1.1 g.1.2
      (fun j => g.2 (x.1,j)))).1 = c.rightAddressedStep hab hN hm hr score x g := by
  simp only [liveRowRight,run_bind,ProgramConfig.rightAddressedStep, addressedSeedStep,
    ite_eq_left hx,ProgramConfig.draw,fixedSelector,dite_eq_left hx]
  have he := fixedPaidSelectorAt_run (J := J) hx (c.hf N) c.precision c.sigma
    (uniformClock c.a c.b x.1) x.2 g.1.1 score
  generalize h : (run score (fixedPaidSelectorAt (J := J) hx (c.hf N) c.precision c.sigma
    (uniformClock c.a c.b x.1) x.2 g.1.1)).1 = u
  rw [h] at he
  subst u
  rw [run_map]
  rfl

private theorem cappedState_eq_actualFiniteIteration {N : ℕ} {V T : Type}
    (step : State N V → T → State N V)
    (hterminal : ∀ z t, z.1 = terminal N → step z t = z)
    (seed : ℕ → T) (m i : ℕ) (z : State N V) :
    cappedStateValue (fun l y => step y (seed l)) m i z =
      Simulation.FiniteSeedIteration.run step m z (fun k => seed (i+k.val)) := by
  induction m generalizing i z with
  | zero => rfl
  | succ m ih =>
    rw [cappedStateValue,Simulation.FiniteSeedIteration.run]
    have he (y : State N V) :
        Simulation.FiniteSeedIteration.run step m y (fun k => seed (i+k.succ.val)) =
          cappedStateValue (fun l s => step s (seed l)) m (i+1) y := by
      rw [ih]
      congr 1
      funext j
      change seed (i+(j.val+1)) = seed (i+1+j.val)
      rw [Nat.add_right_comm,Nat.add_assoc]
    simp only [he,Fin.val_zero,Nat.add_zero]
    split
    · rename_i ht
      rw [hterminal _ _ ht]
      cases m <;> simp [cappedStateValue,ht]
    · rfl

set_option maxHeartbeats 1500000 in
theorem ProgramConfig.nativeProgramRight_run (c : ProgramConfig) {d N J q : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (w : c.NativeTape d N J q) :
    (run score (c.nativeProgramRight hab hN hm hr w)).1 =
      c.nativeReadout (Simulation.FiniteSeedIteration.run (c.rightAddressedStep hab hN hm hr score)
        (c.cap N J) (startTag w.1) w.2) := by
  let f := c.extendTape w.2
  let row := fun i (z : State N V[d]) => if hv : z.1.val < N then
    liveRowRight c hab hN hm hr z hv (f i).1.1 (f i).1.2 (fun j => (f i).2 (z.1,j))
    else .done z
  let T := c.rightAddressedStep (q := q) (J := J) hab hN hm hr score
  have hrw (i : ℕ) (x : State N V[d]) (hx : x.1 ≠ terminal N) :
      (run score (row i x)).1 = T x (f i) := by
    have hl : x.1.val < N := lt_of_le_of_ne (Nat.le_of_lt_succ x.1.isLt)
      (fun h => hx (Fin.ext h))
    simp only [row,dite_eq_left hl]
    exact c.liveRowRight_run_eq_rightAddressedStep hab hN hm hr score x hl (f i)
  change (run score (cappedScoreResult (fun y => Real.exp (-c.b) • y)
    row (c.cap N J) (startTag w.1))).1 = _
  rw [cappedScoreResult, run_map, cappedScoreState_run_value row _ score hrw,
    cappedState_eq_actualFiniteIteration T (fun z t ht =>
      c.rightAddressedStep_terminal hab hN hm hr score z ht t)]
  have hseed : (fun i : Fin (c.cap N J) => f (0+i.val)) = w.2 := by
    funext i
    simpa only [Nat.zero_add] using c.extendTape_fin w.2 i
  rw [hseed]
  rfl

theorem ProgramConfig.nativeProgramRight_output_measurable (c : ProgramConfig) {d N J q : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun w : c.NativeTape d N J q => (run score (c.nativeProgramRight hab hN hm hr w)).1) := by
  let T := c.rightAddressedStep (J := J) (q := q) hab hN hm hr score
  have hmT := c.rightAddressedStep_measurable (J := J) (q := q) hab hN hm hr score hs
  have hl : Measurable (fun w : c.NativeTape d N J q => (startTag (N := N) w.1,w.2)) :=
    ((measurable_const (a := (0 : Site N))).prodMk measurable_fst).prodMk measurable_snd
  have h := c.nativeReadout_measurable.comp
    ((Simulation.FiniteSeedIteration.measurable_run T hmT (c.cap N J)).comp hl)
  simpa only [Function.comp_def,c.nativeProgramRight_run hab hN hm hr score] using h

def ProgramConfig.nativeCountedSamplerRight (c : ProgramConfig) (d N J q : ℕ)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) : CountedSampler d where
  Tape := c.NativeTape d N J q
  tapeMeasurable := inferInstance
  tapeLaw := c.nativeInputLaw d N J q
  tapeProbability := inferInstance
  program := c.nativeProgramRight hab hN hm hr
  measurableOutput := c.nativeProgramRight_output_measurable hab hN hm hr

theorem ProgramConfig.nativeSamplerRight_trace_bound (c : ProgramConfig) (d N J q : ℕ)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (w : c.NativeTape d N J q) {y : V[d]} {tr : List (ScoreEvent (Fin d))}
    (ht : Replies ((c.nativeCountedSamplerRight d N J q hab hN hm hr).program w) y tr) :
    tr.length ≤ c.cap N J*(1+q+c.Jp*c.m+c.order) :=
  cappedProgramRight_replies_le c hab hN hm hr w.1 _ _ _ ht


theorem ProgramConfig.nativeSamplerRight_output_law_eq (c : ProgramConfig) (d N J q : ℕ)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (hη : c.eta ≤ 1) (score : ℝ → V[d] → V[d]) :
    (c.nativeCountedSamplerRight d N J q hab hN hm hr).outputLaw score =
      (c.nativeCountedSampler d N J q hab hN hm hr).outputLaw score := by
  change (c.nativeInputLaw d N J q).map (fun w => (run score (c.nativeProgramRight hab hN hm hr w)).1) =
    (c.nativeInputLaw d N J q).map (fun w => (run score (c.nativeProgram hab hN hm hr w)).1)
  exact c.nativeProgramRight_output_law (J:=J) (q:=q) hab hN hm hr hη score

end SqrtDiffusion.Algorithm.Digestion
