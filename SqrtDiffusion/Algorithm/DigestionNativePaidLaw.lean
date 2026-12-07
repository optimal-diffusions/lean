import SqrtDiffusion.Algorithm.DigestionAddressedRow
import SqrtDiffusion.Algorithm.DigestionCalibration
import SqrtDiffusion.Digestion.CountedProgram

/-! The revised Algorithm 6.2 as a single measured counted program, with
fresh bank, nodal draws and addressed one-coin seeds each paid round. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Digestion

namespace SqrtDiffusion.Algorithm.Digestion

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "seedLaw" => SqrtDiffusion.Simulation.OneCoin.seedLaw

set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000

def ProgramConfig.nativeSeedLaw (c : ProgramConfig) (d N J q : ℕ) :
    Measure (AddressedRowSeed c d N J q) :=
  ((probeLaw (ι := Fin d) q).prod (Measure.infinitePi fun _ : ℕ => stdGaussian V[d])).prod
    (Measure.pi fun _ : Addr N J => seedLaw d c.order)

instance ProgramConfig.nativeSeedLaw_probability (c : ProgramConfig) (d N J q : ℕ) :
    IsProbabilityMeasure (c.nativeSeedLaw d N J q) := by
  unfold ProgramConfig.nativeSeedLaw
  infer_instance

abbrev ProgramConfig.NativeTape (c : ProgramConfig) (d N J q : ℕ) :=
  V[d] × (Fin (c.cap N J) → AddressedRowSeed c d N J q)

def ProgramConfig.nativeInputLaw (c : ProgramConfig) (d N J q : ℕ) :
    Measure (c.NativeTape d N J q) :=
  (stdGaussian V[d]).prod (Measure.pi fun _ : Fin (c.cap N J) => c.nativeSeedLaw d N J q)

instance ProgramConfig.nativeInputLaw_probability (c : ProgramConfig) (d N J q : ℕ) :
    IsProbabilityMeasure (c.nativeInputLaw d N J q) := by
  unfold ProgramConfig.nativeInputLaw
  infer_instance

def ProgramConfig.extendTape (c : ProgramConfig) {d N J q : ℕ}
    (t : Fin (c.cap N J) → AddressedRowSeed c d N J q) (i : ℕ) :
    AddressedRowSeed c d N J q :=
  if hi : i < c.cap N J then t ⟨i,hi⟩
  else Classical.choice (nonempty_of_isProbabilityMeasure (c.nativeSeedLaw d N J q))

theorem ProgramConfig.extendTape_fin (c : ProgramConfig) {d N J q : ℕ}
    (t : Fin (c.cap N J) → AddressedRowSeed c d N J q) (i : Fin (c.cap N J)) :
    c.extendTape t i.val = t i := by simp only [extendTape,dite_eq_left i.isLt]

def ProgramConfig.nativeProgram (c : ProgramConfig) {d N J q : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (w : c.NativeTape d N J q) : ScoreProgram (Fin d) V[d] :=
  let f := c.extendTape w.2
  cappedProgram c hab hN hm hr w.1 (fun i => (f i).1.1) (fun i => (f i).1.2)
    (fun i => (f i).2)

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

def ProgramConfig.nativeReadout (c : ProgramConfig) {d N : ℕ} (x : State N V[d]) : V[d] :=
  if x.1 = terminal N then Real.exp (-c.b) • x.2 else 0

theorem ProgramConfig.nativeReadout_measurable (c : ProgramConfig) {d N : ℕ} :
    Measurable (c.nativeReadout : State N V[d] → V[d]) :=
  Measurable.ite (measurable_fst (measurableSet_singleton _))
    ((measurable_const (a := Real.exp (-c.b))).smul measurable_snd) measurable_const

set_option maxHeartbeats 1500000 in
theorem ProgramConfig.nativeProgram_run (c : ProgramConfig) {d N J q : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (w : c.NativeTape d N J q) :
    (run score (c.nativeProgram hab hN hm hr w)).1 =
      c.nativeReadout (Simulation.FiniteSeedIteration.run (c.addressedStep hab hN hm hr score)
        (c.cap N J) (startTag w.1) w.2) := by
  let f := c.extendTape w.2
  let row := fun i (z : State N V[d]) => if hv : z.1.val < N then
    liveRow c hab hN hm hr z hv (f i).1.1 (f i).1.2 (fun j => (f i).2 (z.1,j))
    else .done z
  let T := c.addressedStep (q := q) (J := J) hab hN hm hr score
  have hrw (i : ℕ) (x : State N V[d]) (hx : x.1 ≠ terminal N) :
      (run score (row i x)).1 = T x (f i) := by
    have hl : x.1.val < N := lt_of_le_of_ne (Nat.le_of_lt_succ x.1.isLt)
      (fun h => hx (Fin.ext h))
    simp only [row,dite_eq_left hl]
    exact c.liveRow_run_eq_addressedStep hab hN hm hr score x hl (f i)
  change (run score (cappedScoreResult (fun y => Real.exp (-c.b) • y)
    row (c.cap N J) (startTag w.1))).1 = _
  rw [cappedScoreResult, run_map, cappedScoreState_run_value row _ score hrw,
    cappedState_eq_actualFiniteIteration T (fun z t ht =>
      c.addressedStep_terminal hab hN hm hr score z ht t)]
  have hseed : (fun i : Fin (c.cap N J) => f (0+i.val)) = w.2 := by
    funext i
    simpa only [Nat.zero_add] using c.extendTape_fin w.2 i
  rw [hseed]
  rfl

theorem ProgramConfig.nativeProgram_output_measurable (c : ProgramConfig) {d N J q : ℕ}
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun w : c.NativeTape d N J q => (run score (c.nativeProgram hab hN hm hr w)).1) := by
  let T := c.addressedStep (J := J) (q := q) hab hN hm hr score
  have hmT := c.addressedStep_measurable (J := J) (q := q) hab hN hm hr score hs
  have hl : Measurable (fun w : c.NativeTape d N J q => (startTag (N := N) w.1,w.2)) :=
    ((measurable_const (a := (0 : Site N))).prodMk measurable_fst).prodMk measurable_snd
  have h := c.nativeReadout_measurable.comp
    ((Simulation.FiniteSeedIteration.measurable_run T hmT (c.cap N J)).comp hl)
  simpa only [Function.comp_def,c.nativeProgram_run hab hN hm hr score] using h

def ProgramConfig.nativeCountedSampler (c : ProgramConfig) (d N J q : ℕ)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) : CountedSampler d where
  Tape := c.NativeTape d N J q
  tapeMeasurable := inferInstance
  tapeLaw := c.nativeInputLaw d N J q
  tapeProbability := inferInstance
  program := c.nativeProgram hab hN hm hr
  measurableOutput := c.nativeProgram_output_measurable hab hN hm hr

theorem ProgramConfig.nativeSampler_trace_bound (c : ProgramConfig) (d N J q : ℕ)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (w : c.NativeTape d N J q) {y : V[d]} {tr : List (ScoreEvent (Fin d))}
    (ht : Replies ((c.nativeCountedSampler d N J q hab hN hm hr).program w) y tr) :
    tr.length ≤ c.cap N J*(1+q+c.Jp*c.m+c.order) :=
  cappedProgram_replies_le c hab hN hm hr w.1 _ _ _ ht

/-- The output measure is built from exactly the clipped fresh-coin
instructions in the same counted sampler, with no alternative executable. -/
theorem ProgramConfig.nativeSampler_outputLaw (c : ProgramConfig) (d N J q : ℕ)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) :
    (c.nativeCountedSampler d N J q hab hN hm hr).outputLaw score =
      (c.nativeInputLaw d N J q).map (fun w =>
        c.nativeReadout (Simulation.FiniteSeedIteration.run (c.addressedStep hab hN hm hr score)
          (c.cap N J) (startTag w.1) w.2)) := by
  unfold CountedSampler.outputLaw ProgramConfig.nativeCountedSampler
  congr 1
  funext w
  exact c.nativeProgram_run hab hN hm hr score w

end SqrtDiffusion.Algorithm.Digestion
