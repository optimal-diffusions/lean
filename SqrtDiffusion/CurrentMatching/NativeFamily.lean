import SqrtDiffusion.CurrentMatching.VisitFamily
import SqrtDiffusion.Algorithm.DigestionRightSeamTransfer

/-! Arbitrary-reply measurability of the complete current capped right-cell
sampler. Every state-dependent level and seed address is retained literally. -/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Simulation
namespace SqrtDiffusion.CurrentMatching
open DiffusionLower.Companion
variable {d N J q : ℕ} {Ω : Type} [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "S" => State N E
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000

/-- One live row, before selecting its returned level, is a measurable
family on all arbitrary score replies. The original cache is retained. -/
theorem liveRowRight_family (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (i : Site N) (hi : i.val < N)
    {z : Ω → E} {sel : Ω → Fin q → E} {noise : Ω → ℕ → E}
    {tape : Ω → Level J → OneCoin.Seed d c.order}
    (hz : Measurable z) (hsel : Measurable sel) (hnoise : Measurable noise) (htape : Measurable tape) :
    ProgramMeasurability.FamilyMeasurable (fun l =>
      liveRowRight c hab hN hm hr (i,z l) hi (sel l) (noise l) (tape l)) (0,0) := by
  have hp := fixedPaidSelectorAt_family (J:=J) hi (c.hf N) c.precision c.sigma
    (s:=fun _ : Ω => uniformClock c.a c.b i) measurable_const hz hsel
  let next (j : Level J) (p : Ω × (Level J × E)) : ScoreProgram (Fin d) S :=
    let h := c.stepAt N j
    (visitAfterCacheRight (squareMesh h c.m c.Jp c.r hm hr)
      (squareWeights h c.m c.Jp c.r hm hr) ((c.Jp+1)*c.m)
      (uniformClock c.a c.b i) (c.eta*h/c.Ca) (z p.1) p.2.2 (noise p.1)
      c.eta (c.localRadius h) h (c.stepAt_pos hab hN j).le (tape p.1 j)).map
        (fun y => (nextSite i j,y))
  have hn (j : Level J) : ProgramMeasurability.FamilyMeasurable (next j) (0,0) := by
    have hw (k : Fin (c.r+1)) : Continuous ((squareWeights (c.stepAt N j) c.m c.Jp c.r hm hr).weight k) :=
      continuous_iff_continuousAt.mpr fun u => ((squareBasis k).hasDerivAt u).continuousAt
    have hv := visitAfterCacheRight_family (squareMesh (c.stepAt N j) c.m c.Jp c.r hm hr)
      (squareWeights (c.stepAt N j) c.m c.Jp c.r hm hr) hw ((c.Jp+1)*c.m)
      c.eta (c.localRadius (c.stepAt N j)) (c.stepAt N j) (c.stepAt_pos hab hN j).le
      (s:=fun _ : Ω × (Level J × E) => uniformClock c.a c.b i)
      (a:=fun _ => c.eta*c.stepAt N j/c.Ca)
      measurable_const measurable_const (hz.comp measurable_fst) measurable_snd.snd
      (hnoise.comp measurable_fst) (((measurable_pi_apply j).comp htape).comp measurable_fst)
    exact ProgramMeasurability.map _ _ 0 (0,0) hv (measurable_const.prodMk measurable_snd)
  have hnext := ProgramMeasurability.select next (0,0) hn
    (fun p : Ω × (Level J × E) => p.2.1) measurable_snd.fst
  simpa only [liveRowRight,next,Function.comp_def] using
    ProgramMeasurability.bind _ _ 0 (0,0) hp hnext

/-- Finite site selection handles all live and terminal inputs, including
arbitrary states reached through inconsistent raw replies. -/
theorem rowRight_family (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    {x : Ω → S} {sel : Ω → Fin q → E} {noise : Ω → ℕ → E}
    {tape : Ω → Addr N J → OneCoin.Seed d c.order}
    (hx : Measurable x) (hsel : Measurable sel) (hnoise : Measurable noise) (htape : Measurable tape) :
    ProgramMeasurability.FamilyMeasurable (fun l =>
      if hi : (x l).1.val < N then liveRowRight c hab hN hm hr (x l) hi (sel l) (noise l)
        (fun j => tape l ((x l).1,j)) else .done (x l)) (0,0) := by
  let p (i : Site N) (l : Ω) : ScoreProgram (Fin d) S :=
    if hi : i.val < N then liveRowRight c hab hN hm hr (i,(x l).2) hi (sel l) (noise l)
      (fun j => tape l (i,j)) else .done (i,(x l).2)
  have hp (i : Site N) : ProgramMeasurability.FamilyMeasurable (p i) (0,0) := by
    by_cases hi : i.val < N
    · simp only [p,dite_eq_left hi]
      exact liveRowRight_family c hab hN hm hr i hi hx.snd hsel hnoise
        (Measurable.of_eval fun j => (measurable_pi_apply (i,j)).comp htape)
    · simp only [p,dite_eq_right hi]
      exact ProgramMeasurability.done (0,0) (measurable_const.prodMk hx.snd)
  simpa only [p] using ProgramMeasurability.select p (0,0) hp (fun l => (x l).1) hx.fst

/-- The literal capped state recursion preserves measurable observations at
all finite raw prefixes, including each terminal and timeout branch. -/
theorem cappedScoreState_family (row : Ω → ℕ → S → ScoreProgram (Fin d) S)
    (hr : ∀ j, ProgramMeasurability.FamilyMeasurable (fun p : Ω × S => row p.1 j p.2) (0,0))
    (m j : ℕ) : ProgramMeasurability.FamilyMeasurable
      (fun p : Ω × S => cappedScoreState (row p.1) m j p.2) (0,0) := by
  induction m generalizing j with
  | zero => exact ProgramMeasurability.done (0,0) measurable_snd
  | succ m ih =>
    have hstop : MeasurableSet {p : Ω × S | p.2.1 = terminal N} :=
      (measurableSet_singleton _).preimage measurable_snd.fst
    have hn := (ih (j+1)).precomp
      (measurable_fst.fst.prodMk (measurable_snd : Measurable (Prod.snd : (Ω × S) × S → S)))
    have hb := ProgramMeasurability.bind _ _ (0,0) (0,0) (hr j) hn
    simpa only [cappedScoreState,Set.mem_ofPred_eq] using ProgramMeasurability.ite (0,0) hstop
      (ProgramMeasurability.done (0,0) measurable_snd) hb

/-- The entire literal current right-cell sampler is measurable after each
finite arbitrary raw-reply prefix, before any score oracle is fixed. -/
theorem nativeProgramRight_family {d J q : ℕ} (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) :
    ProgramMeasurability.FamilyMeasurable (c.nativeProgramRight (d:=d) (J:=J) (q:=q) hab hN hm hr) 0 := by
  let T := c.NativeTape d N J q
  let StateT := State N (EuclideanSpace ℝ (Fin d))
  let seed (i : ℕ) (w : T) := c.extendTape w.2 i
  have hseed (i : ℕ) : Measurable (seed i) := by
    unfold seed ProgramConfig.extendTape
    split
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact measurable_const
  let row (w : T) (i : ℕ) (x : StateT) : ScoreProgram (Fin d) StateT :=
    if hx : x.1.val < N then liveRowRight c hab hN hm hr x hx (seed i w).1.1 (seed i w).1.2
      (fun j => (seed i w).2 (x.1,j)) else .done x
  have hrow (i : ℕ) : ProgramMeasurability.FamilyMeasurable (fun p : T × StateT => row p.1 i p.2) (0,0) := by
    exact rowRight_family c hab hN hm hr measurable_snd
      (((hseed i).fst.fst).comp measurable_fst) (((hseed i).fst.snd).comp measurable_fst)
      (((hseed i).snd).comp measurable_fst)
  have hcapped := cappedScoreState_family row hrow (c.cap N J) 0
  have hstart : Measurable (fun w : T => (w,((0 : Site N),w.1))) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_fst)
  have hp := hcapped.precomp hstart
  have hout : Measurable (fun p : T × StateT =>
      if p.2.1 = terminal N then Real.exp (-c.b) • p.2.2 else 0) :=
    (measurable_snd.snd.const_smul (Real.exp (-c.b))).ite
      ((measurableSet_singleton _).preimage measurable_snd.fst) measurable_const
  have hfinal := ProgramMeasurability.map _ _ (0,0) 0 hp hout
  change ProgramMeasurability.FamilyMeasurable (fun w : T => c.nativeProgramRight hab hN hm hr w) 0
  simpa only [ProgramConfig.nativeProgramRight,cappedProgramRight,cappedScoreResult,
    row,seed,Function.comp_def] using hfinal

end SqrtDiffusion.CurrentMatching
