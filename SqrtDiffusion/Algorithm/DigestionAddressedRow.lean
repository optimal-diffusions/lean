import SqrtDiffusion.Algorithm.DigestionActualVisitTV
import SqrtDiffusion.Algorithm.DigestionFixedSelectorHistory
import SqrtDiffusion.Algorithm.NovemberAddressedSeedReadout
import SqrtDiffusion.Predictor.NovemberCausalPhysical

/-! Actual addressed paid-row readout. Freezing the address and observed
anchor before reading the corrector tape is essential: it is the same draw
as the algorithm, not a later resampled anchor. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal

namespace SqrtDiffusion.Algorithm.Digestion

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Seed" => SqrtDiffusion.Simulation.OneCoin.Seed

abbrev RawVisitSeed (d q : ℕ) := (Fin q → V[d]) × (ℕ → V[d])
abbrev RetainedVisitData (d : ℕ) := V[d] × (ℕ → V[d])
abbrev VisitLabels (d : ℕ) := V[d] × RetainedVisitData d

variable {d N J q : ℕ}

def ProgramConfig.readyAt (c : ProgramConfig) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (k : Addr N J) : ReadyVisit d c.r (VisitLabels d) where
  mesh := squareMesh (c.stepAt N k.2) c.m c.Jp c.r hm hr
  weights := squareWeights (c.stepAt N k.2) c.m c.Jp c.r hm hr
  cells := (c.Jp+1)*c.m
  z := Prod.fst
  cache := fun l => l.2.1
  s := fun _ => uniformClock c.a c.b k.1
  precision := fun _ => c.eta*c.stepAt N k.2/c.Ca
  noise := fun l => l.2.2
  mz := measurable_fst
  mc := measurable_snd.fst
  ms := measurable_const
  ma := measurable_const
  mnoise := fun i => (measurable_pi_apply i).comp measurable_snd.snd
  mweight := fun j => continuous_iff_continuousAt.mpr (fun x =>
    ((squareBasis j).hasDerivAt x).continuousAt)

theorem ProgramConfig.readyAt_clock_zero (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (k : Addr N J) :
    (c.readyAt (d := d) hm hr k).mesh.time 0 = 0 :=
  elapsedTime_zero _ _ _

theorem ProgramConfig.readyAt_clock_strict (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (k : Addr N J) (i : ℕ) :
    (c.readyAt (d := d) hm hr k).mesh.time i <
      (c.readyAt (d := d) hm hr k).mesh.time (i+1) :=
  elapsedTime_lt_succ (c.stepAt_pos hab hN k.2) hm _ _

theorem ProgramConfig.readyAt_clock_end (c : ProgramConfig) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (k : Addr N J) :
    (c.readyAt (d := d) hm hr k).mesh.time (c.readyAt (d := d) hm hr k).cells = c.stepAt N k.2 :=
  elapsedTime_terminal _ _ hm

def ProgramConfig.draw (c : ProgramConfig) (score : ℝ → V[d] → V[d])
    (f : State N V[d] × RawVisitSeed d q) : Draw J (RetainedVisitData d) :=
  let s := uniformClock c.a c.b f.1.1
  (fixedSelector (J := J) (uniformClock c.a c.b) (c.hf N) c.precision c.sigma
      (Function.uncurry (Oracle.normalizedField score)) (f.1,f.2.1),
    (Oracle.normalizedField score s f.1.2,f.2.2))

theorem ProgramConfig.draw_measurable (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score)) :
    Measurable (c.draw (N := N) (J := J) (q := q) score) := by
  have ho := Oracle.measurable_normalizedField hs
  have hsel := measurable_fixedSelector (N := N) (J := J) (q := q) (uniformClock c.a c.b)
    (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)) c.precision c.sigma
    (Function.uncurry (Oracle.normalizedField score)) ho
  have ht : Measurable (fun f : State N V[d] × RawVisitSeed d q => uniformClock c.a c.b f.1.1) :=
    (measurable_of_countable (uniformClock (N := N) c.a c.b)).comp measurable_fst.fst
  exact (hsel.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    ((ho.comp (ht.prodMk measurable_fst.snd)).prodMk measurable_snd.snd)

abbrev AddressedRowSeed (c : ProgramConfig) (d N J q : ℕ) :=
  RawVisitSeed d q × (Addr N J → Seed d c.order)

def ProgramConfig.addressedStep (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (score : ℝ → V[d] → V[d]) :
    State N V[d] → AddressedRowSeed c d N J q → State N V[d] :=
  addressedSeedStep (c.draw score) (fun k => (c.readyAt hm hr k).paidReadout c.order score
    c.eta (c.localRadius (c.stepAt N k.2)) (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le)

theorem ProgramConfig.addressedStep_measurable (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (score : ℝ → V[d] → V[d])
    (hs : Measurable (Function.uncurry score)) :
    Measurable (Function.uncurry (c.addressedStep (J := J) (q := q) hab hN hm hr score)) :=
  measurable_addressedSeedStep _ (c.draw_measurable hab hN score hs) _ (fun k =>
    (c.readyAt hm hr k).paidReadout_measurable c.order score hs c.eta
      (c.localRadius (c.stepAt N k.2)) (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le)

theorem ProgramConfig.addressedStep_terminal (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (score : ℝ → V[d] → V[d])
    (x : State N V[d]) (hx : x.1 = terminal N) (g : AddressedRowSeed c d N J q) :
    c.addressedStep hab hN hm hr score x g = x :=
  addressedSeedStep_terminal _ _ x hx g

set_option maxHeartbeats 1300000 in
theorem ProgramConfig.liveRow_run_eq_addressedStep (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (score : ℝ → V[d] → V[d])
    (x : State N V[d]) (hx : x.1.val < N) (g : AddressedRowSeed c d N J q) :
    (run score (liveRow c hab hN hm hr x hx g.1.1 g.1.2
      (fun j => g.2 (x.1,j)))).1 = c.addressedStep hab hN hm hr score x g := by
  simp only [liveRow,run_bind,ProgramConfig.addressedStep, addressedSeedStep,
    ite_eq_left hx,ProgramConfig.draw,fixedSelector,dite_eq_left hx]
  have he := fixedPaidSelectorAt_run (J := J) hx (c.hf N) c.precision c.sigma
    (uniformClock c.a c.b x.1) x.2 g.1.1 score
  generalize h : (run score (fixedPaidSelectorAt (J := J) hx (c.hf N) c.precision c.sigma
    (uniformClock c.a c.b x.1) x.2 g.1.1)).1 = u
  rw [h] at he
  subst u
  rw [run_map]
  rfl

end SqrtDiffusion.Algorithm.Digestion
