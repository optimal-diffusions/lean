import SqrtDiffusion.Algorithm.DigestionNativePaidLaw

/-! A one-round and chronological kernel law of the same native counted tape.
The independent selector and nodal randomness remains retained in the round
record before evaluating the selected corrector at that address. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Digestion

namespace SqrtDiffusion.Algorithm.Digestion

set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "seedLaw" => SqrtDiffusion.Simulation.OneCoin.seedLaw
variable {d N J q : ℕ}

def ProgramConfig.nativeSelector (c : ProgramConfig) (score : ℝ → V[d] → V[d]) :
    State N V[d] × (Fin q → V[d]) → Level J :=
  fixedSelector (uniformClock c.a c.b) (c.hf N) c.precision c.sigma
    (Function.uncurry (Oracle.normalizedField score))

theorem ProgramConfig.nativeSelector_measurable (c : ProgramConfig) (hab : c.a < c.b)
    (hN : 0 < N) (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score)) :
    Measurable (c.nativeSelector (N := N) (J := J) (q := q) score) :=
  measurable_fixedSelector (uniformClock c.a c.b)
    (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)) c.precision c.sigma
    (Function.uncurry (Oracle.normalizedField score)) (Oracle.measurable_normalizedField hs)

def ProgramConfig.nativeRecorder (c : ProgramConfig) (score : ℝ → V[d] → V[d])
    (v : (State N V[d] × Level J) × (ℕ → V[d])) : RetainedVisitData d :=
  let t := uniformClock c.a c.b v.1.1.1
  (Oracle.normalizedField score t v.1.1.2,v.2)

theorem ProgramConfig.nativeRecorder_measurable (c : ProgramConfig)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score)) :
    Measurable (c.nativeRecorder (N := N) (J := J) score) := by
  have ht : Measurable (fun v : (State N V[d] × Level J) × (ℕ → V[d]) =>
      uniformClock c.a c.b v.1.1.1) :=
    (measurable_of_countable (uniformClock (N := N) c.a c.b)).comp measurable_fst.fst.fst
  exact ((Oracle.measurable_normalizedField hs).comp (ht.prodMk measurable_fst.fst.snd)).prodMk
    measurable_snd

theorem ProgramConfig.draw_eq_seededRound (c : ProgramConfig) (score : ℝ → V[d] → V[d]) :
    c.draw (N := N) (J := J) (q := q) score =
      seededRound (c.nativeSelector score) (c.nativeRecorder score) := rfl

def nativeNodalLaw (d : ℕ) : Measure (ℕ → V[d]) :=
  Measure.infinitePi (fun _ : ℕ => stdGaussian V[d])

instance (d : ℕ) : IsProbabilityMeasure (nativeNodalLaw d) := by
  unfold nativeNodalLaw
  infer_instance

def ProgramConfig.nativeStateKernel (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) : Kernel (State N V[d]) (State N V[d]) :=
  seededReadout (c.nativeSeedLaw d N J q)
    (Function.uncurry (c.addressedStep hab hN hm hr score))
    (c.addressedStep_measurable hab hN hm hr score hs)

theorem ProgramConfig.nativeStateKernel_apply (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) (v : State N V[d]) :
    c.nativeStateKernel hab hN hm hr score hs J q v =
      (c.nativeSeedLaw d N J q).map (c.addressedStep hab hN hm hr score v) :=
  seededReadout_apply _ _ _ v

set_option maxHeartbeats 1300000 in
theorem ProgramConfig.nativeStateKernel_is_recordedRound (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) (pad : Draw J (RetainedVisitData d)) (v : State N V[d]) :
    let B := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι := Fin d) q) B (c.nativeSelector_measurable hab hN score hs)
    let P := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs)
    let Q := fun k : Addr N J =>
      (c.readyAt (d := d) hm hr k).paidKernel c.order score c.eta (c.localRadius (c.stepAt N k.2))
        (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le
    c.nativeStateKernel hab hN hm hr score hs J q v =
      (((paddedRecording S P pad) ⊗ₖ paddedCompletion (implementedLookup Q)).map Prod.snd) v := by
  intro B R S P Q
  rw [c.nativeStateKernel_apply hab hN hm hr score hs J q v]
  let f := fun k : Addr N J => (c.readyAt (d := d) hm hr k).paidReadout c.order score c.eta
    (c.localRadius (c.stepAt N k.2)) (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le
  have hf (k : Addr N J) : Measurable (f k) :=
    (c.readyAt hm hr k).paidReadout_measurable c.order score hs c.eta
      (c.localRadius (c.stepAt N k.2)) (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le
  have hseed (k : Addr N J) : seededReadout (seedLaw d c.order) (f k) (hf k) = Q k := rfl
  have hR (x : State N V[d]) (_ : x.1.val < N) :
      ((probeLaw (ι := Fin d) q).prod (nativeNodalLaw d)).map (fun w => c.draw score (x,w)) =
        (S ⊗ₖ P) x := by
    rw [c.draw_eq_seededRound (N := N) (J := J) (q := q) score]
    exact seededRound_joint_row _ _ B R
      (c.nativeSelector_measurable hab hN score hs) (c.nativeRecorder_measurable score hs) x
  have h := addressedSeedStep_law S P pad ((probeLaw (ι := Fin d) q).prod (nativeNodalLaw d))
    (c.draw score) (c.draw_measurable hab hN score hs) hR (fun _ : Addr N J => seedLaw d c.order)
    f hf v
  simpa only [ProgramConfig.addressedStep,ProgramConfig.nativeSeedLaw,nativeNodalLaw,hseed] using h

/-- At the actual cap, the joint seed map is the chronological Markov law's
readout, and the latter's live rows are the revised kernel above. -/
theorem ProgramConfig.nativeSampler_outputLaw_eq_iteratedKernel (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) :
    (c.nativeCountedSampler d N J q hab hN hm hr).outputLaw score =
      (((stdGaussian V[d]).map (startTag (N := N))).bind
        (c.nativeStateKernel hab hN hm hr score hs J q ^ c.cap N J)).map c.nativeReadout := by
  rw [c.nativeSampler_outputLaw d N J q hab hN hm hr score]
  let F := fun p : State N V[d] × (Fin (c.cap N J) → AddressedRowSeed c d N J q) =>
    Simulation.FiniteSeedIteration.run (c.addressedStep hab hN hm hr score) (c.cap N J) p.1 p.2
  have hF : Measurable F := Simulation.FiniteSeedIteration.measurable_run _
    (c.addressedStep_measurable hab hN hm hr score hs) _
  have htag : Measurable (startTag (N := N) : V[d] → State N V[d]) :=
    (measurable_const (a := (0 : Site N))).prodMk measurable_id
  have hpair := Measure.map_prod_map (stdGaussian V[d])
    (Measure.pi (fun _ : Fin (c.cap N J) => c.nativeSeedLaw d N J q)) htag measurable_id
  rw [Measure.map_id] at hpair
  have hIter := Simulation.FiniteSeedIteration.prod_map_run_eq_bind_pow
    (c.addressedStep hab hN hm hr score) (c.addressedStep_measurable hab hN hm hr score hs)
    (c.nativeSeedLaw d N J q) (c.nativeStateKernel hab hN hm hr score hs J q)
    (c.nativeStateKernel_apply hab hN hm hr score hs J q) (c.cap N J)
    ((stdGaussian V[d]).map (startTag (N := N)))
  rw [← hIter, hpair, Measure.map_map hF (htag.prodMap measurable_id),
    Measure.map_map c.nativeReadout_measurable (hF.comp (htag.prodMap measurable_id))]
  rfl

end SqrtDiffusion.Algorithm.Digestion
