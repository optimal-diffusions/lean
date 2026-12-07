import SqrtDiffusion.Algorithm.NovemberPaperPaidQueryBound
import SqrtDiffusion.Algorithm.NovemberImplementedSeedStateLaw
import SqrtDiffusion.Algorithm.NovemberAddressedSeedReadout

/-! The oracle program at the literal November cap has exactly the output
law used in the quantitative comparison. The program and its input measure
are independent of the score; evaluation uses only the raw-score asks in
the existing score tree. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem cappedStateValue_eq_finiteSeedIteration {N : ℕ} {V Q : Type}
    (T : State N V → Q → State N V) (hT : ∀ x g,x.1=terminal N → T x g=x)
    (t : ℕ → Q) (m j : ℕ) (x : State N V) :
    cappedStateValue (fun l y => T y (t l)) m j x =
      Simulation.FiniteSeedIteration.run T m x (fun i => t (j+i.val)) := by
  induction m generalizing j x with
  | zero => rfl
  | succ m ih =>
    rw [cappedStateValue,Simulation.FiniteSeedIteration.run]
    have he (y : State N V) :
        Simulation.FiniteSeedIteration.run T m y (fun i => t (j+i.succ.val)) =
          cappedStateValue (fun l y => T y (t l)) m (j+1) y := by
      rw [ih]; congr 1; funext i
      change t (j+(i.val+1)) = t (j+1+i.val)
      rw [Nat.add_right_comm,Nat.add_assoc]
    simp only [he, Fin.val_zero, Nat.add_zero]
    split
    · rename_i h
      rw [hT _ _ h]
      cases m <;> simp [cappedStateValue,h]
    · rfl

set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000

namespace PaperPhysicalInput
variable {d : ℕ} (X : PaperPhysicalInput d) (B : PaperUniversalPredata)
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "K" => Addr (X.N B) (X.J B)

abbrev PaidRoundSeed :=
  ((Fin (X.q B) → V) × X.PredictorTape B) × (∀ k : K, X.CorrectorSeed B k)

def paidCorrectorSeedLaw (k : K) : Measure (X.CorrectorSeed B k) :=
  (X.plan B (fun _ _ => 0)).seedsLaw X.a X.b X.η B.C (X.ε B) k

instance paidCorrectorSeedLaw_probability (k : K) :
    IsProbabilityMeasure (X.paidCorrectorSeedLaw B k) := by
  unfold paidCorrectorSeedLaw
  infer_instance

def paidRoundSeedLaw : Measure (X.PaidRoundSeed B) :=
  ((probeLaw (ι:=Fin d) (X.q B)).prod (predictorTapeLaw (ι:=Fin d) (X.m B) (X.Jp B))).prod
    (Measure.pi (X.paidCorrectorSeedLaw B))

instance paidRoundSeedLaw_probability : IsProbabilityMeasure (X.paidRoundSeedLaw B) := by
  unfold paidRoundSeedLaw
  infer_instance

/-- Initial Gaussian and exactly M independent rounds of seed randomness.
Addressed corrector seeds are initialized independently of the bank. A
row reads just the seed at its chosen address. -/
def paidInputLaw : Measure (V × (Fin (X.M B) → X.PaidRoundSeed B)) :=
  (stdGaussian V).prod (Measure.pi fun _ : Fin (X.M B) => X.paidRoundSeedLaw B)

instance paidInputLaw_probability : IsProbabilityMeasure (X.paidInputLaw B) := by
  unfold paidInputLaw
  infer_instance

def extendPaidRoundSeed (t : Fin (X.M B) → X.PaidRoundSeed B) (i : ℕ) : X.PaidRoundSeed B :=
  if h : i<X.M B then t ⟨i,h⟩
  else Classical.choice (nonempty_of_isProbabilityMeasure (X.paidRoundSeedLaw B))

theorem extendPaidRoundSeed_fin (t : Fin (X.M B) → X.PaidRoundSeed B) (i : Fin (X.M B)) :
    X.extendPaidRoundSeed B t i.val = t i := by simp [extendPaidRoundSeed,i.isLt]

def paidProgramOnTape (w : V × (Fin (X.M B) → X.PaidRoundSeed B)) : ScoreProgram (Fin d) V :=
  let t := X.extendPaidRoundSeed B w.2
  X.paidCappedProgram B w.1 (fun n => (t n).1.1) (fun n => (t n).1.2) (fun n => (t n).2)

def paidStateStep (score : ℝ → V → V) :
    State (X.N B) V → X.PaidRoundSeed B → State (X.N B) V :=
  addressedSeedStep (seededRound (X.selector B score) recordPredictorTape)
    (fun k => (X.plan B score).readEndpoint X.a X.b X.η B.C (X.ε B) score k)

theorem paid_stateStep_terminal (score : ℝ → V → V) (x : State (X.N B) V)
    (t : X.PaidRoundSeed B) (hx : x.1=terminal (X.N B)) :
    X.paidStateStep B score x t = x := addressedSeedStep_terminal _ _ x hx t

theorem paid_readEndpoint_measurable (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (j : K) :
    Measurable ((X.plan B score).readEndpoint X.a X.b X.η B.C (X.ε B) score j) :=
  (X.plan B score).measurable_readEndpoint X.a X.b X.η B.C (X.ε B) score hs j
      (paperPaidRowPlan_cache_measurable (X.a_lt_b B) (X.N_pos B) X.η B.ca (X.m B) (X.Jp B) (X.r B)
        (X.m_pos B) (X.r_fits B) (X.radius B) score hs j)
      (paperPaidRowPlan_node_measurable (X.a_lt_b B) (X.N_pos B) X.η B.ca (X.m B) (X.Jp B) (X.r B)
        (X.m_pos B) (X.r_fits B) (X.radius B) score hs j)

theorem measurable_paidStateStep (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) :
    Measurable (Function.uncurry (X.paidStateStep B score)) :=
  measurable_addressedSeedStep _
    (measurable_seededRound _ _ (X.selector_measurable B score hs) measurable_recordPredictorTape)
    _ (X.paid_readEndpoint_measurable B score hs)

def terminalPhysicalReadout (x : State (X.N B) V) : V :=
  if x.1=terminal (X.N B) then Real.sqrt X.δ • x.2 else 0

theorem measurable_terminalPhysicalReadout : Measurable (X.terminalPhysicalReadout B) :=
  Measurable.ite ((measurableSet_singleton _).preimage measurable_fst)
    ((measurable_const (a:=Real.sqrt X.δ)).smul
      (measurable_snd : Measurable (Prod.snd : State (X.N B) V → V))) measurable_const

set_option maxHeartbeats 1800000 in
/-- Pointwise equality on all finite tapes. Extending the supplied tape
does not invent any extra observed round: the recursion reads only Fin M. -/
theorem paidProgramOnTape_value (score : ℝ → V → V)
    (w : V × (Fin (X.M B) → X.PaidRoundSeed B)) :
    (ScoreProgram.run score (X.paidProgramOnTape B w)).1 =
      X.terminalPhysicalReadout B (Simulation.FiniteSeedIteration.run (X.paidStateStep B score)
        (X.M B) (startTag w.1) w.2) := by
  let t := X.extendPaidRoundSeed B w.2
  change (ScoreProgram.run score (X.paidCappedProgram B w.1 (fun n => (t n).1.1)
    (fun n => (t n).1.2) (fun n => (t n).2))).1 = _
  have h := concretePaidCapped_run_value (J:=X.J B) (X.a_lt_b B) (X.N_pos B)
    X.etaPos.le X.etaLe B.ca B.C (X.ε B) (X.hf B) X.η (X.σ B)
    (X.m B) (X.Jp B) (X.r B) (X.m_pos B) (X.r_fits B) (X.radius B) (X.M B)
    (startTag w.1) (fun y : V => Real.sqrt X.δ • y) (fun n => (t n).1.1)
    (fun n => (t n).1.2) (fun n => (t n).2) score
  dsimp only at h
  change (ScoreProgram.run score (X.paidCappedProgram B w.1 (fun n => (t n).1.1)
    (fun n => (t n).1.2) (fun n => (t n).2))).1 = _ at h
  rw [h]
  let advance := fun (l : ℕ) (x : State (X.N B) V) =>
    if hx : x.1.val < X.N B then
      let j := selectAt (J:=X.J B) hx (X.hf B) X.η (X.σ B) (uniformClock X.a X.b x.1)
        (Function.uncurry (Oracle.normalizedField score)) x.2 (t l).1.1
      (nextSite x.1 j,(X.plan B score).readEndpoint X.a X.b X.η B.C (X.ε B) score
        (x.1,j) ((x.2,(t l).1.2),(t l).2 (x.1,j)))
    else x
  let y := cappedStateValue advance (X.M B) 0 (startTag w.1)
  change X.terminalPhysicalReadout B y = _
  have ha : advance = fun l x => X.paidStateStep B score x (t l) := by
    funext l x
    by_cases hx : x.1.val < X.N B
    · simp only [advance,paidStateStep,addressedSeedStep,dite_eq_left hx,ite_eq_left hx,
        seededRound,PaperPhysicalInput.selector,select,recordPredictorTape]
      rw [dite_eq_left hx]
      rfl
    · simp only [advance,paidStateStep,addressedSeedStep,dite_eq_right hx,ite_eq_right hx]
  unfold y
  rw [ha,cappedStateValue_eq_finiteSeedIteration _ (X.paid_stateStep_terminal B score)]
  have hTape : (fun i : Fin (X.M B) => t (0+i.val)) = w.2 := by
    funext i
    rw [Nat.zero_add]
    exact X.extendPaidRoundSeed_fin B w.2 i
  rw [hTape]

theorem paidProgramOnTape_measurable (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) :
    Measurable (fun w => (ScoreProgram.run score (X.paidProgramOnTape B w)).1) := by
  simp_rw [X.paidProgramOnTape_value B score]
  exact (X.measurable_terminalPhysicalReadout B).comp
    ((Simulation.FiniteSeedIteration.measurable_run _ (X.measurable_paidStateStep B score hs) _).comp
      ((measurable_prodMk_left.comp measurable_fst).prodMk measurable_snd))

set_option maxHeartbeats 2800000 in
/-- Equality to the *named actual* algorithmOutput, at precisely its M,
initial Gaussian, probe law, predictor tape, physical row and rescaling. -/
theorem paidProgramOnTape_outputLaw (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) :
    (X.paidInputLaw B).map (fun w => (ScoreProgram.run score (X.paidProgramOnTape B w)).1) =
      X.algorithmOutput B score hs := by
  let μ := probeLaw (ι:=Fin d) (X.q B)
  let ν := predictorTapeLaw (ι:=Fin d) (X.m B) (X.Jp B)
  let pick := X.selector B score
  let pred : (State (X.N B) V × Level (X.J B)) × X.PredictorTape B → X.PredictorTape B := recordPredictorTape
  let S := seededReadout μ pick (X.selector_measurable B score hs)
  let P := seededReadout ν pred measurable_recordPredictorTape
  let read := (X.plan B score).readEndpoint X.a X.b X.η B.C (X.ε B) score
  let E := (X.plan B score).executedKernel X.a X.b X.η B.C (X.ε B) score
    (X.paid_readEndpoint_measurable B score hs)
  let κ := implStateKernel S P (X.pad B) E
  let T := X.paidStateStep B score
  let q := X.paidRoundSeedLaw B
  have hT : Measurable (Function.uncurry T) := X.measurable_paidStateStep B score hs
  have hκ (x : State (X.N B) V) : κ x = q.map (T x) := by
    exact (addressedSeedStep_law S P (X.pad B) (μ.prod ν) (seededRound pick pred)
      (measurable_seededRound _ _ (X.selector_measurable B score hs) measurable_recordPredictorTape)
      (fun z _ => seededRound_joint_row μ ν pick pred (X.selector_measurable B score hs)
        measurable_recordPredictorTape z)
      (X.paidCorrectorSeedLaw B) read (X.paid_readEndpoint_measurable B score hs) x).symm
  let P₀ := stdGaussian V
  let μ₀ := P₀.map (startTag (N:=X.N B))
  let ρ := Measure.pi fun _ : Fin (X.M B) => q
  let m := X.M B
  let r := X.terminalPhysicalReadout B
  have hr : Measurable r := X.measurable_terminalPhysicalReadout B
  let f : State (X.N B) V × (Fin m → X.PaidRoundSeed B) → State (X.N B) V :=
    fun p => Simulation.FiniteSeedIteration.run T m p.1 p.2
  have hf : Measurable f := Simulation.FiniteSeedIteration.measurable_run T hT m
  let tag : V × (Fin m → X.PaidRoundSeed B) → State (X.N B) V × (Fin m → X.PaidRoundSeed B) :=
    Prod.map (startTag (N:=X.N B)) id
  have htag : Measurable tag := measurable_prodMk_left.prodMap measurable_id
  have hm : (P₀.prod ρ).map tag = μ₀.prod ρ := by
    have ht0 : Measurable (startTag (N:=X.N B) (Z:=V)) := measurable_prodMk_left
    have ht1 : Measurable (id : (Fin m → X.PaidRoundSeed B) → _) := measurable_id
    simpa only [tag, μ₀, Measure.map_id] using (Measure.map_prod_map P₀ ρ ht0 ht1).symm
  have hrun : (μ₀.prod ρ).map f = μ₀.bind (κ ^ m) :=
    Simulation.FiniteSeedIteration.prod_map_run_eq_bind_pow T hT q κ hκ m μ₀
  let L := implLaw S P (X.pad B) E P₀ m
  have marg : L.map (stateAt m) = μ₀.bind (κ ^ m) :=
    implLaw_map_stateAt_eq_bind_pow S P (X.pad B) E P₀ m
  have hPoint : (fun w => (ScoreProgram.run score (X.paidProgramOnTape B w)).1) =
      (r ∘ f) ∘ tag := funext (X.paidProgramOnTape_value B score)
  change (P₀.prod ρ).map (fun w => (ScoreProgram.run score (X.paidProgramOnTape B w)).1) =
    L.map (r ∘ stateAt m)
  rw [hPoint,← Measure.map_map (hr.comp hf) htag,hm,← Measure.map_map hr hf,hrun,
    ←marg,Measure.map_map hr (measurable_stateAt m)]

/-- On the same finitely randomized program whose law is identified above,
every possible execution obeys the deterministic fifth-logarithm bound. -/
theorem paidProgramOnTape_replies_bound (w : V × (Fin (X.M B) → X.PaidRoundSeed B))
    {y : V} {trace : List (ScoreEvent (Fin d))}
    (h : Replies (X.paidProgramOnTape B w) y trace) :
    (trace.length:ℝ) ≤ paperLiteralQueryConstant B * X.L^5 * cappedQueryShape X.ds X.η X.L :=
  X.paidCappedProgram_replies_bound B w.1 _ _ _ h

end PaperPhysicalInput
end SqrtDiffusion.NovemberGridPadding.SinglePath
