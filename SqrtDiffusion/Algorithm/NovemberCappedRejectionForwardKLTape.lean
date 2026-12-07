import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLExecuted
import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSMeasurable
import SqrtDiffusion.Algorithm.Execution.DispatchMeasureComposition

/-! Exact fresh finite-tape semantics for a deterministically clocked
sequence of nonhomogeneous kernels. In particular, the law in the KL
comparison is the same law as the paid, physically queried FORS program. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion.Algorithm.Execution
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.Simulation
variable {S Q Z : Type*} [MeasurableSpace S] [MeasurableSpace Q] [MeasurableSpace Z]

def timedTapeRead (T : ℕ → S → Q → S) : (n j : ℕ) → S → (Fin n → Q) → S
  | 0, _, s, _ => s
  | n+1, j, s, w => timedTapeRead T n (j+1) (T j s (w 0)) (fun i => w i.succ)

theorem measurable_timedTapeRead (T : ℕ → S → Q → S)
    (hT : ∀ i, Measurable (Function.uncurry (T i))) (n j : ℕ) :
    Measurable (fun z : S × (Fin n → Q) => timedTapeRead T n j z.1 z.2) := by
  induction n generalizing j with
  | zero => exact measurable_fst
  | succ n ih =>
    exact (ih (j+1)).comp (((hT j).comp (measurable_fst.prodMk
      ((measurable_pi_apply 0).comp measurable_snd))).prodMk
        (Measurable.of_eval (fun i => (measurable_pi_apply i.succ).comp measurable_snd)))

def timedRowComposition (K : ℕ → Kernel S S) : (n j : ℕ) → Kernel S S
  | 0, _ => Kernel.id
  | n+1, j => (timedRowComposition K n (j+1)) ∘ₖ K j

theorem timedTapeRead_map (T : ℕ → S → Q → S) (hT : ∀ i, Measurable (Function.uncurry (T i)))
    (ν : Measure Q) [IsProbabilityMeasure ν] (K : ℕ → Kernel S S)
    (hK : ∀ i s, K i s = ν.map (T i s)) (n j : ℕ) (s : S) :
    (Measure.pi (fun _ : Fin n => ν)).map (timedTapeRead T n j s) = timedRowComposition K n j s := by
  induction n generalizing j s with
  | zero =>
    change (Measure.pi (fun _ : Fin 0 => ν)).map (fun _ => s) = Measure.dirac s
    simp only [Measure.map_const,measure_univ,one_smul]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Q) 0
    let F : Q × (Fin n → Q) → S := fun p => timedTapeRead T n (j+1) (T j s p.1) p.2
    have hs : Measurable (T j s) := (hT j).comp measurable_prodMk_left
    have hF : Measurable F := (measurable_timedTapeRead T hT n (j+1)).comp
      ((hs.comp measurable_fst).prodMk measurable_snd)
    have he : (Measure.pi (fun _ : Fin (n+1) => ν)).map e =
        ν.prod (Measure.pi (fun _ : Fin n => ν)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).map_eq
    calc
      _ = ((Measure.pi (fun _ : Fin (n+1) => ν)).map e).map F := by
        rw [Measure.map_map hF e.measurable]
        rfl
      _ = (ν.prod (Measure.pi (fun _ : Fin n => ν))).map F := by rw [he]
      _ = ν.bind (fun q => (Measure.pi (fun _ : Fin n => ν)).map
          (fun t => timedTapeRead T n (j+1) (T j s q) t)) := dispatch_prod_map _ _ F hF
      _ = ν.bind (fun q => timedRowComposition K n (j+1) (T j s q)) := by
        congr 1
        funext q
        exact ih _ _
      _ = (ν.map (T j s)).bind (timedRowComposition K n (j+1)) :=
        (dispatch_bind_map ν (T j s) hs _ (timedRowComposition K n (j+1)).measurable).symm
      _ = _ := by rw [←hK j s]; rfl

theorem rejectionEndpointLaw_firstStep (start : Measure S) (rows : ℕ → S → Measure S) (n j : ℕ) :
    rejectionEndpointLaw start (fun i => rows (j+i)) (n+1) =
      rejectionEndpointLaw (start.bind (rows j)) (fun i => rows (j+1+i)) n := by
  induction n with
  | zero => simp [rejectionEndpointLaw]
  | succ n ih =>
    change (rejectionEndpointLaw start (fun i => rows (j+i)) (n+1)).bind (rows (j+(n+1))) = _
    rw [ih]
    change (rejectionEndpointLaw _ _ n).bind (rows (j+(n+1))) =
      (rejectionEndpointLaw _ _ n).bind (rows (j+1+n))
    rw [show j+(n+1)=j+1+n by omega]

theorem bind_timedRowComposition (start : Measure S) (K : ℕ → Kernel S S) (n j : ℕ) :
    start.bind (timedRowComposition K n j) = rejectionEndpointLaw start (fun i => K (j+i)) n := by
  induction n generalizing start j with
  | zero => exact Measure.bind_dirac
  | succ n ih =>
    calc
      _ = (start.bind (K j)).bind (timedRowComposition K n (j+1)) :=
        (Measure.bind_bind (K j).measurable.aemeasurable (timedRowComposition K n (j+1)).measurable.aemeasurable).symm
      _ = _ := (ih _ _).trans (rejectionEndpointLaw_firstStep start (fun i => K i) n j).symm

theorem init_timedTapeRead_law (T : ℕ → S → Q → S) (hT : ∀ i, Measurable (Function.uncurry (T i)))
    (ν : Measure Q) [IsProbabilityMeasure ν] (K : ℕ → Kernel S S)
    (hK : ∀ i s, K i s = ν.map (T i s)) (μ : Measure Z) (init : Z → S)
    (hi : Measurable init) (n : ℕ) :
    (μ.prod (Measure.pi (fun _ : Fin n => ν))).map (fun w => timedTapeRead T n 0 (init w.1) w.2) =
      rejectionEndpointLaw (μ.map init) (fun i => K i) n := by
  let F : Z × (Fin n → Q) → S := fun w => timedTapeRead T n 0 (init w.1) w.2
  have hF : Measurable F := (measurable_timedTapeRead T hT n 0).comp
    ((hi.comp measurable_fst).prodMk measurable_snd)
  calc
    _ = μ.bind (fun z => (Measure.pi (fun _ : Fin n => ν)).map (timedTapeRead T n 0 (init z))) :=
      dispatch_prod_map _ _ F hF
    _ = μ.bind (fun z => timedRowComposition K n 0 (init z)) := by
      congr 1
      funext z
      exact timedTapeRead_map T hT ν K hK n 0 (init z)
    _ = (μ.map init).bind (timedRowComposition K n 0) :=
      (dispatch_bind_map μ init hi _ (timedRowComposition K n 0).measurable).symm
    _ = _ := by simpa only [Nat.zero_add] using bind_timedRowComposition (μ.map init) K n 0

end SqrtDiffusion.Simulation

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
open SqrtDiffusion.Simulation ScoreProgram
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def paidFiniteRowValue {R n : ℕ} (B : ℝ) (score : ℝ → V → V) (t : ℝ × ℝ)
    (x : V) (w : Fin R → AttemptTape d n) : V :=
  (ScoreProgram.run score (rowProgram B t.1 t.2 n x (List.ofFn (fun i => packAttempt (w i))))).1

theorem fullProgram_reads_timedTape {R n : ℕ} (B : ℝ) (score : ℝ → V → V)
    (clock : ℕ → ℝ × ℝ) (k j : ℕ) (x : V) (w : Fin k → Fin R → AttemptTape d n) :
    (ScoreProgram.run score (fullProgram B n x (packRows (fun i => clock (j+i.val)) w))).1 =
      timedTapeRead (fun i => paidFiniteRowValue B score (clock i)) k j x w := by
  induction k generalizing j x with
  | zero => rfl
  | succ k ih =>
    rw [packRows, List.ofFn_succ, fullProgram,run_bind]
    simp only [Nat.add_zero, Fin.val_zero, Fin.val_succ]
    let v := paidFiniteRowValue B score (clock j) x (w 0)
    have h := ih (j+1) v (fun i => w i.succ)
    rw [timedTapeRead]
    simpa only [v,paidFiniteRowValue,packRows,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Same `paidFiniteFORS` whose oracle instructions are counted, and the
same finite product of Gaussian, Poisson, uniform, and factor tapes. -/
theorem paidFiniteFORS_fullLaw {k R n : ℕ} (B : ℝ≥0) (uInit : ℝ) (score : ℝ → V → V)
    (clock : ℕ → ℝ × ℝ)
    (hrow : ∀ i, Measurable (Function.uncurry
      (paidFiniteRowValue (R:=R) (n:=n) B score (clock i))))
    (K : ℕ → Kernel V V)
    (hK : ∀ i x, K i x = (Measure.pi (fun _ : Fin R => attemptLaw d n B)).map
      (paidFiniteRowValue (B:ℝ) score (clock i) x)) :
    (fullTapeLaw d k R n B).map (fun w =>
        (ScoreProgram.run score (paidFiniteFORS B uInit (fun i => clock i.val) w)).1) =
      rejectionEndpointLaw ((stdGaussian V).map (fun z => Oracle.noiseScale uInit • z))
        (fun i => K i) k := by
  let f := fun i => paidFiniteRowValue (R:=R) (n:=n) (B:ℝ) score (clock i)
  have ht (w : FullTape d k R n) :
      (ScoreProgram.run score (paidFiniteFORS B uInit (fun i => clock i.val) w)).1 =
        timedTapeRead f k 0 (Oracle.noiseScale uInit • w.1) w.2 := by
    simpa only [Nat.zero_add,paidFiniteFORS,f] using
      fullProgram_reads_timedTape B score clock k 0 (Oracle.noiseScale uInit • w.1) w.2
  simp_rw [ht]
  exact init_timedTapeRead_law f hrow _ K hK (stdGaussian V)
    (fun z => Oracle.noiseScale uInit • z) (measurable_const_smul _) k

/-- No row-measurability certificate or row-law identifications are
assumed here. The chain rows are the explicit pushforwards of one finite
batch through the same literal row program. -/
theorem paidFiniteFORS_exact_chronological_law {k R n : ℕ} (B : ℝ≥0) (uInit : ℝ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (clock : ℕ → ℝ × ℝ) :
    (fullTapeLaw d k R n B).map (fun w =>
        (ScoreProgram.run score (paidFiniteFORS B uInit (fun i => clock i.val) w)).1) =
      rejectionEndpointLaw ((stdGaussian V).map (fun z => Oracle.noiseScale uInit • z))
        (fun i x => (Measure.pi (fun _ : Fin R => attemptLaw d n B)).map
          (paidFiniteRowValue (B:ℝ) score (clock i) x)) k := by
  let T := fun i => paidFiniteRowValue (R:=R) (n:=n) (B:ℝ) score (clock i)
  have hT (i : ℕ) : Measurable (Function.uncurry (T i)) :=
    measurable_tape_row B (clock i).1 (clock i).2 score hs
  let ν := Measure.pi (fun _ : Fin R => attemptLaw d n B)
  let K := fun i => seededReadout ν (Function.uncurry (T i)) (hT i)
  have hK (i : ℕ) (x : V) : K i x = ν.map (T i x) :=
    seededReadout_apply ν (Function.uncurry (T i)) (hT i) x
  exact (paidFiniteFORS_fullLaw B uInit score clock hT K hK).trans
    (congrArg (fun rows => rejectionEndpointLaw _ rows k) (funext (fun i => funext (hK i))))

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
