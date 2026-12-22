import SqrtDiffusion.CurrentMatching.KernelSemantics
import Mathlib.Probability.Independence.InfinitePi

/-! Exact finite absorbed-history laws under the compiler's original iid tape. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
open SqrtDiffusion.Simulation
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

private theorem run_eq_foldl {X U : Type*} (T : X → U → X) (n : ℕ) (x : X) (q : Fin n → U) :
    FiniteSeedIteration.run T n x q = (List.ofFn q).foldl T x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [FiniteSeedIteration.run,List.ofFn_succ,List.foldl_cons,ih]

private theorem run_snoc {X U : Type*} (T : X → U → X) (n : ℕ) (x : X) (q : Fin n → U) (u : U) :
    FiniteSeedIteration.run T (n+1) x (Fin.snoc q u) = T (FiniteSeedIteration.run T n x q) u := by
  rw [run_eq_foldl,run_eq_foldl,List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.foldl_append,List.foldl_cons,List.foldl_nil]

omit [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O] in
/-- Every tape produces the chronological finite iteration, including its
actual history and any already absorbed output. -/
theorem fieldState_eq_run (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (q₀ : Q) (l : L) (f : Q → R) (w : Tape) (n : ℕ) :
    fieldState F q₀ l f w n = FiniteSeedIteration.run (fieldStep F q₀ l f) n (.inr []) (fun i => w i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprefix : (fun i : Fin (n+1) => w i.val) = Fin.snoc (fun i : Fin n => w i.val) (w n) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.val_last,Fin.snoc_last]
      · simp only [Fin.val_castSucc,Fin.snoc_castSucc]
    rw [fieldState,ih,hprefix,run_snoc]

/-- Original fresh randomness, independent in every coordinate. -/
def tapeLaw : Measure Tape := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))

instance tapeLaw_probability : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

theorem tapeLaw_prefix (n : ℕ) : tapeLaw.map (fun w (i : Fin n) => w i.val) =
    Measure.pi (fun _ : Fin n => (volume : Measure unitInterval)) := by
  rw [tapeLaw,Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,Measure.infinitePi_eq_pi]

/-- The actual compiled run and the public policy have identical finite
absorbed-history laws, uniformly in each exogenous data value and score. -/
theorem fieldState_law (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => F (p,u)) = κ p)
    (q₀ : Q) (l : L) (f : Q → R) (hf : Measurable f) (n : ℕ) :
    tapeLaw.map (fun w => fieldState F q₀ l f w n) = (publicStep κ l f ^ n) (.inr []) := by
  let T := fieldStep F q₀ l f
  have hT : Measurable (Function.uncurry T) := measurable_fieldStep F hF q₀ l f hf
  have hprefix : Measurable (fun w : Tape => (fun i : Fin n => w i.val)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hrun : Measurable (FiniteSeedIteration.run T n (.inr [])) :=
    (FiniteSeedIteration.measurable_run T hT n).comp (measurable_const.prodMk measurable_id)
  calc
    _ = tapeLaw.map (FiniteSeedIteration.run T n (.inr []) ∘ (fun w : Tape => fun i : Fin n => w i.val)) := by
      congr 1
      funext w
      exact fieldState_eq_run F q₀ l f w n
    _ = (tapeLaw.map (fun w : Tape => fun i : Fin n => w i.val)).map (FiniteSeedIteration.run T n (.inr [])) :=
      (Measure.map_map hrun hprefix).symm
    _ = (Measure.pi (fun _ : Fin n => (volume : Measure unitInterval))).map (FiniteSeedIteration.run T n (.inr [])) := by
      rw [tapeLaw_prefix]
    _ = _ := FiniteSeedIteration.map_run_eq_pow T hT volume (publicStep κ l f)
      (fun st => publicStep_eq_randomizedStep κ F hF hrep q₀ l f hf st) n (.inr [])

end SqrtDiffusion.CurrentMatching.KernelCompiler
