import DiffusionLower.Revision20261203.PreprocessingGaussianIteration

/-! The deterministic transcript of the adaptive measurement program
uses the same latent vector at every step. This is the simulator one
can couple to the actual score and training experiments. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {S : Type*} [MeasurableSpace S] {m : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin m)

def AdaptiveLinearProgram.runState (A : AdaptiveLinearProgram S m) (s : S) (u : V) :
    ℕ → S
  | 0 => s
  | n+1 => let p := A.runState s u n; A.update n (p,⟪A.row n p,u⟫)

def AdaptiveLinearProgram.runStage (A : AdaptiveLinearProgram S m) (s : S) (u : V) :
    (n : ℕ) → GaussianStage S m n
  | 0 => initialGaussianStage s
  | n+1 => (A.stageObserved n (A.runStage s u n,u)).1

@[simp] theorem AdaptiveLinearProgram.runStage_public_state (A : AdaptiveLinearProgram S m)
    (s : S) (u : V) (n : ℕ) : (A.runStage s u n).val.1=A.runState s u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change A.update n ((A.runStage s u n).val.1,⟪A.row n (A.runStage s u n).val.1,u⟫)=_
    rw [ih]
    rfl

theorem AdaptiveLinearProgram.measurable_stageObserved_public (A : AdaptiveLinearProgram S m) (n : ℕ) :
    Measurable (A.stageObserved n) := by
  let T := GaussianStage S m n
  let s := fun p : T × V => p.1.val.1
  have hSV : Measurable (fun p : T => p.val) := measurable_subtype_coe
  have hs : Measurable s := measurable_fst.comp (hSV.comp measurable_fst)
  have hInner : Continuous (fun p : V × V => ⟪p.1,p.2⟫) := by fun_prop
  have hRead : Measurable (fun p : T × V => ⟪A.row n (s p),p.2⟫) :=
    hInner.measurable.comp (((A.row_measurable n).comp hs).prodMk measurable_snd)
  exact ((A.measurable_stageStep n).comp (measurable_fst.prodMk hRead)).prodMk measurable_snd

theorem AdaptiveLinearProgram.measurable_runStage (A : AdaptiveLinearProgram S m) (n : ℕ) :
    Measurable (fun p : S × V => A.runStage p.1 p.2 n) := by
  induction n with
  | zero => exact initialGaussianStage_measurable.comp measurable_fst
  | succ n ih =>
    exact measurable_fst.comp ((A.measurable_stageObserved_public n).comp (ih.prodMk measurable_snd))

theorem AdaptiveLinearProgram.stageObservedLaw_eq_map_runStage (A : AdaptiveLinearProgram S m)
    (ν : Measure S) (n : ℕ) :
    A.stageObservedLaw ν n=(ν.prod (stdGaussian V)).map (fun p : S × V => (A.runStage p.1 p.2 n,p.2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((A.stageObservedLaw ν n).map (A.stageObserved n))=_
    rw [ih]
    let f := fun p : S × V => (A.runStage p.1 p.2 n,p.2)
    have hf : Measurable f := (A.measurable_runStage n).prodMk measurable_snd
    change (((ν.prod (stdGaussian V)).map f).map (A.stageObserved n))=_
    rw [Measure.map_map (A.measurable_stageObserved_public n) hf]
    rfl

end
end DiffusionLower.Revision20261203
