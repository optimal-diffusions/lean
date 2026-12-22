import Lean.Meta.Tactic.Generalize
import Lean.Meta.Tactic.Cases
import DiffusionLower.Revision20261203.PreprocessingAmbientCommonMixture
import DiffusionLower.Revision20261203.AmbientInputPair
import DiffusionLower.Revision20261203.PreprocessingCommonSeededRisk

/-! The common score pair in the tiny-tolerance case is exactly the
already-certified ambient pair, with its original physical padding.
Clean or noised observations are mixtures of two common laws, so
reused data carry no more private information than the mixing weights. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2450000

theorem map_commonTrainingMixture {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) (p : ℝ) (f : X → Y) (hf : Measurable f) :
    (commonTrainingMixture P Q p).map f=commonTrainingMixture (P.map f) (Q.map f) p := by
  unfold commonTrainingMixture
  rw [Measure.map_add _ _ hf,Measure.map_smul _ hf.aemeasurable,Measure.map_smul _ hf.aemeasurable]

open Lean Meta Elab Tactic in
elab "peelAmbientProof" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let t ← goal.getType
    let some eq := t.eq? | throwError "not an equality"
    let some node := eq.2.1.find? (fun e => e.isAppOfArity ``And.rec 5) |
      throwError "no ambient And.rec on left"
    let arg := node.getAppArgs[4]!
    if arg.isFVar then
      let g ← goal.cases arg.fvarId!
      replaceMainGoal (g.toList.map (·.mvarId))
    else
      let (xs,newGoal) ← goal.generalize #[{expr:=arg}]
      let g ← newGoal.cases xs[0]!
      replaceMainGoal (g.toList.map (·.mvarId))

theorem ambient_checked_pair_original_training_mixtures {d : ℕ} {δ esc β h : ℝ}
    (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (hβ0 : 0<β) (hβ : β≤exp (-64)) (hβ1 : β≤1/4)
    (hh : 0≤h) (hh1 : h≤1)
    (hErr : 5*h^2*(β/log (sqrt (d/(2*β))/(4*sqrt δ*log (1/β))))≤esc^2)
    (kind : TrainingKind) :
    let W := ambient_manuscript_input_pair hd hδ hδ1 hβ0 hβ hβ1 hh hh1 hErr
    ∃ A B : Measure (Euc d), IsProbabilityMeasure A ∧ IsProbabilityMeasure B ∧
      diffusionObservation kind δ W.P.prior = commonTrainingMixture A B β ∧
      diffusionObservation kind δ W.Q.prior = commonTrainingMixture A B ((1+h)*β) := by
  intro W
  let s := sqrt δ/32
  let r := 4*sqrt δ*log (1/β)
  let R := sqrt (d/(2*β))
  let b := β/log (R/r)
  let i := Fin.castLE hd 0
  let e : Euc d := EuclideanSpace.single i 1
  let f := compactLineMap e 1
  have hf : Measurable f := by unfold f compactLineMap; fun_prop
  have hs : 0<s := by unfold s; positivity
  obtain ⟨_,_,hr,hrR,_,_,_,hb,hMass,_⟩ :=
    ambient_parameters_calibrated (show (1:ℝ)≤d by exact_mod_cast hd) hδ hδ1 hβ0 hβ
  let latentA := commonAmbientLogisticConvolution s (Measure.dirac 0)
  let latentB := commonAmbientLogisticConvolution s (normalizedCommonAmbientTail r R b β)
  let A := latentA.map f
  let B := latentB.map f
  let _ := normalizedCommonAmbientTail_probability hr hrR.le hb.le hβ0 hMass
  let _ : IsProbabilityMeasure latentA := commonAmbientLogisticConvolution_probability s hs _
  let _ : IsProbabilityMeasure latentB := commonAmbientLogisticConvolution_probability s hs _
  let _ : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hPB : W.P.prior=(ambientTruePrior s r R b β 0).map f := by
    rw [← compact_model_padding_eq hd (ambientTruePrior s r R b β 0) 1]
    unfold W ambient_manuscript_input_pair
    dsimp only
    repeat' first
    | rfl
    | peelAmbientProof
      dsimp only
  have hQB : W.Q.prior=(ambientTruePrior s r R b β h).map f := by
    rw [← compact_model_padding_eq hd (ambientTruePrior s r R b β h) 1]
    unfold W ambient_manuscript_input_pair
    dsimp only
    repeat' first
    | rfl
    | peelAmbientProof
      dsimp only
  have hP : W.P.prior=commonTrainingMixture A B β := by
    rw [hPB,ambientTruePrior_common_training_mixture hs hr hrR.le hb.le hβ0 hMass (by norm_num),
      map_commonTrainingMixture _ _ _ f hf,add_zero,one_mul]
  have hQ : W.Q.prior=commonTrainingMixture A B ((1+h)*β) := by
    rw [hQB,ambientTruePrior_common_training_mixture hs hr hrR.le hb.le hβ0 hMass (by linarith),
      map_commonTrainingMixture _ _ _ f hf]
  refine ⟨diffusionObservation kind δ A,diffusionObservation kind δ B,
    inferInstance,inferInstance,?_,?_⟩
  · rw [hP,commonTrainingMixture_observe]
  · rw [hQ,commonTrainingMixture_observe]

end
end DiffusionLower.Revision20261203
