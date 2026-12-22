import DiffusionLower.Revision20261203.PreprocessingLabeledActualAdaptive

/-! Measurability of the literal data-dependent test mass, for target
and algorithm output alike. Output randomness is integrated only after
fixing the complete saved state and the original score instance. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2500000

variable {I : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]
variable {r m M : ℕ}

omit [DecidableEq I] in
theorem dense_recognition_mass_joint_measurable (c : I → Euc r) (U : Finset I)
    (hm : 0<m) (hM : 1≤M) {β : ℝ} (hb : 0≤β) (hb' : β≤1) :
    Measurable (fun books : I → Dense.Revised.Book m M =>
      smoothed (ambientLabeledDensePrior c books β) 1 (denseUnseenTest c books U)) := by
  let B := I → Dense.Revised.Book m M
  let S := denseTrainingRowSeed I r m M
  let ν := denseTrainingRowSeedLaw I r m M β
  let _ : IsProbabilityMeasure (labeledTrainingIndexLaw I) := labeledTrainingIndexLaw_probability
  have hNonempty : Nonempty (Dense.Revised.Book m M) := by
    let _ : IsProbabilityMeasure (Dense.Revised.bookLaw m M) := Dense.Revised.isProbabilityMeasure_bookLaw hm M
    exact nonempty_of_isProbabilityMeasure (Dense.Revised.bookLaw m M)
  let _ := denseTrainingSeedLaw_probability hm hM (Classical.choice hNonempty) hb hb'
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (((labeledTrainingIndexLaw I).prod
    (denseTrainingSeedLaw m M β)).prod (stdGaussian (Euc (r+m)))))
  let f : B × S → Euc (r+m) := fun p => labeledTrainingOutputRow c p.1 1 p.2
  have hf : Measurable f := labeledTrainingOutputRow_joint_measurable c 1
  let W : Set (B × Euc (r+m)) := {p | p.2∈denseUnseenTest c p.1 U}
  have hW : MeasurableSet W := denseUnseenTest_joint_measurable c U
  let E : Set (B × S) := {p | f p∈denseUnseenTest c p.1 U}
  have hE : MeasurableSet E := by
    change MeasurableSet ((fun p : B × S => (p.1,f p)) ⁻¹' W)
    exact hW.preimage (measurable_fst.prodMk hf)
  let R : B × S → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hR : Measurable R := measurable_const.indicator hE
  have hEq (books : B) : smoothed (ambientLabeledDensePrior c books β) 1 (denseUnseenTest c books U)
      =∫⁻ seed, R (books,seed) ∂ν := by
    let e : S → Euc (r+m) := fun seed => f (books,seed)
    have he : Measurable e := hf.comp measurable_prodMk_left
    have hV : MeasurableSet (denseUnseenTest c books U) := by
      have hp : Measurable (fun x : Euc (r+m) => (books,x)) :=
        measurable_const.prodMk measurable_id
      change MeasurableSet ((fun x : Euc (r+m) => (books,x)) ⁻¹' W)
      exact hW.preimage hp
    have hL : ν.map e = smoothed (ambientLabeledDensePrior c books β) 1 := by
      exact actual_labeled_noisy_training_row_law c books hm hM hb hb' 1
    rw [← hL]
    rw [Measure.map_apply he hV,← lintegral_indicator_one (he hV)]
    rfl
  simp_rw [hEq]
  exact Measurable.lintegral_prod_right' hR

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] in
theorem dense_test_of_measurable_output_mass {S Λ : Type*} [MeasurableSpace S] [MeasurableSpace Λ]
    (ν : Measure Λ) [IsProbabilityMeasure ν]
    (c : I → Euc r) (X : S → I → Dense.Revised.Book m M) (hX : Measurable X)
    (U : S → Finset I) (hU : ∀ J, MeasurableSet {s | U s=J})
    (f : S × Λ → Euc (r+m)) (hf : Measurable f) :
    Measurable (fun s => (ν.map (fun l => f (s,l))) (denseUnseenTest c (X s) (U s))) := by
  classical
  let B := I → Dense.Revised.Book m M
  let g : S × Λ → B × Euc (r+m) := fun p => (X p.1,f p)
  have hg : Measurable g := (hX.comp measurable_fst).prodMk hf
  let Z : Set (S × Λ) := {p | f p∈denseUnseenTest c (X p.1) (U p.1)}
  have hZ : MeasurableSet Z := by
    let V := fun J : Finset I => {p : B × Euc (r+m) | p.2∈denseUnseenTest c p.1 J}
    have he : Z=⋃ J : Finset I, {p : S × Λ | U p.1=J} ∩ g ⁻¹' V J := by
      ext p
      simp only [Z,g,V,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage]
      exact ⟨fun h => ⟨U p.1,rfl,h⟩,fun ⟨J,h,h'⟩ => h.symm ▸ h'⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro J
    have hV : MeasurableSet (V J) := denseUnseenTest_joint_measurable c J
    exact ((hU J).preimage measurable_fst).inter (hV.preimage hg)
  let F : S × Λ → ℝ≥0∞ := Z.indicator (fun _ => 1)
  have hG : Measurable F := measurable_const.indicator hZ
  have hEq (s : S) : (ν.map (fun l => f (s,l))) (denseUnseenTest c (X s) (U s)) =
      ∫⁻ l, F (s,l) ∂ν := by
    have hϕ : Measurable (fun l => f (s,l)) := hf.comp measurable_prodMk_left
    have hE : MeasurableSet (denseUnseenTest c (X s) (U s)) := by
      let V : Set (B × Euc (r+m)) := {p | p.2∈denseUnseenTest c p.1 (U s)}
      have hV : MeasurableSet V := denseUnseenTest_joint_measurable c _
      change MeasurableSet ((fun x => (X s,x)) ⁻¹' V)
      exact hV.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hϕ hE,← lintegral_indicator_one (hϕ hE)]
    rfl
  simp_rw [hEq]
  exact Measurable.lintegral_prod_right' hG

end
end DiffusionLower.Revision20261203
