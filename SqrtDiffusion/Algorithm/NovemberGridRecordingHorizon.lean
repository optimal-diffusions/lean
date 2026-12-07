import SqrtDiffusion.Algorithm.NovemberGridRecording

/-! The actual grouped law, not just a deterministic skeleton, hits the
terminal site by the full deterministic fine-grid horizon. -/

open MeasureTheory ProbabilityTheory Finset Preorder

noncomputable section

namespace SqrtDiffusion.NovemberGridPadding

universe u
variable {N J : ℕ} {Z Ω : Type u} [MeasurableSpace Z] [MeasurableSpace Ω]

theorem stateAt_append (i : ℕ) (v : History N J Z Ω i × (Draw J Ω × State N Z)) :
    stateAt (i+1) (recordedAppend i v) = v.2.2 := by
  exact congrArg Prod.snd (recordedAppend_last i v)

theorem paddedCompletion_site_ae (E : Kernel (Input N J Z Ω) Z) [IsMarkovKernel E]
    (p : Input N J Z Ω) :
    ∀ᵐ y ∂paddedCompletion E p, y.1 = destination p := by
  have hs : MeasurableSet {y : State N Z | y.1 = destination p} :=
    (MeasurableSet.singleton (destination p)).preimage measurable_fst
  rw [paddedCompletion_apply, ae_map_iff measurable_prodMk_left.aemeasurable hs]
  exact Filter.Eventually.of_forall fun _ ↦ rfl

variable (selector : Kernel (State N Z) (Level J))
    (predictor : Kernel (State N Z × Level J) Ω) (dummy : Draw J Ω)
    [IsMarkovKernel selector] [IsMarkovKernel predictor]
    (E : Kernel (Input N J Z Ω) Z) [IsMarkovKernel E]
    (μ : Measure (State N Z)) [IsProbabilityMeasure μ]

/-- No full-support assumption is imposed on the selector. Its total
extension progresses even on off-source draws; every admissible source
draw has the unclamped destination by `nextSite_admissible`. -/
theorem sharedRecordingLaw_site_ge_ae (i : ℕ) :
    ∀ᵐ h ∂sharedRecordingLaw μ (liftedRecording selector predictor dummy)
        (liftedCompletion E) i, min N i ≤ (stateAt i h).1.val := by
  induction i with
  | zero => simp
  | succ i ih =>
    let S := liftedRecording selector predictor dummy
    let C := liftedCompletion E
    let P := sharedRecordingLaw μ S C i
    let Q := sharedRecordingLaw μ S C (i+1)
    let f : State N Z → Prop := fun y ↦ min N (i+1) ≤ y.1.val
    have hf : MeasurableSet {y : State N Z | f y} :=
      (MeasurableSet.of_discrete : MeasurableSet {s : Site N | min N (i+1) ≤ s.val}).preimage
        measurable_fst
    let g : History N J Z Ω i × (Draw J Ω × State N Z) → Prop := fun v ↦ f v.2.2
    have hg : MeasurableSet {v | g v} :=
      hf.preimage (measurable_snd.comp measurable_snd)
    have hraw : ∀ᵐ v ∂(P ⊗ₘ (S i ⊗ₖ C i)), g v := by
      refine Measure.ae_compProd_of_ae_ae hg ?_
      filter_upwards [ih] with h hh
      apply Kernel.ae_compProd_of_ae_ae (hf.preimage measurable_snd)
      refine Filter.Eventually.of_forall fun a ↦ ?_
      have hr : ∀ᵐ y ∂C i (h,a), y.1 = destination (liftedInput i (h,a)) :=
        paddedCompletion_site_ae E (liftedInput i (h,a))
      filter_upwards [hr] with y hy
      change min N (i+1) ≤ y.1.val
      rw [hy]
      have hstep := progress_site (stateAt i h).1 a.1
      change min N (i+1) ≤ (nextSite (stateAt i h).1 a.1).val
      omega
    have hmap : ∀ᵐ v ∂Q.map (recordedAppend i).symm, g v := by
      unfold Q sharedRecordingLaw
      rw [finiteHistoryLaw_recorded_next]
      exact hraw
    have hh := (ae_map_iff (recordedAppend i).symm.measurable.aemeasurable hg).1 hmap
    change ∀ᵐ h ∂Q, f (stateAt (i+1) h)
    filter_upwards [hh] with h hh
    change f (((recordedAppend i).symm h).2.2) at hh
    rw [← stateAt_append i ((recordedAppend i).symm h),
      MeasurableEquiv.apply_symm_apply] at hh
    exact hh

/-- The physical terminal site is reached almost surely at each horizon at
least the number of finest intervals. This is not the smaller visit cap. -/
theorem sharedRecordingLaw_terminal_ae {i : ℕ} (hi : N ≤ i) :
    ∀ᵐ h ∂sharedRecordingLaw μ (liftedRecording selector predictor dummy)
        (liftedCompletion E) i, (stateAt i h).1 = terminal N := by
  filter_upwards [sharedRecordingLaw_site_ge_ae selector predictor dummy E μ i] with h hh
  apply Fin.ext
  simp only [min_eq_left hi] at hh
  have hlt := (stateAt i h).1.isLt
  change (stateAt i h).1.val = N
  omega

end SqrtDiffusion.NovemberGridPadding
