import DiffusionLower.Revision20261203.PreprocessingLabeledOriginalProtocol

/-! Measurable true target and true conditional-output kernels for the
calibrated family. They supply the otherwise nonautomatic measurability
hypotheses for averaging physical TV/Hellinger over retained books. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 500000

open Dense.Revised (κ cloudCount)
variable {m r N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem labeledOriginalPrior_probability {δ u esc : ℝ} (H : LabeledModerateFiniteBounds m r u esc)
    (c : CalibratedLabel m → Euc r) (B : CalibratedDenseBooks m) :
    IsProbabilityMeasure (labeledOriginalPrior δ u c B) := by
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.1 H.positiveL
  let _ : IsProbabilityMeasure (ambientLabeledDensePrior c B (labeledModerateMass u)) :=
    ambientLabeledPrior_probability c (fun i => Dense.Revised.prior (B i) (labeledModerateMass u))
    (fun i => Dense.Revised.isProbabilityMeasure_prior H.positiveM H.positiveClouds _
      H.positiveMass.le (H.massCap.trans (by norm_num)))
  exact (Measure.isProbabilityMeasure_map_iff (physicalPosition_measurable (δ:=δ)).aemeasurable).2 inferInstance

private theorem kernel_from_fixed_measurable_seed {X U Y : Type*}
    [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Y]
    (seed : Measure U) [IsFiniteMeasure seed] (g : X × U → Y) (hg : Measurable g) :
    Measurable (fun p => seed.map (fun z => g (p,z))) := by
  apply Measure.measurable_of_measurable_coe
  intro T hT
  have hy (x : X) : seed.map (fun z => g (x,z)) T=seed (Prod.mk x ⁻¹' (g ⁻¹' T)) :=
    Measure.map_apply (hg.comp measurable_prodMk_left) hT
  simp_rw [hy]
  exact measurable_measure_prodMk_left (hg hT)

theorem labeledPhysicalTarget_measurable {δ u esc : ℝ} (hδ : 0<δ) (H : LabeledModerateFiniteBounds m r u esc)
    (c : CalibratedLabel m → Euc r) :
    Measurable (fun b : CalibratedDenseBooks m => smoothed (labeledOriginalPrior δ u c b) δ) := by
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.1 H.positiveL
  let β := labeledModerateMass u
  let seed := denseTrainingRowSeedLaw (CalibratedLabel m) r m (cloudCount κ m) β
  let _ : IsProbabilityMeasure (labeledTrainingIndexLaw (CalibratedLabel m)) := labeledTrainingIndexLaw_probability
  let a : Dense.Revised.Book m (cloudCount κ m) := fun _ =>
    ⟨0,by simp [Cloud.Revised.publicBall,Metric.mem_closedBall]⟩
  let _ := denseTrainingSeedLaw_probability H.positiveM H.positiveClouds a
    H.positiveMass.le (H.massCap.trans (by norm_num))
  let _ : IsProbabilityMeasure seed := inferInstanceAs (IsProbabilityMeasure
    (((labeledTrainingIndexLaw (CalibratedLabel m)).prod (denseTrainingSeedLaw m (cloudCount κ m) β)).prod
      (stdGaussian (Euc (r+m)))))
  let ty := denseTrainingRowSeed (CalibratedLabel m) r m (cloudCount κ m)
  let g : CalibratedDenseBooks m × ty → Euc (r+m) :=
    fun p => physicalPosition δ (labeledTrainingOutputRow c p.1 1 p.2)
  let row : CalibratedDenseBooks m × ty → Euc (r+m) := fun p => labeledTrainingOutputRow c p.1 1 p.2
  have hRow : Measurable row := labeledTrainingOutputRow_joint_measurable c 1
  have hPos : Measurable (physicalPosition (d:=r+m) δ) := physicalPosition_measurable
  have hg : Measurable g := hPos.comp hRow
  have hEq (b : CalibratedDenseBooks m) : smoothed (labeledOriginalPrior δ u c b) δ =
      seed.map (fun z => g (b,z)) := by
    let f : ty → Euc (r+m) := labeledTrainingOutputRow c b 1
    let e : ty → CalibratedDenseBooks m × ty := fun z => (b,z)
    have he : Measurable e := measurable_const.prodMk measurable_id
    have hf : Measurable f := by
      change Measurable (row ∘ e)
      exact hRow.comp he
    have hs : seed.map f=smoothed (ambientLabeledDensePrior c b β) 1 :=
      actual_labeled_noisy_training_row_law c b H.positiveM H.positiveClouds H.positiveMass.le
        (H.massCap.trans (by norm_num)) 1
    let _ : IsProbabilityMeasure (ambientLabeledDensePrior c b β) :=
      ambientLabeledPrior_probability c (fun i => Dense.Revised.prior (b i) β)
      (fun i => Dense.Revised.isProbabilityMeasure_prior H.positiveM H.positiveClouds _
        H.positiveMass.le (H.massCap.trans (by norm_num)))
    have hNormalize : (smoothed (ambientLabeledDensePrior c b β) 1).map (physicalPosition δ) =
        smoothed (labeledOriginalPrior δ u c b) δ := by
      simpa only [mul_one,labeledOriginalPrior,β] using (native_positive_normalized_feed hδ (ambientLabeledDensePrior c b β)
        (t:=1) (by norm_num))
    rw [← hNormalize,← hs]
    exact Measure.map_map hPos hf
  rw [funext hEq]
  exact kernel_from_fixed_measurable_seed seed g hg

def calibratedOriginalTargetKernel {δ u esc : ℝ} (hδ : 0<δ) (H : LabeledModerateFiniteBounds m r u esc)
    (c : CalibratedLabel m → Euc r) : Kernel (CalibratedDenseHistory m r N Ω) (Euc (r+m)) :=
  ⟨fun p => smoothed (labeledOriginalPrior δ u c p.1) δ,
    (labeledPhysicalTarget_measurable hδ H c).comp measurable_fst⟩

instance calibratedOriginalTargetKernel_markov {δ u esc : ℝ} (hδ : 0<δ)
    (H : LabeledModerateFiniteBounds m r u esc) (c : CalibratedLabel m → Euc r) :
    IsMarkovKernel (calibratedOriginalTargetKernel (N:=N) (Ω:=Ω) hδ H c) := by
  refine ⟨fun p => ?_⟩
  let _ := labeledOriginalPrior_probability (δ:=δ) H c p.1
  exact isProbabilityMeasure_smoothed _ _

variable (A : OriginalPrep (r+m) N Ω S) (F : OriginalFresh (r+m) N S Λ)
  (kind : TrainingKind) (c : CalibratedLabel m → Euc r)

def calibratedOriginalOffCount (δ u esc : ℝ) (p : CalibratedDenseHistory m r N Ω) : ℝ≥0∞ :=
  A.queryCount (labeledOriginalOracle δ u esc c p.1) (labeledOriginalObserve δ kind c p)

def calibratedOriginalFreshArgs (δ u esc : ℝ) (p : CalibratedDenseHistory m r N Ω × Λ) :
    CalibratedDenseBooks m × ((PairData (r+m) N × S) × Λ) :=
  let x := labeledOriginalObserve δ kind c p.1
  (p.1.1,((x.1,A.result (labeledOriginalOracle δ u esc c p.1.1) x),p.2))

def calibratedOriginalFreshCount (δ u esc : ℝ)
    (p : CalibratedDenseHistory m r N Ω × Λ) : ℝ≥0∞ :=
  originalFreshCost A F (labeledOriginalOracle δ u esc c p.1.1)
    (labeledOriginalObserve δ kind c p.1,p.2)

def calibratedOriginalFreshOut (δ u esc : ℝ)
    (p : CalibratedDenseHistory m r N Ω × Λ) : Euc (r+m) :=
  let a := calibratedOriginalFreshArgs A kind c δ u esc p
  F.result (labeledOriginalOracle δ u esc c a.1) a.2

theorem calibratedOriginalOffCount_measurable {δ u esc : ℝ} (hδ : 0<δ)
    (H : LabeledModerateFiniteBounds m r u esc) :
    Measurable (calibratedOriginalOffCount A kind c δ u esc) := by
  let g : CalibratedDenseHistory m r N Ω → CalibratedDenseBooks m × (PairData (r+m) N × Ω) :=
    fun p => (p.1,labeledOriginalObserve δ kind c p)
  let obs : CalibratedDenseHistory m r N Ω → PairData (r+m) N × Ω :=
    fun p => labeledOriginalObserve δ kind c p
  have ho : Measurable obs := labeledOriginalObserve_measurable δ kind c
  have hg : Measurable g := measurable_fst.prodMk ho
  let f : CalibratedDenseBooks m × (PairData (r+m) N × Ω) → ℝ≥0∞ :=
    fun p => A.queryCount (labeledOriginalOracle δ u esc c p.1) p.2
  have hOr : Measurable (fun p : CalibratedDenseBooks m × PositiveQuery (r+m) =>
      labeledOriginalOracle δ u esc c p.1 p.2) := labeledOriginalOracle_joint hδ H c
  have hf : Measurable f := measurable_family_query_count A (labeledOriginalOracle δ u esc c) hOr
  change Measurable (f ∘ g)
  exact hf.comp hg

theorem calibratedOriginalFreshArgs_measurable {δ u esc : ℝ} (hδ : 0<δ)
    (H : LabeledModerateFiniteBounds m r u esc) :
    Measurable (calibratedOriginalFreshArgs (Λ:=Λ) A kind c δ u esc) := by
  have ho := labeledOriginalOracle_joint hδ H c
  let o := labeledOriginalObserve (N:=N) (Ω:=Ω) δ kind c
  have hm : Measurable o := labeledOriginalObserve_measurable δ kind c
  let g : CalibratedDenseHistory m r N Ω → CalibratedDenseBooks m × (PairData (r+m) N × Ω) :=
    fun p => (p.1,o p)
  have hg : Measurable g := measurable_fst.prodMk hm
  let f : CalibratedDenseBooks m × (PairData (r+m) N × Ω) → S :=
    fun p => A.result (labeledOriginalOracle δ u esc c p.1) p.2
  have hf : Measurable f := A.measurable_result ho
  exact (measurable_fst.comp measurable_fst).prodMk
    ((((measurable_fst.comp hm).prodMk (hf.comp hg)).comp measurable_fst).prodMk measurable_snd)

theorem calibratedOriginalFreshCount_measurable {δ u esc : ℝ} (hδ : 0<δ)
    (H : LabeledModerateFiniteBounds m r u esc) :
    Measurable (calibratedOriginalFreshCount A F kind c δ u esc) := by
  let g := calibratedOriginalFreshArgs (Λ:=Λ) A kind c δ u esc
  have hg : Measurable g := calibratedOriginalFreshArgs_measurable A kind c hδ H
  let f : CalibratedDenseBooks m × ((PairData (r+m) N × S) × Λ) → ℝ≥0∞ :=
    fun p => F.queryCount (labeledOriginalOracle δ u esc c p.1) p.2
  have hOr : Measurable (fun p : CalibratedDenseBooks m × PositiveQuery (r+m) =>
      labeledOriginalOracle δ u esc c p.1 p.2) := labeledOriginalOracle_joint hδ H c
  have hf : Measurable f := measurable_family_query_count F (labeledOriginalOracle δ u esc c) hOr
  change Measurable (f ∘ g)
  exact hf.comp hg

theorem calibratedOriginalFreshOut_measurable {δ u esc : ℝ} (hδ : 0<δ)
    (H : LabeledModerateFiniteBounds m r u esc) :
    Measurable (calibratedOriginalFreshOut A F kind c δ u esc) := by
  let g := calibratedOriginalFreshArgs (Λ:=Λ) A kind c δ u esc
  have hg : Measurable g := calibratedOriginalFreshArgs_measurable A kind c hδ H
  let f : CalibratedDenseBooks m × ((PairData (r+m) N × S) × Λ) → Euc (r+m) :=
    fun p => F.result (labeledOriginalOracle δ u esc c p.1) p.2
  have hf : Measurable f := F.measurable_result (labeledOriginalOracle_joint hδ H c)
  change Measurable (f ∘ g)
  exact hf.comp hg

def calibratedOriginalOutputKernel (fresh : Measure Λ) [IsProbabilityMeasure fresh] {δ u esc : ℝ}
    (hδ : 0<δ) (H : LabeledModerateFiniteBounds m r u esc) :
    Kernel (CalibratedDenseHistory m r N Ω) (Euc (r+m)) :=
  ⟨fun p => fresh.map (fun z => calibratedOriginalFreshOut A F kind c δ u esc (p,z)),
    kernel_from_fixed_measurable_seed fresh _ (calibratedOriginalFreshOut_measurable A F kind c hδ H)⟩

instance calibratedOriginalOutputKernel_markov (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    {δ u esc : ℝ} (hδ : 0<δ) (H : LabeledModerateFiniteBounds m r u esc) :
    IsMarkovKernel (calibratedOriginalOutputKernel A F kind c fresh hδ H) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff
    ((calibratedOriginalFreshOut_measurable A F kind c hδ H).comp
      measurable_prodMk_left).aemeasurable).2 inferInstance⟩

end
end DiffusionLower.Revision20261203
