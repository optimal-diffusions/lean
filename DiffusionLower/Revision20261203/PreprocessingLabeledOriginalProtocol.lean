import DiffusionLower.Revision20261203.PreprocessingLabeledCalibratedBoth
import DiffusionLower.Revision20261203.PreprocessingExactFloorOriginalProtocol

/-! The calibrated labeled experiment coupled to the actual observed
iid training data and true conditional fresh output. The latent room of
books and rows is only a device in the lower-bound proof. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 450000

open Dense.Revised (κ cloudCount)
variable {m r N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

abbrev CalibratedDenseBooks (m : ℕ) := DenseBookArray (CalibratedLabel m) m (cloudCount κ m)
abbrev CalibratedDenseSeed (m r N : ℕ) (Ω : Type*) :=
  DenseLatentTraining (CalibratedLabel m) r m (cloudCount κ m) N × Ω
abbrev CalibratedDenseHistory (m r N : ℕ) (Ω : Type*) :=
  CalibratedDenseBooks m × CalibratedDenseSeed m r N Ω

def labeledNormalizedTrainingTime (kind : TrainingKind) : ℝ :=
  match kind with
  | .clean => 0
  | .endpoint => 1

theorem labeledNormalizedTrainingTime_nonneg (kind : TrainingKind) :
    0≤labeledNormalizedTrainingTime kind := by cases kind <;> norm_num [labeledNormalizedTrainingTime]

theorem labeledNormalization_eq_observation {d : ℕ} (kind : TrainingKind)
    (δ : ℝ) (P : Measure (Euc d)) :
    smoothed P (δ*labeledNormalizedTrainingTime kind)=diffusionObservation kind δ P := by
  cases kind
  · rw [labeledNormalizedTrainingTime,mul_zero]
    change smoothed P 0=P
    rw [smoothed]
    simp only [sqrt_zero,zero_smul,add_zero]
    exact measurePreserving_fst.map_eq
  · simp only [labeledNormalizedTrainingTime,mul_one,diffusionObservation]

def labeledOriginalPrior (δ u : ℝ) (c : CalibratedLabel m → Euc r) (B : CalibratedDenseBooks m) :
    Measure (Euc (r+m)) :=
  Cloud.dilate (sqrt δ) (ambientLabeledDensePrior c B (labeledModerateMass u))

def labeledOriginalOracle (δ u esc : ℝ) (c : CalibratedLabel m → Euc r)
    (B : CalibratedDenseBooks m) (q : PositiveQuery (r+m)) : Euc (r+m) :=
  Cloud.dilateField (sqrt δ) (fixedGateDenseRawField c B labeledAbsT (labeledModerateMass u)
    (calibratedModerateK m u esc) (calibratedModerateE m u esc)) q.val.1 q.val.2

def labeledOriginalSeedLaw (u : ℝ) (offline : Measure Ω) :
    Measure (CalibratedDenseSeed m r N Ω) :=
  (Measure.pi (fun _ : Fin N =>
    denseTrainingRowSeedLaw (CalibratedLabel m) r m (cloudCount κ m) (labeledModerateMass u))).prod offline

def labeledOriginalObserve (δ : ℝ) (kind : TrainingKind) (c : CalibratedLabel m → Euc r)
    (p : CalibratedDenseHistory m r N Ω) : PairData (r+m) N × Ω :=
  (physicalDataset δ (actualDenseDataset c (fun _ => labeledNormalizedTrainingTime kind) p.2.1 p.1),p.2.2)

theorem labeledOriginalObserve_measurable (δ : ℝ) (kind : TrainingKind) (c : CalibratedLabel m → Euc r) :
    Measurable (labeledOriginalObserve (N:=N) (Ω:=Ω) δ kind c) := by
  let g : CalibratedDenseHistory m r N Ω →
      CalibratedDenseBooks m × DenseLatentTraining (CalibratedLabel m) r m (cloudCount κ m) N :=
    fun p => (p.1,p.2.1)
  have hg : Measurable g := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hD := actualDenseDataset_joint_measurable (m:=m) (M:=cloudCount κ m) c
    (fun _ : Fin N => labeledNormalizedTrainingTime kind)
  exact ((physicalDataset_measurable.comp hD).comp hg).prodMk (measurable_snd.comp measurable_snd)

theorem labeledOriginalObserve_law {δ u esc : ℝ} (hδ : 0<δ) (H : LabeledModerateFiniteBounds m r u esc)
    (kind : TrainingKind) (offline : Measure Ω) [IsProbabilityMeasure offline]
    (c : CalibratedLabel m → Euc r) (B : CalibratedDenseBooks m) :
    (labeledOriginalSeedLaw (m:=m) (r:=r) (N:=N) u offline).map
      (fun p => labeledOriginalObserve δ kind c (B,p)) =
        originalTrainingLaw kind δ (labeledOriginalPrior δ u c B) offline := by
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.1 H.positiveL
  let L := Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw (CalibratedLabel m)
    r m (cloudCount κ m) (labeledModerateMass u))
  let _ : IsProbabilityMeasure (labeledTrainingIndexLaw (CalibratedLabel m)) := labeledTrainingIndexLaw_probability
  let _ := denseTrainingSeedLaw_probability H.positiveM H.positiveClouds
    (B (Classical.choice ‹Nonempty (CalibratedLabel m)›)) H.positiveMass.le (H.massCap.trans (by norm_num))
  let _ : IsProbabilityMeasure (denseTrainingRowSeedLaw (CalibratedLabel m) r m (cloudCount κ m)
      (labeledModerateMass u)) := inferInstanceAs (IsProbabilityMeasure
        (((labeledTrainingIndexLaw (CalibratedLabel m)).prod
        (denseTrainingSeedLaw m (cloudCount κ m) (labeledModerateMass u))).prod
          (stdGaussian (Euc (r+m)))))
  let _ : IsProbabilityMeasure L := Measure.pi.instIsProbabilityMeasure _
  let time := fun _ : Fin N => labeledNormalizedTrainingTime kind
  let f : DenseLatentTraining (CalibratedLabel m) r m (cloudCount κ m) N → PairData (r+m) N :=
    fun p => physicalDataset δ (actualDenseDataset c time p B)
  let U := DenseLatentTraining (CalibratedLabel m) r m (cloudCount κ m) N
  let g : CalibratedDenseBooks m × U → PairData (r+m) N :=
    fun p => actualDenseDataset c time p.2 p.1
  have hg : Measurable g := actualDenseDataset_joint_measurable c time
  let e : U → CalibratedDenseBooks m × U := fun p => (B,p)
  have he : Measurable e := measurable_const.prodMk measurable_id
  have hp : Measurable (physicalDataset (N:=N) (d:=r+m) δ) := physicalDataset_measurable
  have hf : Measurable f := by
    change Measurable (physicalDataset δ ∘ (g ∘ e))
    exact hp.comp (hg.comp he)
  have hMap : (L.prod offline).map (Prod.map f id)=(L.map f).prod offline := by
    rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]
  have hb : labeledModerateMass u≤1 := H.massCap.trans (by norm_num)
  have hData : L.map f=Measure.pi (fun i => smoothed (labeledOriginalPrior δ u c B) (δ*time i)) :=
    actual_labeled_physical_dataset_law (N:=N) hδ c B time
      (fun _ => labeledNormalizedTrainingTime_nonneg kind) H.positiveM H.positiveClouds
      H.positiveMass.le hb
  have hRows : (fun i : Fin N => smoothed (labeledOriginalPrior δ u c B) (δ*time i)) =
      (fun _ : Fin N => diffusionObservation kind δ (labeledOriginalPrior δ u c B)) :=
    funext (fun _ => labeledNormalization_eq_observation kind δ _)
  change (L.prod offline).map (Prod.map f id)=_
  rw [hMap,hData,hRows]
  rfl

theorem labeledOriginalSeedLaw_probability {u esc : ℝ} (H : LabeledModerateFiniteBounds m r u esc)
    (offline : Measure Ω) [IsProbabilityMeasure offline] :
    IsProbabilityMeasure (labeledOriginalSeedLaw (m:=m) (r:=r) (N:=N) u offline) := by
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.1 H.positiveL
  let _ : IsProbabilityMeasure (labeledTrainingIndexLaw (CalibratedLabel m)) := labeledTrainingIndexLaw_probability
  let a : Dense.Revised.Book m (cloudCount κ m) := fun _ =>
    ⟨0,by simp [Cloud.Revised.publicBall,Metric.mem_closedBall]⟩
  let _ := denseTrainingSeedLaw_probability H.positiveM H.positiveClouds
    a H.positiveMass.le (H.massCap.trans (by norm_num))
  let _ : IsProbabilityMeasure (denseTrainingRowSeedLaw (CalibratedLabel m) r m (cloudCount κ m)
      (labeledModerateMass u)) := inferInstanceAs (IsProbabilityMeasure
        (((labeledTrainingIndexLaw (CalibratedLabel m)).prod
        (denseTrainingSeedLaw m (cloudCount κ m) (labeledModerateMass u))).prod
          (stdGaussian (Euc (r+m)))))
  unfold labeledOriginalSeedLaw
  infer_instance

theorem labeledOriginalOracle_joint {δ u esc : ℝ} (hδ : 0<δ)
    (H : LabeledModerateFiniteBounds m r u esc) (c : CalibratedLabel m → Euc r) :
    Measurable (fun p : CalibratedDenseBooks m × PositiveQuery (r+m) =>
      labeledOriginalOracle δ u esc c p.1 p.2) := by
  let β := labeledModerateMass u
  let K := calibratedModerateK m u esc
  let E := calibratedModerateE m u esc
  let f : CalibratedDenseBooks m → Query (r+m) → Euc (r+m) :=
    denseMaskedBorel Finset.univ c labeledAbsT β K E concreteLabeledSpatialGate
      (concreteLabeledTimeGate labeledAbsT)
  have hF : Measurable (fun p : CalibratedDenseBooks m × Query (r+m) => f p.1 p.2) :=
    denseMaskedBorel_joint H.positiveM H.positiveClouds _ c _ H.positiveMass.le H.massCap _ _ _ _
      concreteLabeledSpatialGate_smooth.continuous.measurable
      (concreteLabeledTimeGate_smooth _).continuous.measurable
  let g := fun p : CalibratedDenseBooks m × PositiveQuery (r+m) => (p.1,(dilationQuery hδ p.2).val)
  have hg : Measurable g := measurable_fst.prodMk
    ((measurable_subtype_coe.comp (dilationQuery_measurable hδ)).comp measurable_snd)
  have he (p : CalibratedDenseBooks m × PositiveQuery (r+m)) :
      labeledOriginalOracle δ u esc c p.1 p.2=(sqrt δ)⁻¹ • f (g p).1 (g p).2 :=
    physical_dense_labeled_score_exact_all_positive c p.1 _ _ _ _ hδ p.2.property p.2.val.2
  rw [funext he]
  exact (measurable_const (a:=(sqrt δ)⁻¹)).smul (hF.comp hg)

end
end DiffusionLower.Revision20261203
