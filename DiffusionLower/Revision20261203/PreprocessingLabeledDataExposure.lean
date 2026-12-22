import DiffusionLower.Revision20261203.PreprocessingLabeledTrainingData
import DiffusionLower.Revision20261203.PreprocessingLabeledJointBorel

/-! Specialization of adaptive exposure stability to the literal
training rows and literal labeled dense score. The full saved state,
not just the labels or the score-query count, is matched. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1400000

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]
variable {r m M N : ℕ}

abbrev denseTrainingRowSeed (I : Type*) (r m M : ℕ) :=
  (I × denseTrainingSeed m M) × Euc (r+m)

def denseTrainingRowSeedLaw (I : Type*) [Fintype I] [MeasurableSpace I]
    (r m M : ℕ) (β : ℝ) : Measure (denseTrainingRowSeed I r m M) :=
  ((labeledTrainingIndexLaw I).prod (denseTrainingSeedLaw m M β)).prod (stdGaussian (Euc (r+m)))

omit [Nonempty I] in
theorem labeledTrainingOutputRow_joint_measurable (c : I → Euc r) (t : ℝ) :
    Measurable (fun p : (I → Dense.Revised.Book m M) × denseTrainingRowSeed I r m M =>
      labeledTrainingOutputRow c p.1 t p.2) := by
  let S := (I → Dense.Revised.Book m M) × denseTrainingRowSeed I r m M
  let F : S → (I → Dense.Revised.Book m M) × (I × denseTrainingSeed m M) := fun p => (p.1,p.2.1)
  have hF : Measurable F := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let g := fun p : (I → Dense.Revised.Book m M) × (I × denseTrainingSeed m M) =>
    labeledPhysicalTrainingRow c p.1 p.2
  have hg : Measurable g := labeledPhysicalTrainingRow_joint_measurable c
  let z : S → Euc (r+m) := fun p => p.2.2
  have hz : Measurable z := measurable_snd.comp measurable_snd
  let U : S → Euc (r+m) := fun p => Real.sqrt t • z p
  have hU : Measurable U := (measurable_const (a:=Real.sqrt t)).smul hz
  change Measurable (fun x : S => g (F x)+U x)
  exact (hg.comp hF).add hU

def actualDenseDataset (c : I → Euc r) (t : Fin N → ℝ)
    (latent : Fin N → denseTrainingRowSeed I r m M) (books : I → Dense.Revised.Book m M) :
    Fin N → Euc (r+m) := fun i => labeledTrainingOutputRow c books (t i) (latent i)

omit [Nonempty I] in
theorem actualDenseDataset_measurable_books (c : I → Euc r) (t : Fin N → ℝ)
    (latent : Fin N → denseTrainingRowSeed I r m M) :
    Measurable (actualDenseDataset c t latent) := by
  apply Measurable.of_eval
  intro i
  let H : (I → Dense.Revised.Book m M) → (I → Dense.Revised.Book m M) × denseTrainingRowSeed I r m M :=
    fun C => (C,latent i)
  have hH : Measurable H := measurable_id.prodMk measurable_const
  let g := fun p : (I → Dense.Revised.Book m M) × denseTrainingRowSeed I r m M =>
    labeledTrainingOutputRow c p.1 (t i) p.2
  have hg : Measurable g := labeledTrainingOutputRow_joint_measurable c (t i)
  change Measurable (g ∘ H)
  exact hg.comp hH

theorem actualDenseDataset_law (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (t : Fin N → ℝ) (hm : 0<m) (hM : 1≤M) {β : ℝ} (hb : 0≤β) (hb' : β≤1) :
    (Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw I r m M β)).map
      (fun latent => actualDenseDataset c t latent books) =
    Measure.pi (fun i => smoothed (ambientLabeledDensePrior c books β) (t i)) := by
  let S := denseTrainingRowSeedLaw I r m M β
  let _ : IsProbabilityMeasure (labeledTrainingIndexLaw I) := labeledTrainingIndexLaw_probability
  let _ := denseTrainingSeedLaw_probability hm hM (books (Classical.choice ‹Nonempty I›)) hb hb'
  let _ : IsProbabilityMeasure S := inferInstanceAs (IsProbabilityMeasure (((labeledTrainingIndexLaw I).prod
    (denseTrainingSeedLaw m M β)).prod (stdGaussian (Euc (r+m)))))
  let f := fun i : Fin N => labeledTrainingOutputRow c books (t i)
  have hf (i : Fin N) : Measurable (f i) := by
    let H : denseTrainingRowSeed I r m M → (I → Dense.Revised.Book m M) × denseTrainingRowSeed I r m M :=
      fun p => (books,p)
    have hH : Measurable H := measurable_const.prodMk measurable_id
    let g := fun p : (I → Dense.Revised.Book m M) × denseTrainingRowSeed I r m M =>
      labeledTrainingOutputRow c p.1 (t i) p.2
    have hg : Measurable g := labeledTrainingOutputRow_joint_measurable c (t i)
    change Measurable (g ∘ H)
    exact hg.comp hH
  let μ := fun _ : Fin N => S
  have hL (i : Fin N) : (μ i).map (f i) = smoothed (ambientLabeledDensePrior c books β) (t i) :=
    actual_labeled_noisy_training_row_law c books hm hM hb hb' (t i)
  let _ (i : Fin N) : IsProbabilityMeasure ((μ i).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).2 (inferInstanceAs (IsProbabilityMeasure S))
  have H := Measure.pi_map_pi (μ:=μ) (f:=f) (fun i => (hf i).aemeasurable)
  simp_rw [hL] at H
  exact H

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I] in
theorem actualDenseDataset_stable (c : I → Euc r) (t : Fin N → ℝ)
    (latent : Fin N → denseTrainingRowSeed I r m M) (X Y : I → Dense.Revised.Book m M)
    (h : ∀ i, Y (latent i).1.1=X (latent i).1.1) :
    actualDenseDataset c t latent Y=actualDenseDataset c t latent X := by
  funext i
  exact labeledTrainingRow_one_label c X Y (t i) (latent i) (h i)

variable [DecidableEq I]

omit [Nonempty I] in
theorem actualDenseOffline_replenishes {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    (A : Algorithm ((Fin N → Euc (r+m)) × Ω) (Query (r+m)) (Euc (r+m)) O)
    (c : I → Euc r) (t : Fin N → ℝ) (latent : Fin N → denseTrainingRowSeed I r m M)
    (ω : Ω) (hm : 0<m) (hM : 1≤M) (T : ℝ) {β : ℝ} (hb : 0≤β) (hb' : β≤1/2)
    (K E : ℝ) (ψ ζ : ℝ → ℝ) (hψ : Measurable ψ) (hζ : Measurable ζ) (hψ0 : ∀ w≤1/2, ψ w=0)
    (τ : Measure (Dense.Revised.Book m M)) [IsProbabilityMeasure τ] :
    let P := Measure.pi fun _ : I => τ
    let F := denseMaskedBorel Finset.univ c T β K E ψ ζ
    let pick := fun q : Query (r+m) => denseLabelSelected c T (physicalBlockSplit r m q.2).1
    let j := fun i => (latent i).1.1
    let data := actualDenseDataset c t latent
    let exposed := fun x => exposedThroughOffline A j ω (data x) (F x) pick
    let save := fun x => (data x,A.result (F x) (data x,ω))
    (P.prod P).map (fun z => (save z.1,z.1)) =
      (P.prod P).map (fun z => (save z.1,keepExposed (exposed z.1) z.1 z.2)) := by
  intro P F pick j data exposed save
  exact actualOffline_unexposed_replenishment A j ω data F pick
    (actualDenseDataset_measurable_books c t latent)
    (denseMaskedBorel_joint hm hM Finset.univ c T hb hb' K E ψ ζ hψ hζ)
    (denseMaskedBorel_pick_fiber c T) (actualDenseDataset_stable c t latent)
    (fun X Y q h => denseMaskedBorel_live_one_read Finset.univ c T β K E ψ ζ hψ0 Y X q h)
    (fun _ : I => τ)

end
end DiffusionLower.Revision20261203
