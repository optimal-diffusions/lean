import SqrtDiffusion.Probability.RecordedPrefixNaturality
import SqrtDiffusion.Diffusion.PosteriorResampling
import SqrtDiffusion.Diffusion.DyadicMesh
import SqrtDiffusion.Diffusion.BrownianHistoryIndependence

/-! # The actual finite posterior-draw experiment over the full Brownian base

States are computed only at genuine nodes of the original interval. Dummy
kernels after the final used draw do not change any earlier partial trajectory.
This module establishes structural laws, not channel marginals or freshness.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Base" => E × VectorPath a b ι
local notation "History" => RecordedHistory Base E

/-- State k uses exactly the k draws at positive coordinates 1,...,k. -/
def resamplingState (eta delta : ℝ) (times : Fin (N+1) → Icc a b) :
    (k : ℕ) → k≤N → History k → E
  | 0,_,h => (recordedBase 0 h).1
  | k+1,hk,h =>
    Real.exp (-eta*delta) •
        resamplingState eta delta times k (by omega) (frestrictLe₂ (Nat.le_succ k) h) +
      (Real.exp delta-Real.exp (-eta*delta)) •
        (Real.exp (times ⟨k,by omega⟩).val • h ⟨k+1,Finset.mem_Iic.mpr le_rfl⟩) +
      Real.sqrt ((1-(Real.exp (-eta*delta))^2)/delta) •
        ((recordedBase (k+1) h).2 (times ⟨k+1,by omega⟩) -
          (recordedBase (k+1) h).2 (times ⟨k,by omega⟩))

@[simp] theorem resamplingState_zero (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (h : History 0) (hk : 0≤N) :
    resamplingState eta delta times 0 hk h = (recordedBase 0 h).1 := rfl

theorem resamplingState_succ (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (k : ℕ) (hk : k+1≤N) (h : History (k+1)) :
    resamplingState eta delta times (k+1) hk h =
      Real.exp (-eta*delta) • resamplingState eta delta times k (by omega)
        (frestrictLe₂ (Nat.le_succ k) h) +
      (Real.exp delta-Real.exp (-eta*delta)) •
        (Real.exp (times ⟨k,by omega⟩).val • h ⟨k+1,Finset.mem_Iic.mpr le_rfl⟩) +
      Real.sqrt ((1-(Real.exp (-eta*delta))^2)/delta) •
        ((recordedBase (k+1) h).2 (times ⟨k+1,by omega⟩) -
          (recordedBase (k+1) h).2 (times ⟨k,by omega⟩)) := rfl

theorem measurable_resamplingState (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (k : ℕ) (hk : k≤N) : Measurable (resamplingState (ι := ι) eta delta times k hk) := by
  induction k with
  | zero => exact measurable_fst.comp (measurable_recordedBase 0)
  | succ k ih =>
    have hs := (ih (by omega)).comp (measurable_frestrictLe₂ (Nat.le_succ k))
    have hb := (measurable_snd.comp (measurable_recordedBase (H := Base) («E» := E) (k+1)))
    have ht0 := (ContinuousMap.measurable_eval (times ⟨k,by omega⟩)).comp hb
    have ht1 := (ContinuousMap.measurable_eval (times ⟨k+1,by omega⟩)).comp hb
    have hd : Measurable (fun h : History (k+1) => h ⟨k+1,Finset.mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply _
    exact ((hs.const_smul (Real.exp (-eta*delta))).add
      ((hd.const_smul (Real.exp (times ⟨k,by omega⟩).val)).const_smul
        (Real.exp delta-Real.exp (-eta*delta)))).add
      ((ht1.sub ht0).const_smul (Real.sqrt ((1-(Real.exp (-eta*delta))^2)/delta)))

/-- Draw k is sampled after state k and is stored in coordinate k+1. The endpoint
k=N kernel is retained for fixed-cut freshness; N-draw source laws only use k<N. -/
def resamplingStep (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (k : ℕ) : Kernel (History k) E :=
  if hk : k≤N then
    (Channel.posterior prior (times ⟨k,by omega⟩).val).comap
      (resamplingState eta delta times k hk)
      (measurable_resamplingState (ι := ι) eta delta times k hk)
  else Kernel.const _ (Measure.dirac 0)

instance resamplingStep_isMarkov (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (k : ℕ) :
    IsMarkovKernel (resamplingStep prior eta delta times k) := by
  unfold resamplingStep
  split_ifs <;> infer_instance

theorem resamplingStep_apply (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) {k : ℕ} (hk : k≤N) (h : History k) :
    resamplingStep prior eta delta times k h =
      Channel.posterior prior (times ⟨k,by omega⟩).val
        (resamplingState eta delta times k hk h) := by
  simp only [resamplingStep,dite_eq_left hk,Kernel.comap_apply]

def resamplingHistoryLaw (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) (k : ℕ) : Measure (History k) :=
  finiteHistoryLaw (μ.map initialRecorded) (resamplingStep prior eta delta times) k

instance resamplingHistoryLaw_isProbability (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) [IsProbabilityMeasure μ]
    (k : ℕ) : IsProbabilityMeasure (resamplingHistoryLaw prior eta delta times μ k) := by
  unfold resamplingHistoryLaw
  infer_instance

theorem resamplingHistoryLaw_prefix (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) {i k : ℕ} (hik : i≤k) :
    (resamplingHistoryLaw prior eta delta times μ k).map (frestrictLe₂ hik) =
      resamplingHistoryLaw prior eta delta times μ i :=
  finiteHistoryLaw_map_frestrictLe₂ _ _ hik

theorem resamplingHistoryLaw_flat (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) [IsFiniteMeasure μ] (k : ℕ) :
    (resamplingHistoryLaw prior eta delta times μ k).map (recordedFlat k) =
      μ ⊗ₘ recordedDrawKernel (resamplingStep prior eta delta times) k :=
  finiteHistoryLaw_recordedFlat μ _ k

theorem resamplingHistoryLaw_next (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) [IsFiniteMeasure μ] (k : ℕ) :
    (resamplingHistoryLaw prior eta delta times μ (k+1)).map (recordedAppend k).symm =
      resamplingHistoryLaw prior eta delta times μ k ⊗ₘ resamplingStep prior eta delta times k :=
  finiteHistoryLaw_recorded_next μ _ k

theorem integrable_resamplingHistoryLaw_prefix
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) {i k : ℕ} (hik : i≤k)
    (f : History i → Z) (hf : Integrable f (resamplingHistoryLaw prior eta delta times μ i)) :
    Integrable (f ∘ frestrictLe₂ hik) (resamplingHistoryLaw prior eta delta times μ k) ∧
      (∫ h,f (frestrictLe₂ hik h) ∂resamplingHistoryLaw prior eta delta times μ k) =
        ∫ h,f h ∂resamplingHistoryLaw prior eta delta times μ i :=
  integrable_finiteHistoryLaw_prefix μ _ hik f hf

theorem resamplingHistoryLaw_base (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (μ : Measure Base) [IsFiniteMeasure μ] (k : ℕ) :
    (resamplingHistoryLaw prior eta delta times μ k).map (recordedBase k) = μ := by
  have hb := congrArg (Measure.map Prod.fst) (resamplingHistoryLaw_flat prior eta delta times μ k)
  rw [Measure.map_map measurable_fst (recordedFlat k).measurable] at hb
  rw [←Measure.fst,Measure.fst_compProd] at hb
  exact hb

def dyadicResamplingTimes (hab : a≤b) (n : ℕ) : Fin (2^n+1) → Icc a b :=
  fun j => ⟨dyadicMeshPoint a b n j.val,dyadicMeshPoint_mem hab n j.val (by have := j.isLt; omega)⟩

theorem monotone_dyadicResamplingTimes (hab : a≤b) (n : ℕ) :
    Monotone (fun j => (dyadicResamplingTimes hab n j).val) := by
  intro i j hij
  exact monotone_dyadicMeshPoint hab n hij

/-- The source's literal dyadic experiment, with one unchanged original base law. -/
def dyadicResamplingHistoryLaw (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n k : ℕ) :
    Measure (History k) :=
  resamplingHistoryLaw (N := 2^n) prior eta (dyadicMeshWidth a b n)
    (dyadicResamplingTimes hab n)
    ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) k

end SqrtDiffusion.Diffusion
