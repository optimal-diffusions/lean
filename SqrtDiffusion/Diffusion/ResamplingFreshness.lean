import SqrtDiffusion.Diffusion.ResamplingHistory

/-! # Actual fixed-cut freshness after finitely many posterior draws

The shorter experiment retains the original step and every original node.
Its endpoint posterior draw is available without a state beyond the cut.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Base" => E × VectorPath a b ι

/-- Original nodes restricted to a cut; no new mesh is introduced. -/
def resamplingCutTimes (times : Fin (N+1) → Icc a b)
    (hmono : Monotone (fun j => (times j).val)) (i : Fin (N+1)) :
    Fin (i.val+1) → Icc a (times i).val := fun j =>
  ⟨(times ⟨j.val,by have := j.isLt; have := i.isLt; omega⟩).val,
    (times ⟨j.val,by have := j.isLt; have := i.isLt; omega⟩).2.1,
    hmono (show (⟨j.val,by have := j.isLt; have := i.isLt; omega⟩ : Fin (N+1)) ≤ i from by
      change j.val ≤ i.val
      have := j.isLt
      omega)⟩

def resamplingBasePast (c : Icc a b) (p : Base) : E × VectorPath a c.val ι :=
  (p.1,vectorPast c.2.2 p.2)

def resamplingBaseFuture (c : Icc a b) (p : Base) : VectorPath c.val b ι :=
  vectorFuture c.2.1 c.2.2 p.2

theorem measurable_resamplingBasePast (c : Icc a b) :
    Measurable (resamplingBasePast (ι := ι) c) :=
  measurable_fst.prodMk ((measurable_vectorPast c.2.2).comp measurable_snd)

theorem measurable_resamplingBaseFuture (c : Icc a b) :
    Measurable (resamplingBaseFuture (ι := ι) c) :=
  (measurable_vectorFuture c.2.1 c.2.2).comp measurable_snd

/-- Pointwise equality for all input paths, including raw nonzero initial values. -/
theorem resamplingState_cut (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (hmono : Monotone (fun j => (times j).val)) (i : Fin (N+1))
    {k : ℕ} (hk : k ≤ i.val) (h : RecordedHistory Base E k) :
    resamplingState eta delta (resamplingCutTimes times hmono i) k hk
      (recordedMap (resamplingBasePast (times i)) k h) =
      resamplingState eta delta times k (by have := i.isLt; omega) h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [resamplingState]
    rw [←recordedMap_restrict,ih (by omega)]
    rfl

/-- Kernel equality is derived from actual state restriction, only where it is used. -/
theorem resamplingStep_cut (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (hmono : Monotone (fun j => (times j).val)) (i : Fin (N+1))
    {k : ℕ} (hk : k ≤ i.val) :
    resamplingStep prior eta delta times k =
      (resamplingStep prior eta delta (resamplingCutTimes times hmono i) k).comap
        (recordedMap (resamplingBasePast (times i)) k)
        (measurable_recordedMap (measurable_resamplingBasePast (times i)) k) := by
  ext1 h
  simp only [Kernel.comap_apply]
  rw [resamplingStep_apply prior eta delta times (by have := i.isLt; omega),
    resamplingStep_apply prior eta delta (resamplingCutTimes times hmono i) hk,
    resamplingState_cut eta delta times hmono i hk h]
  rfl

/-- Includes the endpoint draw at the cut, without using any later path value. -/
theorem resamplingDrawKernel_cut (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (hmono : Monotone (fun j => (times j).val)) (i : Fin (N+1))
    (k : ℕ) (hk : k ≤ i.val+1) :
    recordedDrawKernel (resamplingStep prior eta delta times) k =
      (recordedDrawKernel (resamplingStep prior eta delta (resamplingCutTimes times hmono i)) k).comap
        (resamplingBasePast (times i)) (measurable_resamplingBasePast (times i)) := by
  apply recordedDrawKernel_naturality
  intro j hj
  exact resamplingStep_cut prior eta delta times hmono i (by omega)

/-- Literal joint history/future law, not merely preservation of the full base marginal. -/
theorem resamplingHistory_future_factorization (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (hab : a≤b) (times : Fin (N+1) → Icc a b)
    (hmono : Monotone (fun j => (times j).val)) (i : Fin (N+1))
    (k : ℕ) (hk : k ≤ i.val+1) :
    (resamplingHistoryLaw prior eta delta times
      ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) k).map
      (fun h => ((resamplingBasePast (times i) (recordedBase k h),recordedDraws k h),
        resamplingBaseFuture (times i) (recordedBase k h))) =
      ((resamplingHistoryLaw prior eta delta (resamplingCutTimes times hmono i)
        ((Channel.outputLaw prior a).prod (vectorPathLaw (times i).2.1 ι)) k).map
          (recordedFlat k)).prod (vectorPathLaw (times i).2.2 ι) := by
  let μ := (Channel.outputLaw prior a).prod (vectorPathLaw hab ι)
  let ν := (Channel.outputLaw prior a).prod (vectorPathLaw (times i).2.1 ι)
  let κ := recordedDrawKernel
    (resamplingStep prior eta delta (resamplingCutTimes times hmono i)) k
  have hcut := brownianHistory_factorization hab (Channel.outputLaw prior a) (ι := ι) (times i)
  have hm : Measurable (fun p : Base × (Fin k → E) =>
      ((resamplingBasePast (times i) p.1,p.2),resamplingBaseFuture (times i) p.1)) :=
    (((measurable_resamplingBasePast (times i)).comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_resamplingBaseFuture (times i)).comp measurable_fst)
  calc
    _ = (μ ⊗ₘ recordedDrawKernel (resamplingStep prior eta delta times) k).map
        (fun p => ((resamplingBasePast (times i) p.1,p.2),resamplingBaseFuture (times i) p.1)) := by
      rw [←resamplingHistoryLaw_flat prior eta delta times μ k,
        Measure.map_map hm (recordedFlat k).measurable]
      rfl
    _ = (ν ⊗ₘ κ).prod (vectorPathLaw (times i).2.2 ι) := by
      rw [resamplingDrawKernel_cut prior eta delta times hmono i k hk]
      exact compProd_prefix_future_factorization μ ν (vectorPathLaw (times i).2.2 ι)
        (resamplingBasePast (times i)) (resamplingBaseFuture (times i))
        (measurable_resamplingBasePast (times i)) (measurable_resamplingBaseFuture (times i)) κ hcut
    _ = _ := by rw [resamplingHistoryLaw_flat]

/-- Original dyadic freshness derives monotonicity from its literal mesh. -/
theorem dyadicResamplingHistory_future_factorization
    (prior : Measure E) [IsProbabilityMeasure prior] (eta : ℝ) (hab : a≤b)
    (n : ℕ) (i : Fin (2^n+1)) (k : ℕ) (hk : k ≤ i.val+1) :
    (dyadicResamplingHistoryLaw prior eta hab n k).map
      (fun h => ((resamplingBasePast (dyadicResamplingTimes hab n i) (recordedBase k h),recordedDraws k h),
        resamplingBaseFuture (dyadicResamplingTimes hab n i) (recordedBase k h))) =
      ((resamplingHistoryLaw prior eta (dyadicMeshWidth a b n)
        (resamplingCutTimes (dyadicResamplingTimes hab n) (monotone_dyadicResamplingTimes hab n) i)
        ((Channel.outputLaw prior a).prod (vectorPathLaw (dyadicResamplingTimes hab n i).2.1 ι)) k).map
          (recordedFlat k)).prod (vectorPathLaw (dyadicResamplingTimes hab n i).2.2 ι) :=
  resamplingHistory_future_factorization prior eta (dyadicMeshWidth a b n) hab
    (dyadicResamplingTimes hab n) (monotone_dyadicResamplingTimes hab n) i k hk

end SqrtDiffusion.Diffusion
