import SqrtDiffusion.Diffusion.ResamplingHistory
import SqrtDiffusion.Diffusion.ResamplingCoefficients
import SqrtDiffusion.Diffusion.CellInterpolation
import SqrtDiffusion.Probability.FiniteOrthogonalMaximum

/-! # The literal continuous interpolation of the finite resampling experiment

All identities hold on the genuine full record, for arbitrary continuous base
paths. In particular the original value B(a) is subtracted before any law is used.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Preorder
open scoped ENNReal BigOperators
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Base" => E × Brownian.VectorPath a b ι
local notation "History" => RecordedHistory Base E

def resamplingNodeState (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (i : Fin (N+1)) (h : History N) : E :=
  resamplingState eta delta times i.val (by have := i.isLt; omega)
    (frestrictLe₂ (by have := i.isLt; omega) h)

@[simp] theorem resamplingNodeState_zero (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (h : History N) : resamplingNodeState eta delta times 0 h = (recordedBase N h).1 := rfl

theorem measurable_resamplingNodeState (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (i : Fin (N+1)) : Measurable (resamplingNodeState (ι := ι) eta delta times i) :=
  (measurable_resamplingState eta delta times i.val (by have := i.isLt; omega)).comp
    (measurable_frestrictLe₂ (by have := i.isLt; omega))

theorem resamplingNodeState_succ (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (i : Fin N) (h : History N) :
    resamplingNodeState eta delta times i.succ h =
      Real.exp (-eta*delta) • resamplingNodeState eta delta times i.castSucc h+
      (Real.exp delta-Real.exp (-eta*delta)) • (Real.exp (times i.castSucc).val • recordedDraws N h i)+
      Real.sqrt ((1-(Real.exp (-eta*delta))^2)/delta) •
        ((recordedBase N h).2 (times i.succ)-(recordedBase N h).2 (times i.castSucc)) := rfl

/-- The actual non-Brownian increment, centered in the proved decomposition below. -/
def resamplingDataStep (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (i : Fin N) (h : History N) : E :=
  (resamplingRho eta delta-1) • resamplingNodeState eta delta times i.castSucc h+
    resamplingCoefficient eta delta • (Real.exp (times i.castSucc).val • recordedDraws N h i)

def resamplingInterpolationPath (eta delta : ℝ) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (h : History N) : Brownian.VectorPath a b ι :=
  ContinuousMap.const _ (recordedBase N h).1+
    cellInterpolationPath a delta (fun i => resamplingDataStep eta delta times i h) a b+
    resamplingNoiseCoefficient eta delta •
      ((recordedBase N h).2-ContinuousMap.const _ ((recordedBase N h).2 ⟨a,le_rfl,hab⟩))

theorem measurable_resamplingDataStep (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (i : Fin N) : Measurable (resamplingDataStep (ι := ι) eta delta times i) := by
  have hd : Measurable (fun h : History N => recordedDraws N h i) := measurable_pi_apply _
  exact ((measurable_resamplingNodeState eta delta times i.castSucc).const_smul (resamplingRho eta delta-1)).add
    ((hd.const_smul (Real.exp (times i.castSucc).val)).const_smul (resamplingCoefficient eta delta))

theorem measurable_resamplingInterpolationPath (eta delta : ℝ) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) : Measurable (resamplingInterpolationPath (ι := ι) eta delta hab times) := by
  have hb := measurable_recordedBase (H := Base) («E» := E) N
  have hp := measurable_snd.comp hb
  have h0 := measurable_fst.comp hb
  have hc : Measurable (fun h : History N => ContinuousMap.const (Icc a b) (recordedBase N h).1) :=
    (ContinuousMap.continuous_const').measurable.comp h0
  have ha := (ContinuousMap.measurable_eval ⟨a,le_rfl,hab⟩).comp hp
  have hca : Measurable (fun h : History N => ContinuousMap.const (Icc a b) ((recordedBase N h).2 ⟨a,le_rfl,hab⟩)) :=
    (ContinuousMap.continuous_const').measurable.comp ha
  have harray : Measurable (fun h : History N => fun i => resamplingDataStep eta delta times i h) :=
    Measurable.of_eval (fun i => measurable_resamplingDataStep eta delta times i)
  exact (hc.add ((continuous_cellInterpolationPath a delta a b).measurable.comp harray)).add
    ((hp.sub hca).const_smul (resamplingNoiseCoefficient eta delta))

/-- Pointwise centered decomposition has exactly one exp(time) on the posterior draw. -/
theorem resamplingDataStep_centered (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (i : Fin N) (h : History N) :
    resamplingDataStep eta delta times i h =
      (resamplingRho eta delta-1) • resamplingNodeState eta delta times i.castSucc h+
      resamplingCoefficient eta delta • Channel.posteriorMean prior (times i.castSucc).val
        (resamplingNodeState eta delta times i.castSucc h)+
      resamplingCoefficient eta delta • (Real.exp (times i.castSucc).val • recordedDraws N h i-
        Channel.posteriorMean prior (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h)) := by
  unfold resamplingDataStep
  module

/-- Actual conditional mean increment, before the centered posterior draw. -/
def resamplingMeanStep (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (i : Fin N) (h : History N) : E :=
  (resamplingRho eta delta-1) • resamplingNodeState eta delta times i.castSucc h+
    resamplingCoefficient eta delta • Channel.posteriorMean prior (times i.castSucc).val
      (resamplingNodeState eta delta times i.castSucc h)

/-- Centered posterior increment with precisely the original signal scaling. -/
def resamplingPosteriorStep (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (times : Fin (N+1) → Icc a b) (i : Fin N) (h : History N) : E :=
  resamplingCoefficient eta delta • (Real.exp (times i.castSucc).val • recordedDraws N h i-
    Channel.posteriorMean prior (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h))

/-- The literal path is exactly the centered formula used by the analysis. -/
theorem resamplingInterpolationPath_centered (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (hab : a ≤ b) (times : Fin (N+1) → Icc a b) (h : History N) (t : Icc a b) :
    resamplingInterpolationPath eta delta hab times h t = (recordedBase N h).1+
      cellInterpolationValue a delta (fun i => resamplingMeanStep prior eta delta times i h) t.val+
      cellInterpolationValue a delta (fun i => resamplingPosteriorStep prior eta delta times i h) t.val+
      resamplingNoiseCoefficient eta delta • ((recordedBase N h).2 t-(recordedBase N h).2 ⟨a,le_rfl,hab⟩) := by
  have he (i : Fin N) : resamplingDataStep eta delta times i h =
      resamplingMeanStep prior eta delta times i h+resamplingPosteriorStep prior eta delta times i h :=
    resamplingDataStep_centered prior eta delta times i h
  have hs : cellInterpolationValue a delta (fun i => resamplingDataStep eta delta times i h) t.val =
      cellInterpolationValue a delta (fun i => resamplingMeanStep prior eta delta times i h) t.val+
      cellInterpolationValue a delta (fun i => resamplingPosteriorStep prior eta delta times i h) t.val := by
    simp only [cellInterpolationValue,he,smul_add,Finset.sum_add_distrib]
  change (recordedBase N h).1+cellInterpolationValue a delta (fun i => resamplingDataStep eta delta times i h) t.val+_ = _
  rw [hs]
  abel

/-- The deterministic partial-sum and generic probability partial-sum are literally the same. -/
theorem cellPartialSum_eq_finitePartialSum {Ω : Type*} [MeasurableSpace Ω]
    (U : Fin N → Ω → E) (i : Fin (N+1)) (ω : Ω) :
    cellPartialSum (fun j => U j ω) i = finitePartialSum U i ω := rfl

/-- Every literal prefix state satisfies the original recurrence on the full record. -/
theorem resamplingNodeState_increment (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (i : Fin N) (h : History N) :
    resamplingNodeState eta delta times i.succ h = resamplingNodeState eta delta times i.castSucc h+
      resamplingDataStep eta delta times i h+resamplingNoiseCoefficient eta delta •
        ((recordedBase N h).2 (times i.succ)-(recordedBase N h).2 (times i.castSucc)) := by
  rw [resamplingNodeState_succ]
  have he : Real.sqrt ((1-(Real.exp (-eta*delta))^2)/delta) = resamplingNoiseCoefficient eta delta := by
    rw [resamplingNoiseCoefficient,← resamplingRho_sq]
    rfl
  rw [he]
  unfold resamplingDataStep resamplingCoefficient resamplingRho
  module

private theorem resamplingDataStep_partialSum {eta delta : ℝ} (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (htimes : ∀ i, (times i).val = a+(i.val:ℝ)*delta)
    (h : History N) (k : Fin (N+1)) :
    cellPartialSum (fun i => resamplingDataStep eta delta times i h) k =
      resamplingNodeState eta delta times k h-(recordedBase N h).1-
      resamplingNoiseCoefficient eta delta • ((recordedBase N h).2 (times k)-(recordedBase N h).2 ⟨a,le_rfl,hab⟩) := by
  induction k using Fin.induction with
  | zero =>
    have ht : times 0 = ⟨a,le_rfl,hab⟩ := Subtype.ext (by simpa using htimes 0)
    simp [ht]
  | succ i ih =>
    rw [cellPartialSum_succ,ih,resamplingNodeState_increment]
    module

/-- Exact node agreement, including the terminal node, before any law is invoked. -/
theorem resamplingInterpolationPath_node {eta delta : ℝ} (hd : 0 < delta) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (htimes : ∀ i, (times i).val = a+(i.val:ℝ)*delta)
    (h : History N) (k : Fin (N+1)) :
    resamplingInterpolationPath eta delta hab times h (times k) = resamplingNodeState eta delta times k h := by
  change (recordedBase N h).1+
    cellInterpolationValue a delta (fun i => resamplingDataStep eta delta times i h) (times k).val+
    resamplingNoiseCoefficient eta delta •
      ((recordedBase N h).2 (times k)-(recordedBase N h).2 ⟨a,le_rfl,hab⟩) = _
  rw [htimes k,cellInterpolationValue_node hd,resamplingDataStep_partialSum hab times htimes]
  module

/-- The raw continuous base need not start at zero. -/
theorem resamplingInterpolationPath_left {eta delta : ℝ} (hd : 0 < delta) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (h : History N) :
    resamplingInterpolationPath eta delta hab times h ⟨a,le_rfl,hab⟩ = (recordedBase N h).1 := by
  simp [resamplingInterpolationPath,cellInterpolationPath,cellInterpolationValue,cellWeight_left hd]

/-- The original finite-interval dyadic analysis nodes satisfy the required uniform geometry. -/
theorem resamplingInterpolationPath_dyadic_node {eta : ℝ} {a b : ℝ} (hab : a < b)
    (n : ℕ) (h : RecordedHistory (EuclideanSpace ℝ ι × Brownian.VectorPath a b ι) E (2^n))
    (k : Fin (2^n+1)) :
    resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h
      (dyadicResamplingTimes hab.le n k) =
      resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) k h := by
  apply resamplingInterpolationPath_node (div_pos (sub_pos.mpr hab) (by positivity))
  intro i
  change dyadicMeshPoint a b n i.val = a+(i.val:ℝ)*dyadicMeshWidth a b n
  unfold dyadicMeshPoint dyadicMeshWidth
  ring

end SqrtDiffusion.Diffusion
