import SqrtDiffusion.Diffusion.ResamplingInterpolation
import SqrtDiffusion.Diffusion.CellIntegral
import SqrtDiffusion.Diffusion.ForcedReverseIntegral
import SqrtDiffusion.Diffusion.ReverseDriftRegularity
import Mathlib.MeasureTheory.Integral.Prod

/-! # The actual continuous forcing error and its derived equation

Every cell integral is genuine. The error is defined by its literal posterior,
coefficient, Brownian and consistency terms; the forcing equation is proved.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Preorder
open scoped ENNReal BigOperators
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Base" => E × Brownian.VectorPath a b ι
local notation "History" => RecordedHistory Base E
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Only the existing clamped-time extension is used outside the original interval. -/
def resamplingInterpolatedDrift (eta delta : ℝ) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (h : History N) (u : ℝ) : E :=
  reverseDrift prior eta u (forcingExtension hab (resamplingInterpolationPath eta delta hab times h) u)

theorem resamplingInterpolatedDrift_of_mem (eta delta : ℝ) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (h : History N) (u : Icc a b) :
    resamplingInterpolatedDrift prior eta delta hab times h u.val =
      reverseDrift prior eta u.val (resamplingInterpolationPath eta delta hab times h u) := by
  simp only [resamplingInterpolatedDrift,forcingExtension_of_mem hab _ u.2]

theorem continuous_resamplingInterpolatedDrift (hprior : MemLp id 2 prior)
    (eta delta : ℝ) (hab : a ≤ b) (times : Fin (N+1) → Icc a b) (h : History N) :
    Continuous (resamplingInterpolatedDrift prior eta delta hab times h) :=
  (continuous_reverseDrift_joint prior hprior eta).comp
    (continuous_id.prodMk (forcingExtension hab (resamplingInterpolationPath eta delta hab times h)).continuous)

def resamplingCoefficientError (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (i : Fin N) (h : History N) : E :=
  (resamplingRho eta delta-1+eta*delta) • resamplingNodeState eta delta times i.castSucc h+
    (resamplingCoefficient eta delta-(1+eta)*delta) • Channel.posteriorMean prior (times i.castSucc).val
      (resamplingNodeState eta delta times i.castSucc h)

theorem resamplingMeanStep_eq (eta delta : ℝ) (times : Fin (N+1) → Icc a b)
    (i : Fin N) (h : History N) :
    resamplingMeanStep prior eta delta times i h =
      delta • reverseDrift prior eta (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h)+
      resamplingCoefficientError prior eta delta times i h := by
  unfold resamplingMeanStep resamplingCoefficientError reverseDrift
  module

def resamplingForcingErrorValue (eta delta : ℝ) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (h : History N) (t : ℝ) : E :=
  cellInterpolationValue a delta (fun i => resamplingPosteriorStep prior eta delta times i h) t+
    cellInterpolationValue a delta (fun i => resamplingCoefficientError prior eta delta times i h) t+
    (resamplingNoiseCoefficient eta delta-Real.sqrt (2*eta)) •
      (forcingExtension hab (recordedBase N h).2 t-(recordedBase N h).2 ⟨a,le_rfl,hab⟩)+
    ∑ i : Fin N, ∫ u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t,
      reverseDrift prior eta (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h)-
        resamplingInterpolatedDrift prior eta delta hab times h u

/-- Genuine integrability precedes every consistency integral and its algebra. -/
theorem intervalIntegrable_resamplingConsistency (hprior : MemLp id 2 prior)
    (eta delta : ℝ) (hab : a ≤ b) (times : Fin (N+1) → Icc a b)
    (h : History N) (i : Fin N) (l r : ℝ) :
    IntervalIntegrable (fun u => reverseDrift prior eta (times i.castSucc).val
      (resamplingNodeState eta delta times i.castSucc h)-resamplingInterpolatedDrift prior eta delta hab times h u)
      volume l r :=
  (continuous_const.sub (continuous_resamplingInterpolatedDrift prior hprior eta delta hab times h)).intervalIntegrable l r

theorem continuous_resamplingForcingErrorValue (hprior : MemLp id 2 prior)
    (eta delta : ℝ) (hab : a ≤ b) (times : Fin (N+1) → Icc a b) (h : History N) :
    Continuous (resamplingForcingErrorValue prior eta delta hab times h) := by
  have hi : Continuous (fun t => ∑ i : Fin N, ∫ u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t,
      reverseDrift prior eta (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h)-
        resamplingInterpolatedDrift prior eta delta hab times h u) := by
    apply continuous_finsetSum
    intro i _
    exact (intervalIntegral.differentiable_integral_of_continuous
      (continuous_const.sub (continuous_resamplingInterpolatedDrift prior hprior eta delta hab times h))).continuous.comp
        (continuous_cellClamp a delta i)
  exact (((continuous_cellInterpolationValue a delta _).add (continuous_cellInterpolationValue a delta _)).add
    (((forcingExtension hab (recordedBase N h).2).continuous.sub continuous_const).const_smul
      (resamplingNoiseCoefficient eta delta-Real.sqrt (2*eta)))).add hi

def resamplingForcingErrorPath (hprior : MemLp id 2 prior) (eta delta : ℝ) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (h : History N) : Brownian.VectorPath a b ι :=
  ⟨fun t => resamplingForcingErrorValue prior eta delta hab times h t.val,
    (continuous_resamplingForcingErrorValue prior hprior eta delta hab times h).comp continuous_subtype_val⟩

theorem resamplingForcingErrorValue_left {eta delta : ℝ} (hd : 0 < delta) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (h : History N) :
    resamplingForcingErrorValue prior eta delta hab times h a = 0 := by
  have hc (i : Fin N) : cellClamp a delta i a = a+(i.val:ℝ)*delta :=
    cellClamp_of_le i (by have hi : (0:ℝ) ≤ i.val := Nat.cast_nonneg _; nlinarith)
  simp [resamplingForcingErrorValue,cellInterpolationValue,cellWeight_left hd,hc,
    forcingExtension_of_mem hab _ (show a ∈ Icc a b from ⟨le_rfl,hab⟩)]

/-- The literal finite interpolation satisfies the actual drift equation with its proved error. -/
theorem resamplingInterpolationPath_forcing (hprior : MemLp id 2 prior)
    {eta delta : ℝ} (hd : 0 < delta) (hab : a ≤ b) (hN : 0 < N)
    (hcover : b = a+(N:ℝ)*delta) (times : Fin (N+1) → Icc a b)
    (h : History N) (t : Icc a b) :
    resamplingInterpolationPath eta delta hab times h t = (recordedBase N h).1+
      (∫ u in a..t.val, resamplingInterpolatedDrift prior eta delta hab times h u)+
      Real.sqrt (2*eta) • ((recordedBase N h).2 t-(recordedBase N h).2 ⟨a,le_rfl,hab⟩)+
      resamplingForcingErrorValue prior eta delta hab times h t.val := by
  let F : Fin N → E := fun i => reverseDrift prior eta (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h)
  let g := resamplingInterpolatedDrift prior eta delta hab times h
  have hg : Continuous g := continuous_resamplingInterpolatedDrift prior hprior eta delta hab times h
  have ht : t.val ∈ Icc a (a+(N:ℝ)*delta) := by simpa only [← hcover] using t.2
  have hi := sum_cell_deviation_eq (a := a) hd F hg (t := t.val)
  rw [cellIntegralSum_eq hd hN hg ht] at hi
  have hm : cellInterpolationValue a delta (fun i => resamplingMeanStep prior eta delta times i h) t.val =
      (∑ i : Fin N, (delta*cellWeight a delta i t.val) • F i)+
      cellInterpolationValue a delta (fun i => resamplingCoefficientError prior eta delta times i h) t.val := by
    simp only [cellInterpolationValue,resamplingMeanStep_eq,smul_add,smul_smul,Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  rw [resamplingInterpolationPath_centered prior eta delta hab times h t,hm]
  unfold resamplingForcingErrorValue
  rw [forcingExtension_of_mem hab _ t.2]
  change _ = (recordedBase N h).1+(∫ u in a..t.val, g u)+
    Real.sqrt (2*eta) • ((recordedBase N h).2 t-(recordedBase N h).2 ⟨a,le_rfl,hab⟩)+
    (cellInterpolationValue a delta (fun i => resamplingPosteriorStep prior eta delta times i h) t.val+
      cellInterpolationValue a delta (fun i => resamplingCoefficientError prior eta delta times i h) t.val+
      (resamplingNoiseCoefficient eta delta-Real.sqrt (2*eta)) •
        ((recordedBase N h).2 t-(recordedBase N h).2 ⟨a,le_rfl,hab⟩)+
      (∑ i : Fin N, ∫ u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t.val, F i-g u))
  rw [hi]
  module

/-- The full actual drift primitive is genuinely integrable on every finite interval. -/
theorem intervalIntegrable_resamplingInterpolatedDrift (hprior : MemLp id 2 prior)
    (eta delta : ℝ) (hab : a ≤ b) (times : Fin (N+1) → Icc a b) (h : History N) (l r : ℝ) :
    IntervalIntegrable (resamplingInterpolatedDrift prior eta delta hab times h) volume l r :=
  (continuous_resamplingInterpolatedDrift prior hprior eta delta hab times h).intervalIntegrable l r

/-- This instance is derived from the literal error, with the original once-scaled forcing. -/
theorem resamplingInterpolationPath_isForced (hprior : MemLp id 2 prior)
    {eta delta : ℝ} (_heta : 0 ≤ eta) (hd : 0 < delta) (hab : a ≤ b) (hN : 0 < N)
    (hcover : b = a+(N:ℝ)*delta) (times : Fin (N+1) → Icc a b) (h : History N) :
    IsForcedReversePath prior eta hab (recordedBase N h).1
      (Real.sqrt (2*eta) • (recordedBase N h).2+resamplingForcingErrorPath prior hprior eta delta hab times h)
      (resamplingInterpolationPath eta delta hab times h) := by
  intro t
  change _ = (recordedBase N h).1+
    forcingIncrement hab (Real.sqrt (2*eta) • (recordedBase N h).2+
      resamplingForcingErrorPath prior hprior eta delta hab times h) t.val+
    ∫ u in a..t.val, resamplingInterpolatedDrift prior eta delta hab times h u
  rw [forcingIncrement_apply,forcingExtension_of_mem hab _ t.2,
    forcingExtension_of_mem hab _ (show a ∈ Icc a b from ⟨le_rfl,hab⟩)]
  change resamplingInterpolationPath eta delta hab times h t = (recordedBase N h).1+
    (Real.sqrt (2*eta) • (recordedBase N h).2 t+resamplingForcingErrorValue prior eta delta hab times h t.val-
      (Real.sqrt (2*eta) • (recordedBase N h).2 ⟨a,le_rfl,hab⟩+resamplingForcingErrorValue prior eta delta hab times h a))+
    ∫ u in a..t.val, resamplingInterpolatedDrift prior eta delta hab times h u
  rw [resamplingForcingErrorValue_left prior hd hab times h,
    resamplingInterpolationPath_forcing prior hprior hd hab hN hcover times h t]
  module

private theorem measurable_extended_path {Ω : Type*} [MeasurableSpace Ω]
    (hab : a ≤ b) {Z : Ω → Brownian.VectorPath a b ι} (hZ : Measurable Z) :
    Measurable (fun p : Ω × ℝ => forcingExtension hab (Z p.1) p.2) := by
  have he : Continuous (fun p : Brownian.VectorPath a b ι × ℝ => forcingExtension hab p.1 p.2) := by
    change Continuous (fun p : Brownian.VectorPath a b ι × ℝ => p.1 (projIcc a b hab p.2))
    exact continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := hab)).comp continuous_snd))
  exact he.measurable.comp ((hZ.comp measurable_fst).prodMk measurable_snd)

private theorem measurable_drift_along_path {Ω : Type*} [MeasurableSpace Ω]
    (hprior : MemLp id 2 prior) (eta : ℝ) (hab : a ≤ b)
    {Z : Ω → Brownian.VectorPath a b ι} (hZ : Measurable Z) :
    Measurable (fun p : Ω × ℝ => reverseDrift prior eta p.2 (forcingExtension hab (Z p.1) p.2)) := by
  have hz : Measurable (fun p : Ω × ℝ => forcingExtension hab (Z p.1) p.2) :=
    measurable_extended_path (ι := ι) (Ω := Ω) hab hZ
  have hp : Measurable (fun p : Ω × ℝ => (p.2,forcingExtension hab (Z p.1) p.2)) :=
    measurable_snd.prodMk hz
  let f : ℝ × (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι := fun p => reverseDrift prior eta p.1 p.2
  have hf : Measurable f := (continuous_reverseDrift_joint prior hprior eta).measurable
  change Measurable (f ∘ fun p : Ω × ℝ => (p.2,forcingExtension hab (Z p.1) p.2))
  exact hf.comp hp

/-- Joint measurability of the actual extended drift is proved from the actual path map. -/
theorem measurable_resamplingInterpolatedDrift (hprior : MemLp id 2 prior)
    (eta delta : ℝ) (hab : a ≤ b) (times : Fin (N+1) → Icc a b) :
    Measurable (fun p : History N × ℝ => resamplingInterpolatedDrift prior eta delta hab times p.1 p.2) :=
  measurable_drift_along_path prior hprior eta hab (measurable_resamplingInterpolationPath (ι := ι) eta delta hab times)

/-- The genuine path-valued error has measurable norm events, not merely measurable time slices. -/
theorem measurable_resamplingForcingErrorPath (hprior : MemLp id 2 prior)
    {eta delta : ℝ} (hd : 0 < delta) (hab : a ≤ b) (hN : 0 < N)
    (hcover : b = a+(N:ℝ)*delta) (times : Fin (N+1) → Icc a b) :
    Measurable (resamplingForcingErrorPath prior hprior eta delta hab times) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hz := (ContinuousMap.measurable_eval t).comp (measurable_resamplingInterpolationPath (ι := ι) eta delta hab times)
  have hb := measurable_recordedBase (H := Base) («E» := E) N
  have hB := measurable_snd.comp hb
  have hBt := (ContinuousMap.measurable_eval t).comp hB
  have hBa := (ContinuousMap.measurable_eval ⟨a,le_rfl,hab⟩).comp hB
  have hi : Measurable (fun h : History N => ∫ u in a..t.val,
      resamplingInterpolatedDrift prior eta delta hab times h u) := by
    have hs := (measurable_resamplingInterpolatedDrift prior hprior eta delta hab times).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc a t.val))
    simpa only [intervalIntegral.integral_of_le t.2.1] using hs.measurable
  have he (h : History N) : resamplingForcingErrorPath prior hprior eta delta hab times h t =
      resamplingInterpolationPath eta delta hab times h t-(recordedBase N h).1-
        (∫ u in a..t.val, resamplingInterpolatedDrift prior eta delta hab times h u)-
        Real.sqrt (2*eta) • ((recordedBase N h).2 t-(recordedBase N h).2 ⟨a,le_rfl,hab⟩) := by
    rw [resamplingInterpolationPath_forcing prior hprior hd hab hN hcover times h t]
    change resamplingForcingErrorValue prior eta delta hab times h t.val = _
    abel
  simp only [he]
  exact ((hz.sub (measurable_fst.comp hb)).sub hi).sub ((hBt.sub hBa).const_smul (Real.sqrt (2*eta)))

/-- The actual original dyadic analysis experiment discharges all mesh calibration guards. -/
theorem dyadicResamplingInterpolationPath_isForced (hprior : MemLp id 2 prior)
    {eta : ℝ} (heta : 0 ≤ eta) {a b : ℝ} (hab : a < b) (n : ℕ)
    (h : RecordedHistory ((EuclideanSpace ℝ ι) × Brownian.VectorPath a b ι) E (2^n)) :
    IsForcedReversePath prior eta hab.le (recordedBase (2^n) h).1
      (Real.sqrt (2*eta) • (recordedBase (2^n) h).2+
        resamplingForcingErrorPath prior hprior eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h)
      (resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h) := by
  have hw : ((2^n:ℕ):ℝ)*dyadicMeshWidth a b n = b-a := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_dyadicMeshWidth a b n
  have hc : b = a+((2^n:ℕ):ℝ)*dyadicMeshWidth a b n := by linarith
  exact resamplingInterpolationPath_isForced prior hprior heta
    (div_pos (sub_pos.mpr hab) (by positivity)) hab.le (by positivity) hc _ h

@[simp] theorem resamplingForcingErrorPath_left (hprior : MemLp id 2 prior)
    {eta delta : ℝ} (hd : 0 < delta) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (h : History N) :
    resamplingForcingErrorPath prior hprior eta delta hab times h ⟨a,le_rfl,hab⟩ = 0 :=
  resamplingForcingErrorValue_left prior hd hab times h

/-- Actual measurable norm events for the original dyadic analysis experiment. -/
theorem measurable_dyadicResamplingForcingErrorPath (hprior : MemLp id 2 prior)
    (eta : ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    Measurable (resamplingForcingErrorPath prior hprior eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n)) := by
  have hw : ((2^n:ℕ):ℝ)*dyadicMeshWidth a b n = b-a := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_dyadicMeshWidth a b n
  have hc : b = a+((2^n:ℕ):ℝ)*dyadicMeshWidth a b n := by linarith
  exact measurable_resamplingForcingErrorPath prior hprior
    (div_pos (sub_pos.mpr hab) (by positivity)) hab.le (by positivity) hc _

end SqrtDiffusion.Diffusion
