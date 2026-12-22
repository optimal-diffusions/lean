import DiffusionLower.Revision20261203.PreprocessingLabeledAllVariance
import DiffusionLower.Revision20261203.PreprocessingLabeledCalibration
import DiffusionLower.Revision20261203.PreprocessingLabeledJointSmooth
import DiffusionLower.Cloud.RevisedDilation
import DiffusionLower.Cloud.RevisedPointwiseDilation

/-! A literal admissible original ambient-space input in the
preprocessing construction. All-variance marginal error, the exact
moment, positive-query Borel semantics, and physical dilation are paid. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2600000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

def fixedGateDenseRawField (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (T β K E : ℝ) : Field (r+m) :=
  fun t y => actualLabeledDenseBorel books c T β K E concreteLabeledSpatialGate
    (concreteLabeledTimeGate T) (t,y)

omit [Nonempty I] in
theorem fixedGateDenseRawField_smooth (hm : 0<m) (hM : 1≤M) (c : I → Euc r)
    (books : I → Dense.Revised.Book m M) {T β : ℝ} (hT : 0<T)
    (hb : 0≤β) (hb' : β≤1/2) (K E : ℝ) :
    IsSmoothField (r+m) (fixedGateDenseRawField c books T β K E) := by
  have H := actual_labeled_dense_smooth hm hM books c hT hb hb' K E concreteLabeledSpatialGate
    (concreteLabeledTimeGate T) concreteLabeledSpatialGate_smooth (concreteLabeledTimeGate_smooth T)
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  have hq0 : 0<q.1 := hq
  refine ((H q hq).contDiffAt ((isOpen_positiveTime (r+m)).mem_nhds hq)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime (r+m)).mem_nhds hq0] with p hp
  exact actualLabeledDenseBorel_eq_at hm books c T β K E concreteLabeledSpatialGate
    (concreteLabeledTimeGate T) hp p.2

omit [Nonempty I] in
theorem actual_labeled_dense_full_radius (c : I → Euc r)
    (books : I → Dense.Revised.Book m M) (hm : 0<m) (hM : 1≤M)
    {β : ℝ} (hb : 0≤β) (hb' : β≤1)
    (hc : ∀ i, ‖c i‖≤Real.sqrt r/2) :
    ∀ᵐ x ∂ambientLabeledDensePrior c books β, ‖x‖≤Real.sqrt ((r+m:ℕ):ℝ) := by
  let ν := fun i => Dense.Revised.prior (books i) β
  have hν (i : I) : IsProbabilityMeasure (ν i) :=
    Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb hb'
  have hA := ambientLabeledPrior_norm_support c ν hν (by positivity :
    0≤Real.sqrt (r:ℝ)/2) (Real.sqrt_nonneg m) hc (fun i => Dense.Revised.ae_norm_prior_le (books i) β)
  exact hA.mono (fun x H => H.trans (Real.sqrt_le_sqrt (by
    rw [div_pow,Real.sq_sqrt (by positivity : 0≤(r:ℝ)),Real.sq_sqrt (by positivity : 0≤(m:ℝ)),
      Nat.cast_add]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) r])))

def actual_labeled_marginal_input (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (hm : 0<m) (hM : 1≤M) {δ esc T β K E a : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (hb : 0≤β) (hb' : β≤1/2) (hT : 0<T)
    (ha : 0<a) (hK : 0<K) (hE : 0<E)
    (hc : ∀ i, ‖c i‖≤Real.sqrt r/2) (hD : ∀ i j, ‖c i-c j‖≤Real.sqrt r)
    (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hSmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T))≤1/4)
    {H : ℝ≥0∞} (hH : H≠⊤) (hKeep : ∀ i, denseBookHighEnergy T β (books i)≤H)
    (hRisk : max (labeledEarlyUniformError m (Fintype.card I) a (Real.sqrt r) T E)
      (2*(ENNReal.ofReal ((Real.sqrt r)^2/(2*T))*H+2*H)) ≤ ENNReal.ofReal (esc^2)) :
    Input (r+m) (r+m) δ esc := by
  let ν := ambientLabeledDensePrior c books β
  let s := fixedGateDenseRawField c books T β K E
  have hβ : β≤1 := by linarith
  let _ : IsProbabilityMeasure ν := ambientLabeledPrior_probability c
    (fun i => Dense.Revised.prior (books i) β)
    (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb hβ)
  have hd : 1≤r+m := by omega
  refine ⟨Cloud.dilate (Real.sqrt δ) ν,Cloud.dilateField (Real.sqrt δ) s,
    (by simpa only [Nat.cast_add] using (Cloud.Revised.admissiblePrior_dilation hd hδ hδ1 ν
      (actual_labeled_dense_full_radius c books hm hM hb hβ hc))),?_⟩
  apply Cloud.Revised.admissibleField_dilation hδ ν s
    (actualLabeledDenseBorel_measurable hm hM books c T hb hb' K E _ _
      concreteLabeledSpatialGate_smooth.continuous.measurable
      (concreteLabeledTimeGate_smooth T).continuous.measurable)
  intro t ht
  have ht0 : 0<t := by linarith
  have hh (y : Euc (r+m)) : s t y =
      actualLabeledDenseField books c T β K E concreteLabeledSpatialGate (concreteLabeledTimeGate T) t y :=
    actualLabeledDenseBorel_eq_at hm books c T β K E concreteLabeledSpatialGate
      (concreteLabeledTimeGate T) ht0 y
  simp_rw [hh]
  exact (actual_labeled_all_variance_score_bound hm hM books c hb hb' hK hE hT ha
    (Real.sqrt_nonneg r) (by positivity) hc hD hSep hSmall concreteLabeledSpatialGate
    (concreteLabeledTimeGate T) concreteLabeledSpatialGate_smooth.continuous.measurable
    (concreteLabeledTimeGate_smooth T).continuous.measurable (fun _ => concreteLabeledSpatialGate_zero)
    (fun _ => concreteLabeledSpatialGate_one) concreteLabeledSpatialGate_unit
    (concreteLabeledTimeGate_unit T) (fun _ => concreteLabeledTimeGate_one hT)
    (fun _ => concreteLabeledTimeGate_zero hT) hH hKeep ht).trans hRisk

end
end DiffusionLower.Revision20261203
