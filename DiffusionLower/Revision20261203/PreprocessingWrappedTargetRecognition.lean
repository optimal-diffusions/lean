import DiffusionLower.Revision20261203.PreprocessingWrappedProspectiveRows
import DiffusionLower.Revision20261203.PreprocessingWrappedBlindRecognition
import DiffusionLower.Revision20261203.PreprocessingLabeledActualRecognition
import DiffusionLower.Revision20261203.PreprocessingLabeledGateTail

/-! Genuine wrapped target hit: separate the local gated label
subprobability from the true periodic payload, after the same physical
Gaussian diffusion. Compare observations only, not a hidden label. -/

open MeasureTheory ProbabilityTheory Set Metric Real
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2400000
variable {r m : ℕ} {I : Type*} [Fintype I] [Nonempty I]

theorem wrapped_split_gated_smoothed_source (center : Euc r) (A : Euc r → ℝ)
    (hA : Measurable A) (hB : ∀ y, A y∈Icc 0 1)
    (cloud base : Measure (Euc m)) [IsProbabilityMeasure cloud] [IsProbabilityMeasure base]
    {t : ℝ} (ht : 0<t) :
    let a := (physicalShiftGaussian 1 center).withDensity (fun x => ENNReal.ofReal (A x/2))
    let b := (physicalShiftGaussian 1 center).withDensity (fun x => ENNReal.ofReal (1-A x/2))
    (smoothed ((wrappedGatedLabelPayload center A cloud base).map (physicalBlockSplit r m).symm) t).map
      (physicalBlockSplit r m) =
      (smoothed a t).prod (smoothed cloud t)+(smoothed b t).prod (smoothed base t) := by
  intro a b
  let e := (physicalBlockSplit r m).toHomeomorph.toMeasurableEquiv
  let V := (wrappedGatedLabelPayload center A cloud base).map e.symm
  let μ := physicalShiftGaussian 1 center
  let _ : IsProbabilityMeasure μ := physicalShiftGaussian_probability (by norm_num) center
  let _ : IsProbabilityMeasure (wrappedGatedLabelPayload center A cloud base) :=
    wrappedGatedLabelPayload_probability center A hA hB cloud base
  let _ : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  have hFin (d : Euc r → ℝ≥0∞) (hd : ∀ y, d y≤1) : IsFiniteMeasure (μ.withDensity d) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    refine (lintegral_mono hd).trans_lt ?_
    simp
  let _ : IsFiniteMeasure a := hFin _ (fun y => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith only [(hB y).2]))
  let _ : IsFiniteMeasure b := hFin _ (fun y => by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith only [(hB y).1]))
  let F := fun u : Euc (r+m) => ENNReal.ofReal (smoothedDensity V t u)
  have hF : Measurable F := ((Dense.PhysicalChannel.measurable_smoothedDensity V).comp
    (by fun_prop : Measurable (fun q : Euc (r+m) => (t,q)))).ennreal_ofReal
  have hF' (q : Euc r × Euc m) :
      F (e.symm q)=wrappedPosHeat a t q.1*wrappedPosHeat cloud t q.2+
        wrappedPosHeat b t q.1*wrappedPosHeat base t q.2 := by
    rw [show F (e.symm q)=wrappedPosHeat V t (e.symm q) from
      Dense.PhysicalChannel.ofReal_smoothedDensity V ht _]
    have H := wrapped_gated_row_smoothed_joint center q.1 q.2 ht A hA cloud base
    have Ha := actual_wrapped_weighted_label_bridge center q.1 ht
      (fun x => ENNReal.ofReal (A x/2)) (hA.div_const 2).ennreal_ofReal
    have Hb := actual_wrapped_weighted_label_bridge center q.1 ht
      (fun x => ENNReal.ofReal (1-A x/2)) ((hA.div_const 2).const_sub 1).ennreal_ofReal
    have hEV : V = Measure.map (physicalBlockSplit r m).symm
        (wrappedGatedLabelPayload center A cloud base) := rfl
    have hEq : e.symm q=(physicalBlockSplit r m).symm (q.1,q.2) := by cases q; rfl
    rw [hEV,hEq,Ha,Hb]
    simpa only [mul_add,mul_assoc] using H
  have hM {d : ℕ} (ν : Measure (Euc d)) [IsFiniteMeasure ν] :
      Measurable (wrappedPosHeat ν t) := by
    have H : wrappedPosHeat ν t = fun z => ENNReal.ofReal (smoothedDensity ν t z) :=
      funext fun z => (Dense.PhysicalChannel.ofReal_smoothedDensity ν ht z).symm
    rw [H]
    exact ((Dense.PhysicalChannel.measurable_smoothedDensity ν).comp
      (by fun_prop : Measurable (fun q : Euc d => (t,q)))).ennreal_ofReal
  have hV : (volume : Measure (Euc (r+m))).map e=volume := (physicalBlockSplit_volume r m).map_eq
  change (smoothed V t).map e=_
  rw [Dense.PhysicalChannel.smoothed_eq_withDensity V ht]
  change ((volume : Measure (Euc (r+m))).withDensity F).map e=_
  rw [SqrtDiffusion.Channel.map_withDensity_equiv _ e F hF,hV]
  rw [show (fun q => F (e.symm q)) =
    (fun q => wrappedPosHeat a t q.1*wrappedPosHeat cloud t q.2+
      wrappedPosHeat b t q.1*wrappedPosHeat base t q.2) from funext hF']
  let u := fun q : Euc r × Euc m => wrappedPosHeat a t q.1*wrappedPosHeat cloud t q.2
  let w := fun q : Euc r × Euc m => wrappedPosHeat b t q.1*wrappedPosHeat base t q.2
  have hu : Measurable u := ((hM a).comp measurable_fst).mul ((hM cloud).comp measurable_snd)
  change volume.withDensity (u+w)=_
  rw [withDensity_add_left hu w]
  unfold u w
  rw [Measure.volume_eq_prod,← prod_withDensity (hM a) (hM cloud),← prod_withDensity (hM b) (hM base)]
  have hSm {d : ℕ} (ν : Measure (Euc d)) [IsFiniteMeasure ν] :
      volume.withDensity (wrappedPosHeat ν t)=smoothed ν t := by
    rw [Dense.PhysicalChannel.smoothed_eq_withDensity ν ht]
    congr 1
    funext z
    exact (Dense.PhysicalChannel.ofReal_smoothedDensity ν ht z).symm
  rw [hSm a,hSm cloud,hSm b,hSm base]

def wrappedUnseenPeriodicTest (c : I → Euc r) (n : I → ℕ)
    (words : (i : I) → Fin (n i) → Fin m → ℝ) (ell R : ℝ) (unexposed : Finset I) :
    Set (Euc (r+m)) :=
  (physicalBlockSplit r m) ⁻¹' labeledFreshRecognition (fun j => {z | isolatedLabel c z j})
    (fun j => periodicPayloadRecognition (wrappedPhaseCloud (words j)) ell R) unexposed

omit [Fintype I] [Nonempty I] in
theorem wrapped_unseen_periodic_blind_from_local
    (c : I → Euc r) (n : I → ℕ) (ell R : ℝ) (J : Finset I)
    (μ : Measure ((i : I) → Fin (n i) → Fin m → ℝ)) {b : ℝ≥0∞}
    (h : ∀ j ∈ J, ∀ x : Euc m, μ {u | x∈periodicPayloadRecognition (wrappedPhaseCloud (u j)) ell R}≤b)
    (q : Euc (r+m)) :
    μ {u | q∈wrappedUnseenPeriodicTest c n u ell R J}≤b := by
  let p := physicalBlockSplit r m q
  let E := {u : (i : I) → Fin (n i) → Fin m → ℝ | q∈wrappedUnseenPeriodicTest c n u ell R J}
  by_cases H : ∃ i ∈ J, isolatedLabel c p.1 i
  · obtain ⟨i,hi,hiso⟩ := H
    have hSub : E ⊆ {u | p.2∈periodicPayloadRecognition (wrappedPhaseCloud (u i)) ell R} := by
      intro u hu
      change p∈labeledFreshRecognition _ _ J at hu
      obtain ⟨j,_,hj,hW⟩ := mem_iUnion₂.1 hu
      exact (isolatedLabel_unique c p.1 hj hiso) ▸ hW
    exact (measure_mono hSub).trans (h i hi p.2)
  · have hE : E=∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro u hu
      change p∈labeledFreshRecognition _ _ J at hu
      obtain ⟨j,hj,hL,_⟩ := mem_iUnion₂.1 hu
      exact H ⟨j,hj,hL⟩
    change μ E≤b
    rw [hE,measure_empty]
    exact zero_le

end
end DiffusionLower.Revision20261203
