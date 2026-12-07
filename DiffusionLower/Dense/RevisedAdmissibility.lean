import DiffusionLower.Dense.RevisedOracleAgreement
import DiffusionLower.Cloud.RevisedDilation

/-!
# Exact physical input and oracle of Proposition 4.4

The revised raw book stays in ambient dimension d. Both prior and fixed
oracle are dilated by sqrt(delta). Every positive query remains available,
with no accuracy condition below delta.
-/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.Dense.Revised
noncomputable section

variable {d M : ℕ} {δ esc β K A₀ : ℝ}

def rawReferenceField (d : ℕ) : Field d := fun t x =>
  if 0 < t then exactScore (Cloud.Revised.reference d) t x else 0

theorem measurable_rawReferenceField (hd : 0 < d) :
    Measurable (rawReferenceField d).onQueries := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have hmeas : Measurable (fun q : Query d =>
      if 0 < q.1 then q.1⁻¹ • (referenceMean d q.1 q.2-q.2) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_fst.inv.smul ((measurable_referenceMean hd).sub measurable_snd)) measurable_const
  convert hmeas using 1
  funext q
  by_cases h : 0 < q.1
  · simp only [Field.onQueries, rawReferenceField, ite_eq_left h]
    exact PhysicalChannel.exactScore_eq _
      (Cloud.Revised.memLp_reference (show 1 ≤ d from hd)) h _
  · simp [Field.onQueries, rawReferenceField, h]

theorem raw_score_budget {C : Book d M} (hd : 0 < d) (hM : 1 ≤ M)
    (hβ : 0 < β) (hβ' : β ≤ 1/2) (hK : 1 ≤ K) (hA₀ : 0 < A₀)
    (hscore : 2*budget d A₀ β K ≤ esc^2) {t : ℝ} (ht : 1 ≤ t) :
    ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal
        (‖oracle C β K (budget d A₀ β K) t x - exactScore (prior C β) t x‖^2)
        ∂smoothed (prior C β) t) ≤ ENNReal.ofReal (esc^2) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have htp : 0 < t := zero_lt_one.trans_le ht
  have hE : 0 < budget d A₀ β K := by unfold budget; positivity
  rw [Cloud.Revised.normalized_lintegral_error_eq _ _ htp.le
    (integrable_oracle_error hd hM C hβ.le hβ' hK0 htp _)]
  exact ENNReal.ofReal_le_ofReal ((oracle_energy_le hd hM C hβ.le hβ' hK0 ht hE).trans hscore)

def referenceInput (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Input d (d:ℝ) δ esc := by
  let ν := Cloud.Revised.reference d
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  refine ⟨Cloud.dilate (Real.sqrt δ) ν, Cloud.dilateField (Real.sqrt δ) (rawReferenceField d),
    Cloud.Revised.admissiblePrior_dilation (show 1 ≤ d from hd) hδ hδ' ν
      (Cloud.Revised.ae_norm_reference_le d), ?_⟩
  apply Cloud.Revised.admissibleField_dilation hδ ν _ (measurable_rawReferenceField hd)
  intro t ht
  have hp : 0 < t := zero_lt_one.trans_le ht
  simp [rawReferenceField, hp,ν]

def denseInput (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hK : 1 ≤ K) (hA₀ : 0 < A₀) (hscore : 2*budget d A₀ β K ≤ esc^2) :
    Input d (d:ℝ) δ esc := by
  let ν := prior C β
  let s := oracle C β K (budget d A₀ β K)
  let _ := isProbabilityMeasure_prior hd hM C hβ.le (hβ'.trans (by norm_num))
  refine ⟨Cloud.dilate (Real.sqrt δ) ν, Cloud.dilateField (Real.sqrt δ) s,
    Cloud.Revised.admissiblePrior_dilation (show 1 ≤ d from hd) hδ hδ' ν
      (ae_norm_prior_le C β), ?_⟩
  have hs : Measurable s.onQueries := (measurable_oracle hd hM hβ.le hβ' K
    (budget d A₀ β K)).comp (measurable_const.prodMk measurable_id)
  exact Cloud.Revised.admissibleField_dilation hδ ν s hs (fun _ ht =>
    raw_score_budget hd hM hβ hβ' hK hA₀ hscore ht)

def rawQuery (δ : ℝ) (q : PositiveQuery d) : Query d :=
  (q.val.1/δ, Cloud.Revised.undilate δ q.val.2)

theorem measurable_rawQuery (δ : ℝ) :
    Measurable (rawQuery δ : PositiveQuery d → Query d) := by
  unfold rawQuery Cloud.Revised.undilate
  fun_prop

def physicalReveal (δ : ℝ) (C : Book d M) (β K A₀ : ℝ) : Set (PositiveQuery d) :=
  (rawQuery δ) ⁻¹' revealingSet C β K (budget d A₀ β K)

set_option maxHeartbeats 700000 in
theorem measurableSet_joint_physicalReveal (hd : 0 < d) (δ β K A₀ : ℝ) :
    MeasurableSet {p : Book d M × PositiveQuery d | p.2 ∈ physicalReveal δ p.1 β K A₀} := by
  have hp : Measurable (Prod.snd : Book d M × PositiveQuery d → PositiveQuery d) :=
    measurable_snd
  have hf : Measurable (Prod.fst : Book d M × PositiveQuery d → Book d M) :=
    measurable_fst
  let F : Book d M × PositiveQuery d → Book d M × Query d := fun p =>
    (p.1,rawQuery δ p.2)
  have hF : Measurable F := hf.prodMk ((measurable_rawQuery δ).comp hp)
  let G : Set (Book d M × Query d) := {p | p.2 ∈ revealingSet p.1 β K (budget d A₀ β K)}
  have hG : MeasurableSet G := measurableSet_joint_revealingSet (M:=M) hd β K (budget d A₀ β K)
  change MeasurableSet (F ⁻¹' G)
  exact hG.preimage hF

theorem denseInput_positiveOracle_agree (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hK : 1 ≤ K) (hA₀ : 0 < A₀) (hscore : 2*budget d A₀ β K ≤ esc^2)
    (q : PositiveQuery d) (hq : q ∉ physicalReveal δ C β K A₀) :
    (denseInput hd hM C hδ hδ' hβ hβ' hK hA₀ hscore).positiveOracle q =
      (referenceInput (esc:=esc) hd hδ hδ').positiveOracle q := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hE : 0 < budget d A₀ β K := by unfold budget; positivity
  have hT : 0 < q.val.1/δ := div_pos q.property hδ
  have h := oracle_eq_reference_of_not_mem hd hM C hβ.le hβ' hK0 hE hT
    (Cloud.Revised.undilate δ q.val.2) hq
  change Cloud.dilateField (Real.sqrt δ) (oracle C β K (budget d A₀ β K)) q.val.1 q.val.2 =
    Cloud.dilateField (Real.sqrt δ) (rawReferenceField d) q.val.1 q.val.2
  rw [Cloud.dilateField, Cloud.dilateField, Real.sq_sqrt hδ.le, rawReferenceField, ite_eq_left hT]
  rw [Cloud.Revised.undilate] at h
  rw [h]

theorem denseInput_measurable_positiveOracle (hd : 0 < d) (hM : 1 ≤ M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hK : 1 ≤ K) (hA₀ : 0 < A₀) (hscore : 2*budget d A₀ β K ≤ esc^2) :
    Measurable (fun p : Book d M × PositiveQuery d =>
      (denseInput hd hM p.1 hδ hδ' hβ hβ' hK hA₀ hscore).positiveOracle p.2) := by
  have hp : Measurable (Prod.snd : Book d M × PositiveQuery d → PositiveQuery d) :=
    measurable_snd
  have hf : Measurable (Prod.fst : Book d M × PositiveQuery d → Book d M) :=
    measurable_fst
  have h := (measurable_oracle hd hM hβ.le hβ' K (budget d A₀ β K)).comp
    (hf.prodMk ((measurable_rawQuery δ).comp hp))
  change Measurable (fun p : Book d M × PositiveQuery d =>
    Cloud.dilateField (Real.sqrt δ) (oracle p.1 β K (budget d A₀ β K)) p.2.val.1 p.2.val.2)
  simp only [Cloud.dilateField, Real.sq_sqrt hδ.le]
  have hc : Measurable (fun _ : Book d M × PositiveQuery d => (Real.sqrt δ)⁻¹) :=
    measurable_const
  exact hc.smul h

end
end DiffusionLower.Dense.Revised
