import DiffusionLower.SquareRoot.RevisedSmooth
import DiffusionLower.SquareRoot.RevisedPointwise
import DiffusionLower.SquareRoot.RevisedFamily
import DiffusionLower.SquareRoot.RevisedLipschitz
import DiffusionLower.Cloud.RevisedPointwiseDilation

/-! Actual source inputs, fixed by a book, with simultaneous pointwise and smooth promises. -/
noncomputable section

open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal ContDiff

namespace DiffusionLower.SquareRoot.Revised

abbrev strongClass (m : ℕ) (δ esc C : ℝ) : Set (Input m m δ esc) :=
  revisedPointwiseClass m m δ esc ∩ revisedBothScoresClass m m δ esc C

variable {m : ℕ} {δ esc κ w : ℝ}

private def pointwiseInput (hm : 1 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 ≤ esc) (ν : Measure (Euc m)) [IsProbabilityMeasure ν] (s : Field m)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt m)
    (hMeas : Measurable s.onQueries)
    (hPoint : ∀ t, 1 ≤ t → ∀ x, Real.sqrt t * ‖s t x-exactScore ν t x‖ ≤ esc) :
    Input m m δ esc where
  prior := DiffusionLower.Cloud.dilate (Real.sqrt δ) ν
  field := DiffusionLower.Cloud.dilateField (Real.sqrt δ) s
  prior_ok := DiffusionLower.Cloud.Revised.admissiblePrior_dilation hm hδ hδ1 ν hν
  field_ok := DiffusionLower.Cloud.Revised.admissibleField_dilation hδ ν s hMeas
    (DiffusionLower.Cloud.Revised.raw_scoreRisk_of_pointwise ν s he hPoint)

private theorem raw_reference_pointwise (hm : 1 ≤ m) (he : 0 ≤ esc) :
    ∀ t, 1 ≤ t → ∀ x, Real.sqrt t * ‖referenceField m t x -
      exactScore (DiffusionLower.Cloud.Revised.reference m) t x‖ ≤ esc := by
  intro t ht x
  rw [referenceField_eq hm (by linarith : 0 < t), sub_self, norm_zero, mul_zero]
  exact he

def referenceInput (hm : 1 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) :
    Input m m δ esc :=
  let _ := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  pointwiseInput hm hδ hδ1 he (DiffusionLower.Cloud.Revised.reference m) (referenceField m)
    (DiffusionLower.Cloud.Revised.ae_norm_reference_le m)
    (measurable_referenceField hm) (raw_reference_pointwise hm he)

theorem referenceInput_prior (hm : 1 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) :
    (referenceInput hm hδ hδ1 he).prior =
      DiffusionLower.Cloud.dilate (Real.sqrt δ) (DiffusionLower.Cloud.Revised.reference m) := rfl

def hiddenInput (hm : 1 ≤ m) (hw : 0 ≤ w) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < esc)
    (h : Hidden m κ w) : Input m m δ esc :=
  let _ := isProbabilityMeasure_hiddenPrior hw hm h
  let hn := SquareRoot.cloudSize_pos hw h.1
  pointwiseInput hm hδ hδ1 he.le (hiddenPrior h) (hiddenOracle h esc)
    (ae_norm_mixturePrior_le h.2)
    ((measurable_oracle hm _ esc).comp (measurable_const.prodMk measurable_id))
    (fun _ ht => raw_oracle_pointwise hm hn h.2 ht he)

theorem hiddenInput_prior (hm : 1 ≤ m) (hw : 0 ≤ w) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 < esc) (h : Hidden m κ w) :
    (hiddenInput hm hw hδ hδ1 he h).prior = DiffusionLower.Cloud.dilate
      (Real.sqrt δ) (hiddenPrior h) := rfl

private theorem physical_exact_modulus (hδ : 0 < δ) (ν : Measure (Euc m)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt m)
    (t : ℝ) (ht : 0 < t) (x y : Euc m) :
    ‖exactScore (DiffusionLower.Cloud.dilate (Real.sqrt δ) ν) t x-
      exactScore (DiffusionLower.Cloud.dilate (Real.sqrt δ) ν) t y‖ ≤
      (t⁻¹+δ*(4*(m:ℝ))/t^2)*‖x-y‖ := by
  have hraw (u : ℝ) (hu : 0 < u) (z v : Euc m) :
      ‖exactScore ν u z-exactScore ν u v‖ ≤ (u⁻¹+4*(m:ℝ)/u^2)*‖z-v‖ := by
    have hh := norm_sub_exactPhysicalScore_le ν (Real.sqrt_nonneg _) hu hν z v
    rwa [Real.sq_sqrt (Nat.cast_nonneg m)] at hh
  simpa only [DiffusionLower.Cloud.dilateField, DiffusionLower.Cloud.exactScore_dilate
    (Real.sqrt_pos.2 hδ) ht] using
      DiffusionLower.Cloud.Revised.spatial_dilate hδ (exactScore ν) hraw ht x y

private theorem bound_field {C b : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ) (hb : 0 ≤ b)
    (hCb : 1+b ≤ C*(m:ℝ)) (s : Field m)
    (h : ∀ t, 0 < t → ∀ x y, ‖s t x-s t y‖ ≤ (t⁻¹+δ*b/t^2)*‖x-y‖) :
    SpatialLipschitzOn δ (C*m/δ) s := by
  have _ := hm
  intro t ht x y
  have hh := DiffusionLower.Cloud.Revised.spatial_uniform_of_variance hδ hb s h t ht x y
  exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCb hδ.le) (norm_nonneg _))

theorem referenceInput_strongClass (hm : 1 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 ≤ esc) {C : ℝ} (hC : 5 ≤ C) :
    referenceInput hm hδ hδ1 he ∈ strongClass m δ esc C := by
  let ν := DiffusionLower.Cloud.Revised.reference m
  let _ := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  have hν := DiffusionLower.Cloud.Revised.ae_norm_reference_le m
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hbound : 1+4*(m:ℝ) ≤ C*m := by
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (sub_nonneg.mpr hC)]
  have hPhysical (t : ℝ) (ht : 0 < t) (x y : Euc m) :=
    physical_exact_modulus hδ ν hν t ht x y
  have hreference (t : ℝ) (ht : 0 < t) (x : Euc m) :
      DiffusionLower.Cloud.dilateField (Real.sqrt δ) (referenceField m) t x =
        exactScore (DiffusionLower.Cloud.dilate (Real.sqrt δ) ν) t x := by
    rw [DiffusionLower.Cloud.dilateField,DiffusionLower.Cloud.exactScore_dilate
      (Real.sqrt_pos.2 hδ) ht,referenceField_eq hm (by positivity)]
  refine ⟨?_,⟨⟨?_,?_⟩,?_⟩⟩
  · intro t ht x
    exact DiffusionLower.Cloud.Revised.pointwise_dilate hδ ν (referenceField m)
      (raw_reference_pointwise hm he) ht x
  · apply DiffusionLower.Cloud.Revised.smooth_dilate hδ
    intro q hq
    exact (contDiffAt_referenceField hm hq).contDiffWithinAt
  · apply bound_field hm hδ (b := 4*(m:ℝ)) (by positivity) hbound
    intro t ht x y
    change ‖DiffusionLower.Cloud.dilateField (Real.sqrt δ) (referenceField m) t x -
      DiffusionLower.Cloud.dilateField (Real.sqrt δ) (referenceField m) t y‖ ≤ _
    rw [hreference t ht x,hreference t ht y]
    exact hPhysical t ht x y
  · exact bound_field hm hδ (by positivity) hbound _ hPhysical

set_option maxHeartbeats 700000 in
theorem hiddenInput_strongClass (hm : 1 ≤ m) (hw : 0 ≤ w) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 < esc) (h : Hidden m κ w) {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ y, |deriv Dense.cutoff y| ≤ M) :
    hiddenInput hm hw hδ hδ1 he h ∈ strongClass m δ esc (14+40*M) := by
  let ν := hiddenPrior h
  let s := hiddenOracle h esc
  let _ := isProbabilityMeasure_hiddenPrior hw hm h
  have hn := SquareRoot.cloudSize_pos hw h.1
  have hν := ae_norm_mixturePrior_le h.2
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨?_,⟨⟨?_,?_⟩,?_⟩⟩
  · intro t ht x
    exact DiffusionLower.Cloud.Revised.pointwise_dilate hδ ν s
      (fun u hu y => raw_oracle_pointwise hm hn h.2 hu he y) ht x
  · exact DiffusionLower.Cloud.Revised.smooth_dilate hδ s (contDiffOn_oracle hm hn h.2 esc)
  · have hb : 0 ≤ (13+40*M)*(m:ℝ) := by positivity
    have hCb : 1+(13+40*M)*(m:ℝ) ≤ (14+40*M)*m := by nlinarith
    apply bound_field hm hδ hb hCb
    intro t ht x y
    exact DiffusionLower.Cloud.Revised.spatial_dilate hδ s
      (fun u hu z v => oracle_spatialLipschitz hm hn h.2 hu he hM hχ z v) ht x y
  · have hb : 0 ≤ 4*(m:ℝ) := by positivity
    have hCb : 1+4*(m:ℝ) ≤ (14+40*M)*m := by
      nlinarith [mul_nonneg hM (show 0 ≤ (m:ℝ) by positivity)]
    exact bound_field hm hδ hb hCb _ (physical_exact_modulus hδ ν hν)

end DiffusionLower.SquareRoot.Revised
