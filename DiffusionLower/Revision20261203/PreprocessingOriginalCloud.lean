import DiffusionLower.Revision20261203.PreprocessingDiffusionData
import DiffusionLower.Revision20261203.PreprocessingFirstExecution
import DiffusionLower.Revision20261203.PreprocessingWeightedCloud
import DiffusionLower.SquareRoot.RevisedTheorem31
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The original-cloud alternative (A.18), with actual hidden prior,
positive-time score oracle and the count through the first sample. -/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203

open DiffusionLower.SquareRoot.Revised

variable {m n : ℕ} {κ w : ℝ}

theorem weightedCloudOracle_measurable (hm : 1 ≤ m) (b esc : ℝ) :
    Measurable (fun p : Cloud m n × Query m => weightedCloudOracle b p.1 esc p.2.1 p.2.2) := by
  have ht : Measurable (fun p : Cloud m n × Query m => p.2.1) := measurable_fst.comp measurable_snd
  have htime : Measurable (fun p : Cloud m n × Query m => timeMask p.2.1) :=
    Dense.contDiff_cutoff.continuous.measurable.comp (measurable_const.mul ht)
  have hHz : Measurable (fun p : Cloud m n × Query m => weightedCloudEnergy b p.1 p.2.1 p.2.2) :=
    measurable_const.mul (measurable_energy hm n)
  have hcut : Measurable (fun p : Cloud m n × Query m =>
      Dense.cutoff (4*weightedCloudEnergy b p.1 p.2.1 p.2.2/esc^2)) :=
    Dense.contDiff_cutoff.continuous.measurable.comp ((measurable_const.mul hHz).div_const _)
  have hR : Measurable (fun p : Cloud m n × Query m => weightedCloudRatio b p.1 p.2.1 p.2.2) :=
    measurable_const.mul (measurable_likelihoodRatio hm n)
  have hC : Measurable (fun p : Cloud m n × Query m => weightedCloudCorrection b p.1 p.2.1 p.2.2) :=
    (hR.div (measurable_const.add hR)).smul (measurable_scoreDifference hm n)
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (((measurable_referenceField hm).comp measurable_snd).add ((htime.mul hcut).smul hC)) measurable_const

def weightedPhysicalOracle (b δ esc : ℝ) (h : Hidden m κ w) (q : PositiveQuery m) : Euc m :=
  let v := rawQuery δ q
  (Real.sqrt δ)⁻¹ • weightedCloudOracle b h.2 esc v.1 v.2

theorem weightedPhysicalOracle_measurable (hm : 1 ≤ m) (b δ esc : ℝ) :
    Measurable (fun p : Hidden m κ w × PositiveQuery m => weightedPhysicalOracle b δ esc p.1 p.2) := by
  let F : Hidden m κ w × PositiveQuery m → Hidden m κ w × Query m := fun p => (p.1,rawQuery δ p.2)
  have hF : Measurable F := measurable_fst.prodMk ((measurable_rawQuery δ).comp measurable_snd)
  have hm' := measurable_hidden_joint (κ:=κ) (w:=w)
    (fun ell (S : Cloud m (size w ell)) (q : Query m) => weightedCloudOracle b S esc q.1 q.2)
    (fun ell => weightedCloudOracle_measurable hm (n:=size w ell) b esc)
  have hScale : Measurable (fun _ : Hidden m κ w × PositiveQuery m => (Real.sqrt δ)⁻¹) := measurable_const
  exact hScale.smul (hm'.comp hF)

def weightedPhysicalPrior (b δ : ℝ) (h : Hidden m κ w) : Measure (Euc m) :=
  DiffusionLower.Cloud.dilate (Real.sqrt δ) (weightedCloudPrior b h.2)

theorem weightedPhysicalPrior_probability {b δ : ℝ} (hm : 1 ≤ m) (hw : 0 ≤ w)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (h : Hidden m κ w) :
    IsProbabilityMeasure (weightedPhysicalPrior b δ h) := by
  let _ := weightedCloud_probability hm (SquareRoot.cloudSize_pos hw h.1) h.2 hb hb1
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private theorem weightedPhysicalPrior_split {b δ : ℝ} (h : Hidden m κ w) :
    weightedPhysicalPrior b δ h =
      ENNReal.ofReal (1-b) • DiffusionLower.Cloud.dilate (Real.sqrt δ)
          (DiffusionLower.Cloud.Revised.reference m) +
        ENNReal.ofReal b • DiffusionLower.Cloud.dilate (Real.sqrt δ) (empiricalPrior h.2) := by
  have hF : Measurable (fun x : Euc m => Real.sqrt δ • x) := by fun_prop
  simp only [weightedPhysicalPrior,weightedCloudPrior,DiffusionLower.Cloud.dilate,
    Measure.map_add _ _ hF,Measure.map_smul _ hF.aemeasurable]

private theorem rawQuery_time_pos {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (q : PositiveQuery d) :
    0 < (rawQuery δ q).1 := by
  unfold rawQuery
  rw [Real.sq_sqrt hδ.le]
  exact div_pos q.property hδ

/-- Exact pre-inversion form of (A.18), for every adjustable mass and both
observation types. It charges all queries on the reference path through the
first output; no assumption relates the accuracy to `N`. -/
theorem original_cloud_all_background_bound
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (A : Algorithm ((Fin N → Euc m) × Ω) (PositiveQuery m) (Euc m) (Euc m))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (kind : TrainingKind)
    {b δ esc : ℝ} (hm : 4 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 < esc) (he1 : esc ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1/2)
    {τ : ℝ≥0∞}
    (Q : ℝ≥0∞) :
    let w := width m esc windowConstant
    let base := diffusionObservation kind δ (DiffusionLower.Cloud.dilate (Real.sqrt δ)
      (DiffusionLower.Cloud.Revised.reference m))
    let ref := (referenceInput (show 1 ≤ m by omega) hδ hδ1 he.le).positiveOracle
    let hid := weightedPhysicalOracle (m:=m) (κ:=sizeRate) (w:=w) b δ esc
    let _ : IsMarkovKernel (outputGivenData A μ hid) :=
      outputGivenData_markov A μ (weightedPhysicalOracle_measurable (show 1 ≤ m by omega) b δ esc)
    ((trainingLaw N base).prod μ) {z | A.Halts ref z}ᶜ = 0 →
    A.expectedCount ref ((trainingLaw N base).prod μ) ≤ Q →
    (∀ h : Hidden m sizeRate w,
      let _ := weightedPhysicalPrior_probability (δ:=δ) (show 1 ≤ m by omega)
        (zero_le_one.trans (publicWidth_reserves hm he he1).1) hb.le (hb1.trans (by norm_num)) h
      let T := smoothed (weightedPhysicalPrior b δ h) δ
      let _ := isProbabilityMeasure_smoothed (weightedPhysicalPrior b δ h) δ
      (∫⁻ D, ENNReal.ofReal (SqrtDiffusion.totalVariationDistance T (outputGivenData A μ hid (h,D)))
        ∂trainingLaw N (diffusionObservation kind δ (weightedPhysicalPrior b δ h))) ≤ τ) →
    ENNReal.ofReal ((1-Real.exp (-(m:ℝ)/20))*b) ≤
      ENNReal.ofReal (2/(count m sizeRate w : ℝ))*Q +
      ENNReal.ofReal (2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m)) +
      τ/(ENNReal.ofReal (1-b))^N := by
  intro w base ref hid hMark hHalt hCount hRisk
  let u := hiddenLaw m sizeRate w
  have hm1 : 1 ≤ m := by omega
  have hw1 : 1 ≤ w := (publicWidth_reserves hm he he1).1
  have hw : 0 < w := zero_lt_one.trans_le hw1
  have hb' : b ≤ 1 := hb1.trans (by norm_num)
  let _ := isProbabilityMeasure_hiddenLaw hm1 sizeRate w
  let hC := fun h : Hidden m sizeRate w => SquareRoot.cloudSize_pos hw.le h.1
  let p := ENNReal.ofReal (1-b)
  let q := ENNReal.ofReal b
  let bg := DiffusionLower.Cloud.dilate (Real.sqrt δ) (DiffusionLower.Cloud.Revised.reference m)
  let hObs := fun h : Hidden m sizeRate w => diffusionObservation kind δ
    (DiffusionLower.Cloud.dilate (Real.sqrt δ) (empiricalPrior h.2))
  let _ := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let _ : IsProbabilityMeasure bg := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let _ : IsProbabilityMeasure base := inferInstanceAs (IsProbabilityMeasure (diffusionObservation kind δ bg))
  have hQ h : IsProbabilityMeasure (hObs h) := by
    let _ := isProbabilityMeasure_empiricalPrior (hC h) h.2
    let _ : IsProbabilityMeasure (DiffusionLower.Cloud.dilate (Real.sqrt δ) (empiricalPrior h.2)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    exact inferInstanceAs (IsProbabilityMeasure (diffusionObservation kind δ
      (DiffusionLower.Cloud.dilate (Real.sqrt δ) (empiricalPrior h.2))))
  let T := fun h : Hidden m sizeRate w => smoothed (weightedPhysicalPrior b δ h) δ
  have hT h : IsProbabilityMeasure (T h) := by
    let _ := weightedPhysicalPrior_probability (δ:=δ) hm1 hw.le hb.le hb' h
    exact isProbabilityMeasure_smoothed (weightedPhysicalPrior b δ h) δ
  let W := physicalRevealingSet (m:=m) (κ:=sizeRate) (w:=w) δ esc
  let Γ := fun h : Hidden m sizeRate w => hiddenPrivateSet h δ
  have hSame (h : Hidden m sizeRate w) (v : PositiveQuery m) (hv : v ∉ W h) : hid h v = ref v := by
    let r := rawQuery δ v
    change (Real.sqrt δ)⁻¹ • weightedCloudOracle b h.2 esc r.1 r.2 =
      (Real.sqrt δ)⁻¹ • referenceField m r.1 r.2
    exact congrArg (fun a : Euc m => (Real.sqrt δ)⁻¹ • a)
      (weightedCloud_agrees_off_original_revealing hm1 (hC h) h.2 hb hb1 (rawQuery_time_pos hδ v) he r.2 hv)
  have hRef : Measurable ref := (referenceInput hm1 hδ hδ1 he.le).measurable_positiveOracle
  have hVis (v : PositiveQuery m) : u {h | v ∈ W h} ≤ ENNReal.ofReal (2/(count m sizeRate w : ℝ)) :=
    (hidden_revealing_probability_le hm he he1 sizeRate_pos.le sizeRate_le_one (rawQuery δ v)).trans
      (min_le_right _ _)
  have hBlind (x : Euc m) : u {h | x ∈ Γ h} ≤
      ENNReal.ofReal (2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hiddenLaw_private_hit_le hm1 hw sizeRate_pos.le δ x)
  have hMass (h : Hidden m sizeRate w) : ENNReal.ofReal ((1-Real.exp (-(m:ℝ)/20))*b) ≤ T h (Γ h) :=
    weightedCloud_private_mass hm1 (hC h) h.2 hb.le hb' hδ
  have hPositive : p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hSameObs (h : Hidden m sizeRate w) : diffusionObservation kind δ (weightedPhysicalPrior b δ h) =
      p • base + q • hObs h := by
    rw [weightedPhysicalPrior_split h]
    let _ := isProbabilityMeasure_empiricalPrior (hC h) h.2
    let _ : IsProbabilityMeasure (DiffusionLower.Cloud.dilate (Real.sqrt δ) (empiricalPrior h.2)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    exact diffusionObservation_mixture kind δ bg
      (DiffusionLower.Cloud.dilate (Real.sqrt δ) (empiricalPrior h.2)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hB := combined_background_query_budget A μ u base hObs hQ (p:=p) (q:=q)
    ENNReal.ofReal_ne_top hPositive
    ENNReal.ofReal_ne_top hRef (weightedPhysicalOracle_measurable hm1 b δ esc)
    (measurableSet_joint_physicalRevealingSet hm1 δ esc) (measurableSet_joint_hiddenPrivateSet δ)
    hSame hVis hBlind hHalt T hT hMass (τ:=τ) (by
      intro _ h
      have H := hRisk h
      rw [hSameObs h] at H
      exact H)
  exact hB.trans (add_le_add_left (add_le_add_left (mul_le_mul' le_rfl hCount) _) _)

/-- Real-valued (A.18) form of the checked pre-inversion ledger. The
coefficient in front of the capped bracket is the true number of sizes. -/
theorem original_cloud_a18_numeric {m N : ℕ} {b Q τ bins : ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1/2) (hB : 0 < bins) (hQ : 0 ≤ Q) (hτ : 0 ≤ τ)
    (hLedger : ENNReal.ofReal ((1-Real.exp (-(m:ℝ)/20))*b) ≤
      ENNReal.ofReal (2/bins)*ENNReal.ofReal Q +
      ENNReal.ofReal (2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m)) +
      ENNReal.ofReal τ/(ENNReal.ofReal (1-b))^N) :
    bins/2*max ((1-Real.exp (-(m:ℝ)/20))*b-τ/(1-b)^N-
      2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m)) 0 ≤ Q := by
  let x := ENNReal.ofReal (2/bins)*ENNReal.ofReal Q
  let y := ENNReal.ofReal (2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m))
  let z := ENNReal.ofReal τ/(ENNReal.ofReal (1-b))^N
  have hBg : 0 < 1-b := by linarith
  have hx : x ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hy : y ≠ ∞ := ENNReal.ofReal_ne_top
  have hz : z ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hBg).ne')
  have ha : 0 ≤ (1-Real.exp (-(m:ℝ)/20))*b := mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by linarith [show (0:ℝ) ≤ m from Nat.cast_nonneg _] : -(m:ℝ)/20 ≤ 0))) hb
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hx,hy⟩,hz⟩) hLedger
  change (ENNReal.ofReal ((1-Real.exp (-(m:ℝ)/20))*b)).toReal ≤ (x+y+z).toReal at h
  rw [ENNReal.toReal_ofReal ha,ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hx,hy⟩) hz,
    ENNReal.toReal_add hx hy] at h
  dsimp [x,y,z] at h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2/bins),
    ENNReal.toReal_ofReal hQ,ENNReal.toReal_ofReal (by positivity :
      0 ≤ 2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m)),
    ENNReal.toReal_div,ENNReal.toReal_ofReal hτ,ENNReal.toReal_pow,ENNReal.toReal_ofReal hBg.le] at h
  exact all_background_query_bound hB.le (by norm_num) hQ (by
    convert h using 1
    ring)

/-- First printed specialization: half cloud mass and TV tolerance at most
one quarter of the all-public probability. -/
theorem original_cloud_a18_half_mass {m N : ℕ} {Q τ bins : ℝ}
    (hτ : τ ≤ (1/2:ℝ)^N/4) (hTail : Real.exp (-(m:ℝ)/20) ≤ 1/8)
    (hBlind : 2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m) ≤ 1/16)
    (hBins : 0 ≤ bins)
    (hBound : bins/2*max ((1-Real.exp (-(m:ℝ)/20))*(1/2)-τ/(1-1/2)^N-
      2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m)) 0 ≤ Q) : bins/16 ≤ Q := by
  have hP : 0 < (1-1/2:ℝ)^N := by positivity
  have hR : τ/(1-1/2:ℝ)^N ≤ 1/4 := (div_le_iff₀ hP).2 (by
    norm_num at hτ ⊢
    linarith)
  have hM : (1/8:ℝ) ≤ (1-Real.exp (-(m:ℝ)/20))*(1/2)-τ/(1-1/2)^N-
      2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m) := by linarith
  have h := mul_le_mul_of_nonneg_left (hM.trans (le_max_left _ (0:ℝ))) (show 0 ≤ bins/2 by positivity)
  exact (show bins/16 = bins/2*(1/8) by ring).le.trans (h.trans hBound)

/-- Public probability for the second printed specialization is bounded
below by an absolute constant independently of the training sample size. -/
theorem original_cloud_public_probability_small_mass {N : ℕ} (hN : 1 ≤ N) :
    (1/3:ℝ) ≤ (1-1/((N:ℝ)+1))^N := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N from zero_lt_one.trans_le hN)
  have hI : (1-1/((N:ℝ)+1)) = (1+1/(N:ℝ))⁻¹ := by
    field_simp
    ring
  have hOne : 1+1/(N:ℝ) ≤ Real.exp (1/(N:ℝ)) := by
    simpa only [add_comm] using Real.add_one_le_exp (1/(N:ℝ))
  have hExp := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+1/(N:ℝ) by positivity) hOne N
  rw [← Real.exp_nat_mul] at hExp
  have hN1 : (N:ℝ)*(1/(N:ℝ))=1 := by field_simp [hN0.ne']
  rw [hN1] at hExp
  rw [hI,inv_pow,one_div]
  exact inv_anti₀ (by positivity) (hExp.trans Real.exp_one_lt_three.le)

/-- Second printed specialization, with explicit exponential recognition
threshold and absolute TV tolerance `1/(16(N+1))`. -/
theorem original_cloud_a18_small_mass {m N : ℕ} {Q τ bins : ℝ}
    (hN : 1 ≤ N) (hBins : 0 ≤ bins) (hτ : τ ≤ (1/((N:ℝ)+1))/16)
    (hTail : Real.exp (-(m:ℝ)/20) ≤ 1/8)
    (hCount : (N:ℝ)+1 ≤ Real.exp ((DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m/2))
    (hTiny : Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m/2) ≤ 1/32)
    (hBound : bins/2*max ((1-Real.exp (-(m:ℝ)/20))*(1/((N:ℝ)+1))-
      τ/(1-1/((N:ℝ)+1))^N-
      2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m)) 0 ≤ Q) :
    bins/(4*((N:ℝ)+1)) ≤ Q := by
  let b := 1/((N:ℝ)+1)
  let a := (DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m/2
  have hb : 0 < b := by unfold b; positivity
  have hPublic := original_cloud_public_probability_small_mass hN
  have hRatio : τ/(1-b)^N ≤ 3*b/16 := by
    have hp : 0 < (1-b)^N := (by norm_num : (0:ℝ) < 1/3).trans_le hPublic
    apply (div_le_iff₀ hp).2
    have H := mul_le_mul_of_nonneg_left hPublic (show 0 ≤ 3*b/16 by positivity)
    linarith
  have hBE : Real.exp (-a) ≤ b := by
    rw [Real.exp_neg,show b = ((N:ℝ)+1)⁻¹ by exact one_div _]
    exact inv_anti₀ (by positivity) hCount
  have hB : 2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m) ≤ b/16 := by
    rw [show -(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m = -a + -a by unfold a; ring,
      Real.exp_add]
    have hh : Real.exp (-a) ≤ 1/32 := by convert hTiny using 2; unfold a; ring
    have h := mul_le_mul hBE hh (Real.exp_nonneg _) hb.le
    linarith
  have hMass := mul_le_mul_of_nonneg_right hTail hb.le
  have hM : b/2 ≤ (1-Real.exp (-(m:ℝ)/20))*b-τ/(1-b)^N-
      2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m) := by linarith
  have h := mul_le_mul_of_nonneg_left (hM.trans (le_max_left _ (0:ℝ))) (show 0 ≤ bins/2 by positivity)
  have he : bins/(4*((N:ℝ)+1)) = bins/2*(b/2) := by
    unfold b
    field_simp
    ring
  exact (he.le.trans h).trans hBound

end DiffusionLower.Revision20261203
