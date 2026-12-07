import DiffusionLower.Dense.RevisedFixedParameters
import DiffusionLower.Dense.RevisedVisibility
import DiffusionLower.Dense.RevisedAdmissibility
import DiffusionLower.Dense.RevisedHellingerReceiver
import DiffusionLower.Cloud.RevisedRecognition
import DiffusionLower.Reduction.RevisedFirstQuery

/-!
# Current PDF, Theorem 4.1 in the measurable-oracle class

This invokes the actual Construction 4.2/4.3, same positive-noise adaptive
oracle, and same expected-cost quantifiers. Its restricted-class form below
separates the certificates for the two exact sign witnesses and all actual
dense inputs, for use by the smooth/Lipschitz extension.
-/

open MeasureTheory SqrtDiffusion
open scoped ENNReal BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense.RevisedCalibration (mass)

private theorem physical_target_recognizes {d M : ℕ} {δ β : ℝ}
    (hd : 0 < d) (hM : 1 ≤ M) (hδ : 0 < δ) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hmiss : Real.exp (-(d:ℝ)/20) ≤ 1/2) (C : Book d M) :
    β/2 ≤ (smoothed (Cloud.dilate (Real.sqrt δ) (prior C β)) δ).real (recognition δ C) := by
  let _ := isProbabilityMeasure_prior hd hM C hβ hβ'
  let _ := isProbabilityMeasure_smoothed (prior C β) 1
  have hdom : (∑ ij : WordIndex M, ENNReal.ofReal (atomWeight M β ij) •
      Measure.dirac (C ij : Euc d)) ≤ prior C β := by
    unfold prior
    exact Measure.le_add_left le_rfl
  have hmass := Cloud.Revised.raw_private_mass C (atomWeight M β)
    (fun i => DiffusionLower.Dense.atomWeight_nonneg hβ i) (prior C β) hdom
  rw [sum_atomWeight hM] at hmass
  have hp : 0 ≤ (1-Real.exp (-(d:ℝ)/20))*β :=
    mul_nonneg (by linarith) hβ
  have hi := ENNReal.toReal_mono (measure_ne_top _ _) hmass
  rw [ENNReal.toReal_ofReal hp] at hi
  have hmin : β/2 ≤ (1-Real.exp (-(d:ℝ)/20))*β := by
    nlinarith [mul_le_mul_of_nonneg_right hmiss hβ]
  unfold Measure.real recognition
  rw [Cloud.Revised.recognition_mass_dilation hδ]
  exact hmin.trans hi

private theorem physical_fixed_recognition_le {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ)) (δ : ℝ) (x : Euc d) :
    bookLaw d (cloudCount κ d) {C : Book d (cloudCount κ d) | x ∈ recognition δ C}
      ≤ ENNReal.ofReal (tail d) := by
  let _ := isProbabilityMeasure_bookLaw hd (cloudCount κ d)
  have h := (Cloud.Revised.fixed_output_recognition_exponential hd δ κ
    (wordIndex_card_le_exp kappa_pos hD) x).trans (false_hit_le_tail d)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (bookLaw d (cloudCount κ d)) _)]
  exact ENNReal.ofReal_le_ofReal h

private theorem physical_visibility {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hSize : 16*(24*cloudRatio)^2*(d:ℝ)^2 ≤ A₀^2*Real.exp (κ*(d:ℝ)/16))
    {β K δ : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K) (q : PositiveQuery d) :
    bookLaw d (cloudCount κ d)
      {C : Book d (cloudCount κ d) | q ∈ physicalReveal δ C β K A₀} ≤ ENNReal.ofReal (3/K) :=
  revealingSet_visibility hd (cloudCount_pos kappa_pos hD) hβ hβ' hK
    (div_pos q.property hδ) A₀_pos (mean_budget_choice hD) (variance_size_of_threshold hD hSize hβ0)
    (Cloud.Revised.undilate δ q.val.2)

def countConstant : ℝ := min (1/8) (1/(1536*A₀))

theorem countConstant_pos : 0 < countConstant := lt_min (by norm_num)
  (div_pos zero_lt_one (mul_pos (by norm_num) A₀_pos))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Quantitative Section 4 lower bound for every eligible class containing the
actual current manuscript reference, dense books, and sign witnesses. -/
theorem accuracy_dependent_of_membership {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hTail : Real.log 128 ≤ tailRate*(d:ℝ))
    (hSize : 16*(24*cloudRatio)^2*(d:ℝ)^2 ≤ A₀^2*Real.exp (κ*(d:ℝ)/16))
    {δ esc eps : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < eps) (hε' : eps ≤ 1/16)
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d (d:ℝ) δ esc))
    (hSign : ∀ s, literalSignInput (esc:=esc) hd (by exact_mod_cast hd) hδ hδ' s ∈ S)
    (hRef : referenceInput (esc:=esc) hd hδ hδ' ∈ S)
    (hBooks : ∀ (C : Book d (cloudCount κ d)) (K : ℝ) (hK : 1 ≤ K)
      (hScore : 2*budget d A₀ (mass eps (tail d)) K ≤ esc^2),
      denseInput hd (cloudCount_pos kappa_pos hD) C hδ hδ'
          (RevisedCalibration.mass_pos (tail_pos d))
          (show mass eps (tail d) ≤ 1/2 by
            have h := (sq_le_sq₀ hε.le (by norm_num : (0:ℝ) ≤ 1/16)).2 hε'
            unfold mass
            nlinarith [tail_le_small hTail])
          hK A₀_pos hScore ∈ S)
    (hTerm : positiveTerminatesOn A μ S) (hAccuracy : positiveSquaredHellingerOn A μ S ≤ eps^2) :
    ENNReal.ofReal (countConstant*max 1 ((d:ℝ)*esc^2/(eps^2+tail d))) ≤
      positiveCountOn A μ S := by
  let β := mass eps (tail d)
  let k := RevisedCalibration.cutoff d esc A₀ β
  let M := cloudCount κ d
  have hM : 1 ≤ M := cloudCount_pos kappa_pos hD
  have hβ : 0 < β := RevisedCalibration.mass_pos (tail_pos d)
  have ht := tail_le_small hTail
  have hβ' : β ≤ 1/2 := by
    have h := (sq_le_sq₀ hε.le (by norm_num : (0:ℝ) ≤ 1/16)).2 hε'
    unfold β mass
    nlinarith
  have hβ0 : (2:ℝ)^(-(M:ℝ)/4) ≤ β :=
    (cutoff_mass_le_tail hD).trans (by unfold β mass; nlinarith [(tail_pos d).le, sq_nonneg eps])
  have hTV : positiveTVOn A μ S ≤ 1/8 := by
    apply Real.iSup_le _ (by norm_num)
    intro I
    apply (totalVariationDistance_le_sqrt_squaredHellinger _ _).trans
    have h := Real.sqrt_le_sqrt ((positive_squaredHellinger_le_on A μ S I).trans hAccuracy)
    rw [Real.sqrt_sq hε.le] at h
    exact h.trans (hε'.trans (by norm_num))
  have hfirst := revised_first_query_tv A μ hd (show (1:ℝ) ≤ d by exact_mod_cast hd)
    hδ hδ' hSign hTerm hTV
  apply RevisedCalibration.count_lower_bound (show (0:ℝ)<d by exact_mod_cast hd)
    A₀_pos (tail_pos d) hβ' ((ENNReal.ofReal_le_ofReal (by norm_num)).trans hfirst)
  intro hK
  have hScore : 2*budget d A₀ β k ≤ esc^2 := by
    have h : 2*A₀*β^2*k/d = esc^2 :=
      RevisedCalibration.cutoff_score (show (0:ℝ)<d by exact_mod_cast hd) A₀_pos hβ
    have he : 2*budget d A₀ β k = 2*A₀*β^2*k/d := by unfold budget; ring
    rw [he]
    exact h.le
  let _ := isProbabilityMeasure_bookLaw hd M
  let I (C : Book d M) : S :=
    ⟨denseInput hd hM C hδ hδ' hβ hβ' hK A₀_pos hScore, hBooks C k hK hScore⟩
  let J : S := ⟨referenceInput hd hδ hδ',hRef⟩
  apply RevisedCalibration.dense_charge_of_uniform_hellinger A μ (bookLaw d M) I J
    (denseInput_measurable_positiveOracle hd hM hδ hδ' hβ hβ' hK A₀_pos hScore)
    hTerm (W:=fun C => physicalReveal δ C β k A₀)
    (measurableSet_joint_physicalReveal hd δ β k A₀)
    (Γ:=recognition δ) (Cloud.Revised.measurableSet_joint_word_recognition δ)
    (fun C q hq => denseInput_positiveOracle_agree hd hM C hδ hδ' hβ hβ' hK A₀_pos hScore q hq)
    (tail_pos d) (physical_visibility hd hD hSize hδ hβ hβ' hβ0 hK)
    (physical_fixed_recognition_le hd hD δ)
    (fun C => physical_target_recognizes hd hM hδ hβ.le (hβ'.trans (by norm_num))
      ((miss_le_tail d).trans (ht.trans (by norm_num))) C)
  intro C
  exact (positive_squaredHellinger_le_on A μ S (I C)).trans hAccuracy

end
end DiffusionLower.Dense.Revised
