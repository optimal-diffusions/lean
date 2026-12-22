import DiffusionLower.CurrentManuscript.DenseCalibration
import DiffusionLower.CurrentManuscript.CodebookLipschitz
import DiffusionLower.CurrentManuscript.SharpRecognition
import DiffusionLower.Dense.RevisedSupport
import DiffusionLower.Dense.RevisedJointSmooth
import DiffusionLower.Revision20261203.PreprocessingExactCompactSmooth

/-! The three current known-size dense-codebook guarantees, with the
literal all-positive-time error bound and the sharp recognition constants. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.CurrentManuscript
open Dense.Revised

theorem dense_terminal_mass_sharp {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    (C : Book d M) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    ENNReal.ofReal (β*(1-Real.exp (-recognitionMissRate*d))) ≤
      smoothed (prior C β) 1 (recognition 1 C) := by
  let := isProbabilityMeasure_prior hd hM C hβ hβ'
  have hdom : (∑ ij : WordIndex M, ENNReal.ofReal (atomWeight M β ij) •
      Measure.dirac (C ij : Euc d)) ≤ prior C β := by
    unfold prior
    exact Measure.le_add_left le_rfl
  have hh := raw_private_mass_sharp C (atomWeight M β)
    (fun ij => Dense.atomWeight_nonneg hβ ij) (prior C β) hdom
  rw [sum_atomWeight hM] at hh
  have hrec : recognition 1 C = Cloud.Revised.rawRecognition (fun ij => (C ij : Euc d)) := by
    ext x
    simp only [recognition, Cloud.Revised.recognition, Set.mem_preimage,
      Cloud.Revised.undilate, Real.sqrt_one, inv_one, one_smul]
  rw [hrec]
  simpa only [mul_comm] using hh

theorem dense_fixed_output_sharp {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hdim : 2*Real.log 2/(Cloud.Revised.falseHitRate-κ) ≤ (d:ℝ)) (x : Euc d) :
    (bookLaw d (cloudCount κ d)).real {C | x ∈ recognition 1 C} ≤
      Real.exp (-((Cloud.Revised.falseHitRate-κ)/2)*d) :=
  fixed_output_recognition_sharp hd 1 κ kappa_lt_falseHitRate
    (wordIndex_card_le_exp kappa_pos hD) hdim x

theorem dense_actual_disagreement {d : ℕ} (hd : 0 < d)
    (hD : 8*Real.log 2 ≤ κ*(d:ℝ))
    (hsize : 16*(24*cloudRatio)^2*(d:ℝ)^2 ≤ A₀^2*Real.exp (κ*(d:ℝ)/16))
    {β K t A : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1/2)
    (hβ0 : (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β) (hK : 1 ≤ K)
    (ht : 0 < t) (hA : A₀ ≤ A) (x : Euc d) :
    bookLaw d (cloudCount κ d) {C |
      oracle C β K (budget d A β K) t x ≠ exactScore (Cloud.Revised.reference d) t x} ≤
      ENNReal.ofReal (3/K) := by
  apply (measure_mono (t := {C | (t,x) ∈ revealingSet C β K (budget d A β K)}) ?_).trans
    (dense_visibility_calibrated hd hD hsize hβ hβ' hβ0 hK ht hA x)
  intro C hC
  by_contra hq
  exact hC (oracle_eq_reference_of_not_mem hd (cloudCount_pos kappa_pos hD) C
    hβ.le hβ' (zero_lt_one.trans_le hK) (by unfold budget; positivity [A₀_pos.trans_le hA]) ht x hq)

theorem measurable_dense_exactScore {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/2) :
    Measurable (fun p : Book d M × PositiveQuery d =>
      exactScore (prior p.1 β) p.2.val.1 p.2.val.2) := by
  have hq : Measurable (fun p : Book d M × PositiveQuery d => (p.1, p.2.val)) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have ht : Measurable (fun p : Book d M × Query d => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hraw : Measurable (fun p : Book d M × Query d =>
      SquareRoot.Revised.referenceField d p.2.1 p.2.2 +
        (Dense.omega M β/(p.2.1*likelihoodRatio p.1 β p.2.1 p.2.2)) •
          fullNumerator p.1 p.2.1 p.2.2) :=
    ((SquareRoot.Revised.measurable_referenceField hd).comp measurable_snd).add
      ((measurable_const.div (ht.mul (measurable_likelihoodRatio hd β))).smul
        (measurable_fullNumerator hd))
  convert hraw.comp hq using 1
  funext p
  dsimp only [Function.comp_def]
  rw [exactScore_prior hd hM p.1 hβ hβ' p.2.property,
    SquareRoot.Revised.referenceField_eq hd p.2.property]

theorem exists_current_dense_known_sizes :
    ∃ d₀ : ℕ, ∃ C : ℝ, 4 ≤ d₀ ∧ 0 < C ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (A β K : ℝ), A₀ ≤ A →
        0 < β → β ≤ 1/2 → (2:ℝ)^(-(cloudCount κ d:ℝ)/4) ≤ β → 1 ≤ K →
        (∀ B : Book d (cloudCount κ d),
          (prior B β).support = Cloud.Revised.publicBall d ∧
          (∀ᵐ y ∂prior B β, ‖y‖ ≤ Real.sqrt d) ∧
          (∀ t, 0 < t → t * (∫ x,
            ‖oracle B β K (budget d A β K) t x - exactScore (prior B β) t x‖^2
            ∂smoothed (prior B β) t) ≤ 17*A*β^2*K/d) ∧
          IsSmoothField d (oracle B β K (budget d A β K)) ∧
          IsSmoothField d (exactScore (prior B β)) ∧
          (∀ t, 0 < t → ∀ x y : Euc d,
            ‖oracle B β K (budget d A β K) t x-oracle B β K (budget d A β K) t y‖ ≤
              (t⁻¹+C*d/t^2)*‖x-y‖ ∧
            ‖exactScore (prior B β) t x-exactScore (prior B β) t y‖ ≤
              (t⁻¹+C*d/t^2)*‖x-y‖) ∧
          ENNReal.ofReal (β*(1-Real.exp (-recognitionMissRate*d))) ≤
            smoothed (prior B β) 1 (recognition 1 B)) ∧
        (∀ t, 0 < t → ∀ x : Euc d,
          bookLaw d (cloudCount κ d) {B | oracle B β K (budget d A β K) t x ≠
            exactScore (Cloud.Revised.reference d) t x} ≤ ENNReal.ofReal (3/K)) ∧
        (∀ x : Euc d, (bookLaw d (cloudCount κ d)).real {B | x ∈ recognition 1 B} ≤
          Real.exp (-((Cloud.Revised.falseHitRate-κ)/2)*d)) := by
  obtain ⟨r, hr4, hr⟩ := exists_current_dense_dimension_threshold
  obtain ⟨q, hq⟩ := exists_nat_ge (2*Real.log 2/(Cloud.Revised.falseHitRate-κ))
  obtain ⟨C, hC, _, hLip, _⟩ := exists_common_codebook_lipschitz
  refine ⟨max r q, C, hr4.trans (le_max_left _ _), hC, ?_⟩
  intro d hd A β K hA hβ hβ' hβ0 hK
  have hdr := (le_max_left r q).trans hd
  have hdq := (le_max_right r q).trans hd
  have hd4 : 4 ≤ d := hr4.trans hdr
  have hdp : 0 < d := by omega
  obtain ⟨hD, hsize, hdecay⟩ := hr d hdr
  have hM := cloudCount_pos kappa_pos hD
  refine ⟨?_, ?_, ?_⟩
  · intro B
    let := isProbabilityMeasure_prior hdp hM B hβ.le (by linarith)
    refine ⟨support_prior hdp B (by linarith), ae_norm_prior_le B β,
      dense_energy_calibrated hd4 hD hdecay B hβ hβ' hβ0 hK hA,
      contDiffOn_oracle hdp hM B K (budget d A β K) hβ.le hβ',
      Revision20261203.exactScore_joint_smooth_of_bounded_prior _ (ae_norm_prior_le B β),
      ?_, dense_terminal_mass_sharp hdp hM B hβ.le (by linarith)⟩
    intro t ht x y
    exact hLip d (cloudCount κ d) hdp hM B β K (budget d A β K) t hβ.le hβ'
      (zero_lt_one.trans_le hK) ht x y
  · intro t ht x
    exact dense_actual_disagreement hdp hD hsize hβ hβ' hβ0 hK ht hA x
  · intro x
    exact dense_fixed_output_sharp hdp hD
      (hq.trans (by exact_mod_cast hdq)) x

end DiffusionLower.CurrentManuscript
