import DiffusionLower.CurrentManuscript.TailPairAccuracy

/-! The necessary-accuracy theorem allows an arbitrary function of the entire field. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

theorem accuracy_sqrt_bound {esc ε K L : ℝ} (he : 0 ≤ esc) (hε : 0 ≤ ε)
    (hK : 0 ≤ K) (hL : 0 < L) (hb : esc^2*L ≤ K*ε^2) :
    esc ≤ Real.sqrt K*ε/Real.sqrt L := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hL)).mpr
  apply (sq_le_sq₀ (mul_nonneg he (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) hε)).mp
  nlinarith [Real.sq_sqrt hL.le,Real.sq_sqrt hK]

theorem physical_accuracy_log_pos {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1/10) :
    0 < Real.log (Real.exp 1*(d:ℝ)/δ) ∧ 0 < Real.log ((d:ℝ)/(δ*ε)) := by
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hD : 0 ≤ Real.log ((d:ℝ)/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  constructor
  · rw [log_physical_tv_scale hd0 hδ]
    linarith
  · rw [show (d:ℝ)/(δ*ε)=((d:ℝ)/δ)/ε by ring,Real.log_div (div_pos hd0 hδ).ne' hε.ne']
    have hlogε : Real.log ε < 0 := Real.log_neg hε (by linarith)
    linarith

theorem necessary_accuracy_field_tv {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ esc) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hC : 129 ≤ C) (F : Field d → ProbabilityMeasure (Euc d))
    (hF : ∀ I ∈ allTimeEstimatorClass d d δ esc C,
      SqrtDiffusion.totalVariationDistance I.target (F I.field : Measure (Euc d)) ≤ ε) :
    esc ≤ Real.sqrt currentNecessaryTVConstant*ε/Real.sqrt (Real.log (Real.exp 1*(d:ℝ)/δ)) := by
  have hb := necessary_accuracy_pair_tv hd hδ hδ' he hε hε' hC _ (fun _ hI => hI)
    (pairTVGuarantee_of_field_function F _ hF)
  exact accuracy_sqrt_bound he hε.le currentNecessaryTVConstant_pos.le
    (physical_accuracy_log_pos hd hδ hδ' hε hε').1 hb

theorem necessary_accuracy_field_hellinger {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ esc) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hC : 129 ≤ C) (F : Field d → ProbabilityMeasure (Euc d))
    (hF : ∀ I ∈ allTimeEstimatorClass d d δ esc C,
      SqrtDiffusion.squaredHellinger I.target (F I.field : Measure (Euc d)) ≤ ε^2) :
    esc ≤ Real.sqrt currentNecessaryHellingerConstant*ε/Real.sqrt (Real.log ((d:ℝ)/(δ*ε))) := by
  have hb := necessary_accuracy_pair_hellinger hd hδ hδ' he hε hε' hC _ (fun _ hI => hI)
    (pairHellingerGuarantee_of_field_function F _ hF)
  exact accuracy_sqrt_bound he hε.le currentNecessaryHellingerConstant_pos.le
    (physical_accuracy_log_pos hd hδ hδ' hε hε').2 hb

theorem necessary_accuracy_algorithm_tv {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ esc) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hC : 129 ≤ C) {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hClass : allTimeEstimatorClass d d δ esc C ⊆ S)
    (hacc : positiveTVOn A μ S ≤ ε) :
    esc ≤ Real.sqrt currentNecessaryTVConstant*ε/Real.sqrt (Real.log (Real.exp 1*(d:ℝ)/δ)) := by
  have hb := necessary_accuracy_pair_tv hd hδ hδ' he hε hε' hC S hClass
    (pairTVGuarantee_of_algorithm A μ S hacc)
  exact accuracy_sqrt_bound he hε.le currentNecessaryTVConstant_pos.le
    (physical_accuracy_log_pos hd hδ hδ' hε hε').1 hb

theorem necessary_accuracy_algorithm_hellinger {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ esc) (hε : 0 < ε) (hε' : ε ≤ 1/10)
    (hC : 129 ≤ C) {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hClass : allTimeEstimatorClass d d δ esc C ⊆ S)
    (hacc : positiveSquaredHellingerOn A μ S ≤ ε^2) :
    esc ≤ Real.sqrt currentNecessaryHellingerConstant*ε/Real.sqrt (Real.log ((d:ℝ)/(δ*ε))) := by
  have hb := necessary_accuracy_pair_hellinger hd hδ hδ' he hε hε' hC S hClass
    (pairHellingerGuarantee_of_algorithm A μ S hacc)
  exact accuracy_sqrt_bound he hε.le currentNecessaryHellingerConstant_pos.le
    (physical_accuracy_log_pos hd hδ hδ' hε hε').2 hb

end DiffusionLower.CurrentManuscript
