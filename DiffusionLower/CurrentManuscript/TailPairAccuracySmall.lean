import DiffusionLower.CurrentManuscript.TailEstimatorPair
import DiffusionLower.CurrentManuscript.TailAccuracyCalibration

/-! The same scalar calibration for any common-output guarantee on the smaller estimator class. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

theorem scaled_tail_accuracy {esc h β J L k : ℝ} (hβ : 0 ≤ β) (hJ : 0 < J)
    (hL : 0 ≤ L) (hLK : L ≤ k*J) (hEsc : esc^2 < 5*h^2*(β/J)) :
    esc^2*L ≤ 5*k*h^2*β := by
  have hr : L/J ≤ k := (div_le_iff₀ hJ).mpr hLK
  calc
    _ ≤ (5*h^2*(β/J))*L := mul_le_mul_of_nonneg_right hEsc.le hL
    _ = (5*h^2*β)*(L/J) := by ring
    _ ≤ (5*h^2*β)*k := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

theorem necessary_accuracy_pair_hellinger_small {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    (hC : 129 ≤ C) (S : Set (Input d d δ esc))
    (hClass : allTimeEstimatorClass d d δ esc C ⊆ S) (hG : PairHellingerGuarantee S ε) :
    esc^2*Real.log ((d:ℝ)/(δ*ε)) ≤ 81920*ε^2 := by
  let β := 4096*ε^2
  let J := currentTailSpan d δ β
  let L := Real.log ((d:ℝ)/(δ*ε))
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hβ,hβsmall,hL,hJL⟩ := small_hellinger_tail_parameters hdR hδ hδ' hε hεsmall
  obtain ⟨haR,hJ,hspan,hβ'⟩ := currentTailSpan_gates hdR hδ hδ' hβ hβsmall
  have hs := necessary_accuracy_pair_hellinger_of_tail hd hδ hδ' haR hβ hβ' le_rfl hJ
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 1) hβsmall hspan hC hε.le
    (by dsimp [β]; nlinarith [sq_pos_of_pos hε] : 3072*ε^2 < (1:ℝ)^2*β) S hClass hG
  have hJ0 : 0 < J := by change 1 ≤ J at hJ; linarith
  have hLK : L ≤ 4*J := by change L/4 ≤ J at hJL; linarith
  have hb := scaled_tail_accuracy hβ.le hJ0 hL.le hLK hs
  convert hb using 1
  ring

theorem necessary_accuracy_pair_tv_small {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    (hC : 129 ≤ C) (S : Set (Input d d δ esc))
    (hClass : allTimeEstimatorClass d d δ esc C ⊆ S) (hG : PairTVGuarantee S ε) :
    esc^2*Real.log (Real.exp 1*(d:ℝ)/δ) ≤ (10240/currentTailSmallWeight)*ε^2 := by
  let β := currentTailSmallWeight
  let J := currentTailSpan d δ β
  let L := Real.log (Real.exp 1*(d:ℝ)/δ)
  let h := 32*ε/β
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hβ : 0 < β := currentTailSmallWeight_pos
  obtain ⟨haR,hJ,hspan,hβ'⟩ := currentTailSpan_gates hdR hδ hδ' hβ le_rfl
  obtain ⟨hh,hh1,hsep,hL,hJL⟩ := small_tv_tail_parameters hdR hδ hδ' hε hεsmall
  have hs := necessary_accuracy_pair_tv_of_tail hd hδ hδ' haR hβ hβ' le_rfl hJ hh hh1 le_rfl hspan
    hC hsep S hClass hG
  have hJ0 : 0 < J := by change 1 ≤ J at hJ; linarith
  have hLK : L ≤ 2*J := by change L/2 ≤ J at hJL; linarith
  have hb := scaled_tail_accuracy hβ.le hJ0 hL.le hLK hs
  convert hb using 1
  dsimp [h,β]
  field_simp
  ring

theorem necessary_accuracy_field_hellinger_small {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    (hC : 129 ≤ C) (F : Field d → ProbabilityMeasure (Euc d))
    (hF : ∀ I ∈ allTimeEstimatorClass d d δ esc C,
      SqrtDiffusion.squaredHellinger I.target (F I.field : Measure (Euc d)) ≤ ε^2) :
    esc^2*Real.log ((d:ℝ)/(δ*ε)) ≤ 81920*ε^2 :=
  necessary_accuracy_pair_hellinger_small hd hδ hδ' hε hεsmall hC _ (fun _ hI => hI)
    (pairHellingerGuarantee_of_field_function F _ hF)

theorem necessary_accuracy_field_tv_small {d : ℕ} (hd : 1 ≤ d) {δ esc ε C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    (hC : 129 ≤ C) (F : Field d → ProbabilityMeasure (Euc d))
    (hF : ∀ I ∈ allTimeEstimatorClass d d δ esc C,
      SqrtDiffusion.totalVariationDistance I.target (F I.field : Measure (Euc d)) ≤ ε) :
    esc^2*Real.log (Real.exp 1*(d:ℝ)/δ) ≤ (10240/currentTailSmallWeight)*ε^2 :=
  necessary_accuracy_pair_tv_small hd hδ hδ' hε hεsmall hC _ (fun _ hI => hI)
    (pairTVGuarantee_of_field_function F _ hF)

end DiffusionLower.CurrentManuscript
