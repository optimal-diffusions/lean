import DiffusionLower.CurrentManuscript.TailAccuracyCalibration

/-! The literal logarithmic necessary-accuracy rates in the small-accuracy range. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

theorem necessary_accuracy_hellinger_small {d : ℕ} (hd : 1 ≤ d) {δ esc ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hClass : allTimeScoreClass d d δ esc ⊆ S)
    (hacc : positiveSquaredHellingerOn A μ S ≤ ε^2) :
    esc^2*Real.log ((d:ℝ)/(δ*ε)) ≤ 81920*ε^2 := by
  let β := 4096*ε^2
  let R := currentTailRadius d β
  let J := currentTailSpan d δ β
  let L := Real.log ((d:ℝ)/(δ*ε))
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hβ,hβsmall,hL,hJL⟩ := small_hellinger_tail_parameters hdR hδ hδ' hε hεsmall
  obtain ⟨haR,hJ,hspan,hβ'⟩ := currentTailSpan_gates hdR hδ hδ' hβ hβsmall
  have hsep : 3072*ε^2 < (1:ℝ)^2*β := by dsimp [β]; nlinarith [sq_pos_of_pos hε]
  have hh := necessary_accuracy_hellinger_of_tail hd hδ hδ' haR hβ hβ' le_rfl hJ
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 1) hβsmall hspan hε.le hsep A μ S hClass hacc
  have hEsc : esc^2 < 5*β/J := by
    change esc^2 < 5*(1:ℝ)^2*(β/J) at hh
    convert hh using 1
    ring
  have hJ0 : 0 < J := by change 1 ≤ J at hJ; linarith
  have hratio : L/J ≤ 4 := (div_le_iff₀ hJ0).mpr (by change L/4 ≤ J at hJL; linarith)
  calc
    _ ≤ (5*β/J)*L := mul_le_mul_of_nonneg_right hEsc.le hL.le
    _ = (5*β)*(L/J) := by ring
    _ ≤ (5*β)*4 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by dsimp [β]; ring

theorem necessary_accuracy_tv_small {d : ℕ} (hd : 1 ≤ d) {δ esc ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hClass : allTimeScoreClass d d δ esc ⊆ S)
    (hacc : positiveTVOn A μ S ≤ ε) :
    esc^2*Real.log (Real.exp 1*(d:ℝ)/δ) ≤ (10240/currentTailSmallWeight)*ε^2 := by
  let β := currentTailSmallWeight
  let R := currentTailRadius d β
  let J := currentTailSpan d δ β
  let L := Real.log (Real.exp 1*(d:ℝ)/δ)
  let h := 32*ε/β
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hβ : 0 < β := currentTailSmallWeight_pos
  obtain ⟨haR,hJ,hspan,hβ'⟩ := currentTailSpan_gates hdR hδ hδ' hβ le_rfl
  obtain ⟨hh,hh1,hsep,hL,hJL⟩ := small_tv_tail_parameters hdR hδ hδ' hε hεsmall
  have hE := necessary_accuracy_tv_of_tail hd hδ hδ' haR hβ hβ' le_rfl hJ hh hh1 le_rfl hspan
    hsep A μ S hClass hacc
  have hEsc : esc^2 < 5*h^2*β/J := by
    change esc^2 < 5*h^2*(β/J) at hE
    convert hE using 1
    ring
  have hJ0 : 0 < J := by change 1 ≤ J at hJ; linarith
  have hratio : L/J ≤ 2 := (div_le_iff₀ hJ0).mpr (by change L/2 ≤ J at hJL; linarith)
  calc
    _ ≤ (5*h^2*β/J)*L := mul_le_mul_of_nonneg_right hEsc.le hL.le
    _ = (5*h^2*β)*(L/J) := by ring
    _ ≤ (5*h^2*β)*2 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by dsimp [h,β]; field_simp; ring

end DiffusionLower.CurrentManuscript
