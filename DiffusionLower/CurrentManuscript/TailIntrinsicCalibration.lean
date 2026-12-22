import DiffusionLower.CurrentManuscript.TailIntrinsicParameters

/-! Floor and capped-radius arithmetic for the literal intrinsic tail pair. -/

noncomputable section
namespace DiffusionLower.CurrentManuscript

theorem intrinsic_hellinger_parameters {d δ ε k : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hk : 512 ≤ k) (hε : 0 < ε) (hεsmall : ε ≤ currentTailAccuracyThreshold) :
    let β := max (4096*ε^2) (Real.exp (-k/8))
    let h := 64*ε/Real.sqrt β
    let J := Real.log (currentTailCappedRadius d δ β k/(Real.sqrt δ/4))
    0 < β ∧ β ≤ Real.exp (-64) ∧ Real.exp (-k/8) ≤ β ∧
      0 ≤ h ∧ h ≤ 1 ∧ h^2*β=4096*ε^2 ∧
      0 < Real.log (d/(δ*ε)) ∧ min k (Real.log (d/(δ*ε)))/16 ≤ J := by
  let β := max (4096*ε^2) (Real.exp (-k/8))
  let h := 64*ε/Real.sqrt β
  let L := Real.log (d/(δ*ε))
  obtain ⟨hraw,hrawsmall,hL,hrawJ⟩ := small_hellinger_tail_parameters hd hδ hδ' hε hεsmall
  have hβ : 0 < β := lt_of_lt_of_le hraw (le_max_left _ _)
  have hfloorSmall : Real.exp (-k/8) ≤ Real.exp (-64) := Real.exp_le_exp.mpr (by linarith)
  have hβsmall : β ≤ Real.exp (-64) := max_le hrawsmall hfloorSmall
  have hfloor : Real.exp (-k/8) ≤ β := le_max_right _ _
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hnum : 64*ε ≤ Real.sqrt β := by
    apply (Real.le_sqrt (by positivity) hβ.le).mpr
    have hh : 4096*ε^2 ≤ β := le_max_left _ _
    nlinarith
  have hh1 : h ≤ 1 := (div_le_one hs).mpr hnum
  have hmass : h^2*β=4096*ε^2 := by
    dsimp [h]
    rw [div_pow,Real.sq_sqrt hβ.le]
    field_simp
    ring
  have hd0 : 0 < d := by linarith
  have hD : 0 ≤ Real.log (d/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hminL : min k L ≤ L := min_le_right _ _
  have hminK : min k L ≤ k := min_le_left _ _
  have hJmax : min k L/16 ≤ currentTailSpan d δ β := by
    by_cases hb : Real.exp (-k/8) ≤ 4096*ε^2
    · have heq : β=4096*ε^2 := max_eq_left hb
      rw [heq]
      change L/4 ≤ currentTailSpan d δ (4096*ε^2) at hrawJ
      change 0 < L at hL
      linarith
    · have heq : β=Real.exp (-k/8) := max_eq_right (le_of_not_ge hb)
      rw [currentTailSpan_eq hd0 hδ hβ,heq,Real.log_exp]
      have hlog2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
      linarith
  refine ⟨hβ,hβsmall,hfloor,hh,hh1,hmass,hL,?_⟩
  rw [currentTailCappedSpan_eq hd0 hδ hβ]
  exact le_min hJmax (by linarith)

theorem intrinsic_tv_span {d δ k : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (_hk : 512 ≤ k) :
    min k (Real.log (Real.exp 1*d/δ))/4 ≤
      Real.log (currentTailCappedRadius d δ currentTailSmallWeight k/(Real.sqrt δ/4)) := by
  have hd0 : 0 < d := by linarith
  have hD : 0 ≤ Real.log (d/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hb := currentTailSmallWeight_pos
  rw [currentTailCappedSpan_eq hd0 hδ hb]
  apply le_min
  · rw [currentTailSpan_eq hd0 hδ hb,currentTailSmallWeight,Real.log_exp,log_physical_tv_scale hd0 hδ]
    have hmin := min_le_right k (Real.log (Real.exp 1*d/δ))
    rw [log_physical_tv_scale hd0 hδ] at hmin
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  · have hmin := min_le_left k (Real.log (Real.exp 1*d/δ))
    linarith

end DiffusionLower.CurrentManuscript
