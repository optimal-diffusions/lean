import DiffusionLower.CurrentManuscript.TailPairedPair
import DiffusionLower.CurrentManuscript.TailParameters

/-! A shortened tail span retains both spatial bounds at exponentially small accuracy. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

theorem short_tail_parameters {d J ε : ℝ} (hd : 1 ≤ d) (hJ : 64 ≤ J)
    (hε : 0 < ε) (hε' : ε ≤ Real.exp (-2*J)) :
    let β := Real.exp (-2*J)
    let R := Real.exp J/4
    let h := 64*ε*Real.exp J
    0 < β ∧ β ≤ Real.exp (-64) ∧ β ≤ 1/4 ∧
      (1:ℝ)/4 < R ∧ R ≤ Real.sqrt (d/(4*β)) ∧
      Real.log (R/((1:ℝ)/4))=J ∧ -Real.log β=2*J ∧
      0 ≤ h ∧ h ≤ 1 ∧ h^2*β=4096*ε^2 := by
  let β := Real.exp (-2*J)
  let R := Real.exp J/4
  let h := 64*ε*Real.exp J
  have hJ0 : 0 < J := by linarith
  have hβ : 0 < β := Real.exp_pos _
  have hβsmall : β ≤ Real.exp (-64) := Real.exp_le_exp.mpr (by linarith)
  have hβ' : β ≤ 1/4 := by
    apply hβsmall.trans
    rw [Real.exp_neg,one_div]
    apply (inv_le_inv₀ (Real.exp_pos 64) (by norm_num : (0:ℝ)<4)).mpr
    linarith [Real.add_one_le_exp 64]
  have hR : (1:ℝ)/4 < R := by
    have hh := Real.one_lt_exp_iff.mpr hJ0
    dsimp [R]
    linarith
  have hcancel : (Real.exp J)^2*β=1 := by
    dsimp [β]
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 1
    ring
  have hmoment : R ≤ Real.sqrt (d/(4*β)) := by
    apply (Real.le_sqrt (by positivity : 0 ≤ R) (by positivity : 0 ≤ d/(4*β))).mpr
    apply (le_div_iff₀ (by positivity : 0 < 4*β)).mpr
    dsimp [R]
    nlinarith [hcancel]
  have hlogR : Real.log (R/((1:ℝ)/4))=J := by
    dsimp [R]
    rw [show Real.exp J/4/((1:ℝ)/4)=Real.exp J by ring,Real.log_exp]
  have hlogβ : -Real.log β=2*J := by dsimp [β]; rw [Real.log_exp]; ring
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hexp : Real.exp (-J) ≤ 1/64 := by
    rw [Real.exp_neg,one_div]
    apply (inv_le_inv₀ (Real.exp_pos J) (by norm_num : (0:ℝ)<64)).mpr
    linarith [Real.add_one_le_exp J]
  have hh1 : h ≤ 1 := by
    have hc := mul_le_mul_of_nonneg_right hε' (Real.exp_pos J).le
    rw [← Real.exp_add,show -2*J+J=-J by ring] at hc
    dsimp [h]
    nlinarith
  have hmass : h^2*β=4096*ε^2 := by
    dsimp [h]
    calc
      _ = 4096*ε^2*((Real.exp J)^2*β) := by ring
      _ = _ := by rw [hcancel]; ring
  exact ⟨hβ,hβsmall,hβ',hR,hmoment,hlogR,hlogβ,hh,hh1,hmass⟩

theorem necessary_accuracy_paired_short_span {d : ℕ} (hd : 1 ≤ d) {J esc ε : ℝ}
    (hJ : 64 ≤ J) (hJd : J ≤ d) (hε : 0 < ε) (hε' : ε ≤ Real.exp (-2*J))
    (S : Set (Input d d 1 esc)) (hClass : allTimeBothScoresClass d d 1 esc 258 ⊆ S)
    (hG : PairHellingerGuarantee S ε) : esc^2*J ≤ 20480*ε^2 := by
  let β := Real.exp (-2*J)
  let R := Real.exp J/4
  let h := 64*ε*Real.exp J
  have hp := short_tail_parameters (by exact_mod_cast hd : (1:ℝ) ≤ d) hJ hε hε'
  obtain ⟨hβ,hβsmall,hβ',haR,hR,hlog,hlogβ,hh,hh1,hmass⟩ := hp
  have haR' : Real.sqrt (1:ℝ)/4 < R := by simpa using haR
  have hlog' : Real.log (R/(Real.sqrt (1:ℝ)/4))=J := by simpa only [Real.sqrt_one] using hlog
  have hJ' : 1 ≤ Real.log (R/(Real.sqrt (1:ℝ)/4)) := by rw [hlog']; linarith
  have hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt (1:ℝ)/4)) := by rw [hlog',hlogβ]
  have hs := necessary_accuracy_paired_hellinger_of_tail hd (by norm_num : (0:ℝ)<1) (by norm_num)
    haR' hβ hβ' hR hJ' hh hh1 hβsmall hspan (hlog'.trans_le hJd) hε.le
    (by rw [hmass]; nlinarith [sq_pos_of_pos hε] : 3072*ε^2 < h^2*β) S hClass hG
  rw [hlog'] at hs
  have hb := (lt_div_iff₀ (by linarith : 0 < J)).mp
    (show esc^2 < 5*h^2*β/J by convert hs using 1; ring)
  change h^2*β=4096*ε^2 at hmass
  rw [show 5*h^2*β=5*(h^2*β) by ring,hmass] at hb
  linarith

end DiffusionLower.CurrentManuscript
