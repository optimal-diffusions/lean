import DiffusionLower.CurrentManuscript.TailIntrinsicGeometry
import DiffusionLower.CurrentManuscript.TailAccuracyCalibration

/-! The intrinsic tail endpoint is capped before constructing either prior. -/

noncomputable section
open MeasureTheory Set
namespace DiffusionLower.CurrentManuscript

def currentTailCappedRadius (d δ β k : ℝ) : ℝ :=
  min (currentTailRadius d β) (Real.sqrt δ/4*Real.exp (k/4))

theorem currentTailCappedSpan_eq {d δ β k : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hβ : 0 < β) :
    Real.log (currentTailCappedRadius d δ β k/(Real.sqrt δ/4))=
      min (currentTailSpan d δ β) (k/4) := by
  have ha : 0 < Real.sqrt δ/4 := by positivity
  have hmax : 0 < currentTailRadius d β := Real.sqrt_pos.mpr (by positivity)
  have hlog : Real.log ((Real.sqrt δ/4*Real.exp (k/4))/(Real.sqrt δ/4))=k/4 := by
    rw [mul_div_cancel_left₀ _ ha.ne',Real.log_exp]
  by_cases hh : currentTailRadius d β ≤ Real.sqrt δ/4*Real.exp (k/4)
  · rw [currentTailCappedRadius,min_eq_left hh]
    apply (min_eq_left _).symm
    have hl := Real.log_le_log (div_pos hmax ha) (div_le_div_of_nonneg_right hh ha.le)
    rwa [hlog] at hl
  · have hh' := le_of_not_ge hh
    rw [currentTailCappedRadius,min_eq_right hh',hlog]
    apply (min_eq_right _).symm
    have hl := Real.log_le_log (div_pos (by positivity) ha) (div_le_div_of_nonneg_right hh' ha.le)
    rwa [hlog] at hl

theorem currentTailCapped_gates {d δ β k : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hk : 512 ≤ k) (hβ : 0 < β) (hβsmall : β ≤ Real.exp (-64))
    (hfloor : Real.exp (-k/8) ≤ β) :
    let R := currentTailCappedRadius d δ β k
    let J := Real.log (R/(Real.sqrt δ/4))
    Real.sqrt δ/4 < R ∧ R ≤ Real.sqrt (d/(4*β)) ∧ 1 ≤ J ∧
      -Real.log β ≤ 2*J ∧ β ≤ 1/4 ∧ J ≤ k/4 ∧
      1+Real.log (1+R/Real.sqrt δ) ≤ k := by
  let R := currentTailCappedRadius d δ β k
  let J := Real.log (R/(Real.sqrt δ/4))
  have hd0 : 0 < d := by linarith
  have ha : 0 < Real.sqrt δ/4 := by positivity
  have hR0 : 0 < R := lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hspan := currentTailCappedSpan_eq hd0 hδ hβ (k := k)
  change J=min (currentTailSpan d δ β) (k/4) at hspan
  have gates := currentTailSpan_gates hd hδ hδ' hβ hβsmall
  have hlogsmall : 64 ≤ -Real.log β := by
    have hh := Real.log_le_log hβ hβsmall
    rw [Real.log_exp] at hh
    linarith
  have hlogfloor : -Real.log β ≤ k/8 := by
    have hh := Real.log_le_log (Real.exp_pos (-k/8)) hfloor
    rw [Real.log_exp] at hh
    linarith
  have hJlower : -Real.log β/2 ≤ J := by
    rw [hspan]
    apply le_min (by linarith [gates.2.2.1])
    linarith
  have hJ1 : 1 ≤ J := by linarith
  have haR : Real.sqrt δ/4 < R := by
    have hh : Real.log (Real.sqrt δ/4) < Real.log R := by
      dsimp [J] at hJ1
      rw [Real.log_div hR0.ne' ha.ne'] at hJ1
      linarith
    exact (Real.log_lt_log_iff ha hR0).mp hh
  have hJcap : J ≤ k/4 := by rw [hspan]; exact min_le_right _ _
  have hRcap : R ≤ Real.sqrt δ/4*Real.exp (k/4) := min_le_right _ _
  have hcover : 1+Real.log (1+R/Real.sqrt δ) ≤ k := by
    have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hrat : R/Real.sqrt δ ≤ Real.exp (k/4)/4 := by
      apply (div_le_iff₀ hs).mpr
      nlinarith
    have hx : 2 ≤ Real.exp (k/4) := by linarith [Real.add_one_le_exp (k/4)]
    have heq : (Real.exp (k/4))^2=Real.exp (k/2) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    have hbound : 1+R/Real.sqrt δ ≤ Real.exp (k/2) := by nlinarith
    have hl := Real.log_le_log (by positivity : 0 < 1+R/Real.sqrt δ) hbound
    rw [Real.log_exp] at hl
    linarith
  exact ⟨haR,min_le_left _ _,hJ1,by change -Real.log β ≤ 2*J; linarith,gates.2.2.2,hJcap,hcover⟩

end DiffusionLower.CurrentManuscript
