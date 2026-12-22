import DiffusionLower.CurrentManuscript.TailLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Pointwise density estimates for the actual smooth-core tail law. -/

noncomputable section
open Set

namespace DiffusionLower.CurrentManuscript

def tailScalarDensity (a R ell β w y : ℝ) : ℝ :=
  (1-w*β)*tailCoreDensity a R ell y + (w*β/Real.log (R/a))/y

theorem continuousOn_tailScalarDensity {a R ell β w : ℝ} (ha : 0 < a) :
    ContinuousOn (tailScalarDensity a R ell β w) (Icc a R) := by
  apply ContinuousOn.add
  · unfold tailCoreDensity
    fun_prop
  · exact continuousOn_const.div continuousOn_id (fun y hy => (ha.trans_le hy.1).ne')

theorem tailCoreDensity_pos {a R ell y : ℝ} (haR : a < R) (hell : 0 < ell) :
    0 < tailCoreDensity a R ell y :=
  div_pos (Real.exp_pos _) (tailCoreNormalizer_pos haR hell)

theorem tailCoreDensity_ratio {a R ell u v : ℝ} :
    tailCoreDensity a R ell u = Real.exp ((v-u)/ell)*tailCoreDensity a R ell v := by
  unfold tailCoreDensity
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

theorem reciprocal_density_ratio {ell u v : ℝ} (hell : 0 < ell) (hu : ell ≤ u)
    (hv : 0 < v) :
    1/u ≤ Real.exp (|u-v|/ell)/v := by
  have hu0 : 0 < u := hell.trans_le hu
  have hnum : v-u ≤ |u-v| := by rw [abs_sub_comm]; exact le_abs_self _
  have hh : (v-u)/u ≤ |u-v|/ell :=
    (div_le_div_of_nonneg_right hnum hu0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hell hu)
  have hexp := Real.add_one_le_exp (|u-v|/ell)
  apply (le_div_iff₀ hv).mpr
  have hid : (1/u)*v = 1+(v-u)/u := by field_simp; ring
  rw [hid]
  linarith

theorem tailScalarDensity_pos {a R ell β w y : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) (hy : 0 < y) :
    0 < tailScalarDensity a R ell β w y := by
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  have hcoef : 0 < 1-w*β := by nlinarith
  have htail : 0 ≤ (w*β/Real.log (R/a))/y := by positivity
  exact add_pos_of_pos_of_nonneg (mul_pos hcoef (tailCoreDensity_pos haR hell)) htail

theorem tailScalarDensity_ratio {a R ell β w u v : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hella : ell ≤ a)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/4) (hw : 1 ≤ w) (hw' : w ≤ 2)
    (hu : u ∈ Icc a R) (hv : v ∈ Icc a R) :
    tailScalarDensity a R ell β w u ≤
      Real.exp (|u-v|/ell)*tailScalarDensity a R ell β w v := by
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  have hcoef : 0 ≤ 1-w*β := by nlinarith
  have htail : 0 ≤ w*β/Real.log (R/a) := by positivity
  have hcore : tailCoreDensity a R ell u ≤ Real.exp (|u-v|/ell)*tailCoreDensity a R ell v := by
    rw [tailCoreDensity_ratio]
    apply mul_le_mul_of_nonneg_right _ (tailCoreDensity_pos haR hell).le
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hell.le
    rw [abs_sub_comm]
    exact le_abs_self _
  have hrec := reciprocal_density_ratio hell (hella.trans hu.1) (ha.trans_le hv.1)
  have hh := add_le_add (mul_le_mul_of_nonneg_left hcore hcoef)
    (mul_le_mul_of_nonneg_left hrec htail)
  unfold tailScalarDensity
  convert hh using 1 <;> ring

theorem tailScalarDensity_midpoint_ratio {a R ell β w u z : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hella : ell ≤ a)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1/4) (hw : 1 ≤ w) (hw' : w ≤ 2)
    (hu : u ∈ Icc a R) (hz : z ∈ Icc a R) :
    tailScalarDensity a R ell β w u ≤ Real.exp (|u-z|/(2*ell))*
      tailScalarDensity a R ell β w ((u+z)/2) := by
  have hv : (u+z)/2 ∈ Icc a R := ⟨by linarith [hu.1, hz.1], by linarith [hu.2, hz.2]⟩
  have hh := tailScalarDensity_ratio ha haR hell hella hβ hβ' hw hw' hu hv
  have he : |u-(u+z)/2|/ell = |u-z|/(2*ell) := by
    rw [show u-(u+z)/2 = (u-z)/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  simpa only [he] using hh

end DiffusionLower.CurrentManuscript
