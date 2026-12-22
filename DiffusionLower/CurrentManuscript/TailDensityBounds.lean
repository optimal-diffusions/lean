import DiffusionLower.CurrentManuscript.TailDensity

/-! Uniform density-ratio bound in terms of the actual logarithmic span. -/

noncomputable section
open Set

namespace DiffusionLower.CurrentManuscript

theorem tailCoreNormalizer_lower {a R ell : ℝ} (hell : 0 < ell) (hspan : ell ≤ R-a) :
    ell/2 ≤ tailCoreNormalizer a R ell := by
  have hx : 1 ≤ (R-a)/ell := (le_div_iff₀ hell).mpr (by linarith)
  have he : 2 ≤ Real.exp ((R-a)/ell) := by linarith [Real.add_one_le_exp ((R-a)/ell)]
  have hinv : Real.exp (-(R-a)/ell) ≤ 1/2 := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/2)]
    norm_num
    exact he
  unfold tailCoreNormalizer
  nlinarith [mul_le_mul_of_nonneg_left hinv hell.le]

theorem tailScalarDensity_upper {a R ell β w y : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hella : ell ≤ a) (hspan : ell ≤ R-a)
    (hJ : 1 ≤ Real.log (R/a)) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) (hy : y ∈ Icc a R) :
    tailScalarDensity a R ell β w y ≤ 4/ell := by
  have hy0 := ha.trans_le hy.1
  have hZ := tailCoreNormalizer_pos haR hell
  have hZlow := tailCoreNormalizer_lower hell hspan
  have he : Real.exp (-(y-a)/ell) ≤ 1 := Real.exp_le_one_iff.mpr (by
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith [hy.1]
    · exact hell.le)
  have hcore : tailCoreDensity a R ell y ≤ 2/ell := by
    unfold tailCoreDensity
    apply (div_le_div_iff₀ hZ hell).mpr
    nlinarith [mul_le_mul_of_nonneg_right he hell.le]
  have hwb : 0 ≤ w*β := mul_nonneg (by linarith) hβ
  have hwb1 : w*β ≤ 1 := by nlinarith
  have hLam : w*β/Real.log (R/a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have ht : (w*β/Real.log (R/a))/y ≤ 1/ell :=
    (div_le_div_of_nonneg_right hLam hy0.le).trans
      (one_div_le_one_div_of_le hell (hella.trans hy.1))
  have hc0 := (tailCoreDensity_pos (y := y) haR hell).le
  have hc : (1-w*β)*tailCoreDensity a R ell y ≤ 2/ell :=
    (mul_le_of_le_one_left hc0 (by linarith)).trans hcore
  unfold tailScalarDensity
  calc
    _ ≤ 2/ell+1/ell := add_le_add hc ht
    _ = 3/ell := by ring
    _ ≤ 4/ell := div_le_div_of_nonneg_right (by norm_num) hell.le

theorem tailScalarDensity_lower {a R ell β w y : ℝ}
    (ha : 0 < a) (haR : a < R) (hell : 0 < ell) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) (hy : y ∈ Icc a R) :
    β/(Real.log (R/a)*R) ≤ tailScalarDensity a R ell β w y := by
  have hJ : 0 < Real.log (R/a) := Real.log_pos ((one_lt_div ha).mpr haR)
  have hy0 := ha.trans_le hy.1
  have hR0 := ha.trans haR
  have hc : 0 ≤ (1-w*β)*tailCoreDensity a R ell y := by
    apply mul_nonneg (by nlinarith) (tailCoreDensity_pos haR hell).le
  have hβw : β ≤ w*β := by nlinarith
  have ht : β/(Real.log (R/a)*R) ≤ (w*β/Real.log (R/a))/y := by
    rw [div_div]
    apply (div_le_div_of_nonneg_left hβ (mul_pos hJ hy0) (mul_le_mul_of_nonneg_left hy.2 hJ.le)).trans
    exact div_le_div_of_nonneg_right hβw (by positivity)
  exact ht.trans (le_add_of_nonneg_left hc)

theorem tailScalarDensity_uniform_ratio {a R β w u v : ℝ}
    (ha : 0 < a) (haR : a < R) (hJ : 1 ≤ Real.log (R/a))
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hlogβ : -Real.log β ≤ 2*Real.log (R/a))
    (hw : 1 ≤ w) (hw' : w ≤ 2) (hu : u ∈ Icc a R) (hv : v ∈ Icc a R) :
    tailScalarDensity a R (a/2) β w u ≤
      Real.exp (8*Real.log (R/a))*tailScalarDensity a R (a/2) β w v := by
  let J := Real.log (R/a)
  have hratio : 0 < R/a := div_pos (ha.trans haR) ha
  have hR : 0 < R := ha.trans haR
  have hRlarge : 2*a ≤ R := by
    have he : 2 ≤ Real.exp J := by dsimp only [J]; linarith [Real.add_one_le_exp (Real.log (R/a))]
    rw [Real.exp_log hratio] at he
    exact (le_div_iff₀ ha).mp he
  have hupper := tailScalarDensity_upper ha haR (show 0 < a/2 by positivity)
    (show a/2 ≤ a by linarith) (show a/2 ≤ R-a by linarith) hJ hβ.le hβ' hw hw' hu
  have hlower := tailScalarDensity_lower ha haR (show 0 < a/2 by positivity) hβ.le hβ' hw hw' hv
  have hp : 0 ≤ tailScalarDensity a R (a/2) β w v :=
    (tailScalarDensity_pos ha haR (by positivity) hβ.le hβ' hw hw' (ha.trans_le hv.1)).le
  have hC : 4*J*R/((a/2)*β) ≤ Real.exp (8*J) := by
    have hJpos : 0 < J := by dsimp only [J]; linarith
    have h8 : (8:ℝ) ≤ Real.exp (3*J) := by
      have he : 2 ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
      have hh : (2:ℝ)^3 ≤ (Real.exp J)^3 := pow_le_pow_left₀ (by norm_num) he 3
      have heq : Real.exp (3*J) = (Real.exp J)^3 := by
        change Real.exp ((3:ℕ)*J) = _
        rw [Real.exp_nat_mul]
      rw [heq]
      norm_num at hh ⊢
      exact hh
    have hJe : J ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have hβe : β⁻¹ ≤ Real.exp (2*J) := by
      rw [← Real.exp_log hβ, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr hlogβ
    have heR : R/a = Real.exp J := (Real.exp_log hratio).symm
    calc
      _ = 8*J*(R/a)*β⁻¹ := by field_simp; ring
      _ ≤ Real.exp (3*J)*Real.exp J*Real.exp J*Real.exp (2*J) := by
        rw [heR]
        gcongr
      _ = Real.exp (7*J) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlower (show 0 ≤ 4*J*R/((a/2)*β) by positivity)
  have hid : (4*J*R/((a/2)*β))*(β/(Real.log (R/a)*R)) = 4/(a/2) := by
    dsimp only [J]
    field_simp
  rw [hid] at hmul
  exact hupper.trans (hmul.trans (mul_le_mul_of_nonneg_right hC hp))

end DiffusionLower.CurrentManuscript
