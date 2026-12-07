import DiffusionLower.Ambiguity.FiniteMixture
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Bounded label tilts and the common physical score

The label centering hypothesis normalizes the tilted prior. It is automatic for
the balanced signs in the rare-pair construction. All scores below are the
actual physical `exactScore`, at every positive noise variance.
-/

open MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Ambiguity
noncomputable section

variable {ι : Type*} [Fintype ι] {d : ℕ}

structure LabelTilt (P : FiniteMixture ι d) where
  label : ι → ℝ
  bounded : ∀ i, |label i| ≤ 1
  centered : ∑ i, P.weight i * label i = 0

namespace LabelTilt

variable {P : FiniteMixture ι d} (L : LabelTilt P)

def tilted (α : ℝ) (hα : |α| ≤ 1 / 2) : FiniteMixture ι d where
  weight i := P.weight i * (1 + α * L.label i)
  weight_nonneg i := by
    have hb : |α * L.label i| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |α| * |L.label i| ≤ |α| * 1 := mul_le_mul_of_nonneg_left (L.bounded i) (abs_nonneg α)
        _ ≤ 1 / 2 := by simpa using hα
    exact mul_nonneg (P.weight_nonneg i) (by linarith [(abs_le.mp hb).1])
  weight_sum := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
      mul_left_comm (P.weight _) α]
    rw [P.weight_sum, L.centered]
    ring
  atom := P.atom

def labelMean (t : ℝ) (x : Euc d) : ℝ :=
  ∑ i, P.posteriorWeight t x i * L.label i

theorem abs_labelMean_le_one {t : ℝ} (ht : 0 < t) (x : Euc d) :
    |L.labelMean t x| ≤ 1 := by
  classical
  calc
    |L.labelMean t x| ≤ ∑ i, |P.posteriorWeight t x i * L.label i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, P.posteriorWeight t x i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (P.posteriorWeight_nonneg ht x i)]
      exact mul_le_of_le_one_right (P.posteriorWeight_nonneg ht x i) (L.bounded i)
    _ = 1 := P.posteriorWeight_sum ht x

theorem tiltFactor_pos {t : ℝ} (ht : 0 < t) (x : Euc d)
    {α : ℝ} (hα : |α| ≤ 1 / 2) : 0 < 1 + α * L.labelMean t x := by
  have hb : |α * L.labelMean t x| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |α| * |L.labelMean t x| ≤ |α| * 1 :=
        mul_le_mul_of_nonneg_left (L.abs_labelMean_le_one ht x) (abs_nonneg α)
      _ ≤ 1 / 2 := by simpa using hα
  linarith [(abs_le.mp hb).1]

theorem density_mul_labelMean {t : ℝ} (ht : 0 < t) (x : Euc d) :
    P.density t x * L.labelMean t x =
      ∑ i, P.weight i * gaussianKernel d t (x - P.atom i) * L.label i := by
  classical
  rw [labelMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold FiniteMixture.posteriorWeight
  field_simp [(P.density_pos ht x).ne']

theorem density_tilted {t : ℝ} (ht : 0 < t) (x : Euc d)
    (α : ℝ) (hα : |α| ≤ 1 / 2) :
    (L.tilted α hα).density t x = P.density t x * (1 + α * L.labelMean t x) := by
  classical
  calc
    _ = P.density t x + α *
        ∑ i, P.weight i * gaussianKernel d t (x - P.atom i) * L.label i := by
      simp only [FiniteMixture.density, tilted, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← L.density_mul_labelMean ht x]; ring

theorem posteriorWeight_tilted {t : ℝ} (ht : 0 < t) (x : Euc d)
    (α : ℝ) (hα : |α| ≤ 1 / 2) (i : ι) :
    (L.tilted α hα).posteriorWeight t x i =
      P.posteriorWeight t x i * (1 + α * L.label i) / (1 + α * L.labelMean t x) := by
  rw [FiniteMixture.posteriorWeight, L.density_tilted ht x]
  simp only [tilted, FiniteMixture.posteriorWeight]
  field_simp

/-- The vector conditional covariance of the bounded label and the signal. -/
def covariance (t : ℝ) (x : Euc d) : Euc d :=
  (∑ i, (P.posteriorWeight t x i * L.label i) • P.atom i) -
    L.labelMean t x • P.posteriorMean t x

theorem covariance_eq_centered (t : ℝ) (x : Euc d) :
    L.covariance t x =
      ∑ i, P.posteriorWeight t x i • ((L.label i - L.labelMean t x) • P.atom i) := by
  simp only [covariance, FiniteMixture.posteriorMean, smul_sub, sub_smul,
    smul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem posteriorMean_tilted_sub {t : ℝ} (ht : 0 < t) (x : Euc d)
    (α : ℝ) (hα : |α| ≤ 1 / 2) :
    (L.tilted α hα).posteriorMean t x - P.posteriorMean t x =
      (α / (1 + α * L.labelMean t x)) • L.covariance t x := by
  classical
  have hden := (L.tiltFactor_pos ht x hα).ne'
  have heq : (L.tilted α hα).posteriorMean t x =
      (1 + α * L.labelMean t x)⁻¹ •
        (P.posteriorMean t x + α •
          ∑ i, (P.posteriorWeight t x i * L.label i) • P.atom i) := by
    change (∑ i, (L.tilted α hα).posteriorWeight t x i • P.atom i) = _
    simp_rw [L.posteriorWeight_tilted ht x α hα]
    simp only [FiniteMixture.posteriorMean, Finset.smul_sum,
      ← Finset.sum_add_distrib, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [div_eq_inv_mul]
    module
  rw [heq, covariance]
  simp only [smul_add, smul_sub, smul_smul, div_eq_inv_mul]
  module_nf
  have hs2 : -1 + (1 + α * L.labelMean t x)⁻¹ =
      -(α * L.labelMean t x * (1 + α * L.labelMean t x)⁻¹) := by
    field_simp
    ring
  rw [hs2]

/-- Exact difference of the tilted and midpoint scores in the full ambient space. -/
theorem exactScore_sub {t : ℝ} (ht : 0 < t) (x : Euc d)
    (α : ℝ) (hα : |α| ≤ 1 / 2) :
    exactScore (L.tilted α hα).prior t x - exactScore P.prior t x =
      (α / (t * (1 + α * L.labelMean t x))) • L.covariance t x := by
  rw [(L.tilted α hα).exactScore_eq ht x, P.exactScore_eq ht x,
    ← smul_sub, sub_sub_sub_cancel_right, L.posteriorMean_tilted_sub ht x α hα, smul_smul]
  congr 1
  field_simp

theorem hasFDerivAt_labelMean {t : ℝ} (ht : 0 < t) (x : Euc d) :
    HasFDerivAt (L.labelMean t) ((toDual ℝ (Euc d)) (t⁻¹ • L.covariance t x)) x := by
  classical
  have hD := P.hasFDerivAt_density ht x
  have hgradD : gradient (P.density t) x =
      P.density t x • (t⁻¹ • (P.posteriorMean t x - x)) := by
    have he := P.exactScore_eq ht x
    unfold exactScore at he
    rw [show smoothedDensity P.prior t = P.density t from funext (P.smoothedDensity_eq t)] at he
    rw [← he, smul_smul, mul_inv_cancel₀ (P.density_pos ht x).ne', one_smul]
  have hD' := hD.differentiableAt.hasFDerivAt
  rw [← toDual_gradient, hgradD] at hD'
  have hInv := (hasDerivAt_inv (P.density_pos ht x).ne').comp_hasFDerivAt x hD'
  have hq (i : ι) : HasFDerivAt (fun y => P.posteriorWeight t y i)
      ((toDual ℝ (Euc d)) ((P.posteriorWeight t x i / t) • (P.atom i - P.posteriorMean t x))) x := by
    have hi :=
      ((hasFDerivAt_smoothedDensity_dirac ht (P.atom i) x).const_mul (P.weight i)).mul hInv
    simp only [smoothedDensity_dirac] at hi
    convert hi using 1
    · rfl
    · rw [map_smul, map_sub]
      simp only [map_smul, map_sub, smul_smul]
      simp only [FiniteMixture.posteriorWeight, Function.comp_apply, div_eq_inv_mul]
      field_simp
      module
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hq i).mul_const (L.label i))
  convert h using 1
  · rfl
  · simp only [covariance, map_sub, map_sum, map_smul, smul_sub,
      Finset.smul_sum, smul_smul, div_eq_inv_mul, Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    · rw [← Finset.sum_smul]
      congr 1
      simp only [labelMean, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem gradient_labelMean {t : ℝ} (ht : 0 < t) (x : Euc d) :
    t • gradient (L.labelMean t) x = L.covariance t x := by
  rw [HasGradientAt.gradient (L.hasFDerivAt_labelMean ht x), smul_smul,
    mul_inv_cancel₀ ht.ne', one_smul]

/-- Density-weighted score loss before integration. The factor two is uniform
over every bounded centered label tilt with `|α| ≤ 1/2`. -/
theorem pointwise_score_loss_le {t : ℝ} (ht : 0 < t) (x : Euc d)
    (α : ℝ) (hα : |α| ≤ 1 / 2) :
    t * ‖exactScore (L.tilted α hα).prior t x - exactScore P.prior t x‖ ^ 2 *
        (L.tilted α hα).density t x ≤
      2 * α ^ 2 / t * ‖L.covariance t x‖ ^ 2 * P.density t x := by
  have hf : 0 < 1 + α * L.labelMean t x := L.tiltFactor_pos ht x hα
  have hhalf : 1 / 2 ≤ 1 + α * L.labelMean t x := by
    have hb : |α * L.labelMean t x| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |α| * |L.labelMean t x| ≤ |α| * 1 :=
          mul_le_mul_of_nonneg_left (L.abs_labelMean_le_one ht x) (abs_nonneg α)
        _ ≤ 1 / 2 := by simpa using hα
    linarith [(abs_le.mp hb).1]
  rw [L.exactScore_sub ht x α hα, L.density_tilted ht x α hα,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have heq : t * (α / (t * (1 + α * L.labelMean t x))) ^ 2 * ‖L.covariance t x‖ ^ 2 *
      (P.density t x * (1 + α * L.labelMean t x)) =
      (α ^ 2 / t * ‖L.covariance t x‖ ^ 2 * P.density t x) /
        (1 + α * L.labelMean t x) := by
    field_simp
  rw [← mul_assoc t, heq, div_le_iff₀ hf]
  have hD := (P.density_pos ht x).le
  have hb : 0 ≤ α ^ 2 / t * ‖L.covariance t x‖ ^ 2 * P.density t x := by positivity
  rw [show 2 * α ^ 2 / t * ‖L.covariance t x‖ ^ 2 * P.density t x =
      2 * (α ^ 2 / t * ‖L.covariance t x‖ ^ 2 * P.density t x) by ring]
  calc
    _ = (2 * (α ^ 2 / t * ‖L.covariance t x‖ ^ 2 * P.density t x)) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num) hb)

theorem covariance_line (t : ℝ) (x : Euc d) (a : ι → ℝ) (e : Euc d)
    (ha : ∀ i, P.atom i = a i • e) :
    L.covariance t x =
      ((∑ i, P.posteriorWeight t x i * L.label i * a i) -
        L.labelMean t x * ∑ i, P.posteriorWeight t x i * a i) • e := by
  simp only [covariance, FiniteMixture.posteriorMean, ha, smul_smul,
    ← Finset.sum_smul, ← sub_smul]

/-- A genuine full-dimensional norm transfer for atoms lying on a unit line. -/
theorem norm_covariance_line (t : ℝ) (x : Euc d) (a : ι → ℝ) (e : Euc d)
    (ha : ∀ i, P.atom i = a i • e) (he : ‖e‖ = 1) :
    ‖L.covariance t x‖ =
      |(∑ i, P.posteriorWeight t x i * L.label i * a i) -
        L.labelMean t x * ∑ i, P.posteriorWeight t x i * a i| := by
  rw [L.covariance_line t x a e ha, norm_smul, he, mul_one, Real.norm_eq_abs]

end LabelTilt
end
end DiffusionLower.Ambiguity
