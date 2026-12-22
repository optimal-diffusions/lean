import DiffusionLower.Revision20261203.PreprocessingExactFloorConstants
import DiffusionLower.Revision20261203.PreprocessingGaussianBox
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Concrete exponential window for the absolute fresh floor. The exact
offline cap is large because the original hard family has exponentially
many well-separated pairs, not because of storage limitations. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1500000

theorem exactScoreOfflineCap_lower_real {M d : ℕ} (hJ : 8*(d+1)≤M) :
    (M:ℝ)/(16*((d:ℝ)+1))≤exactScoreOfflineCap M d := by
  let a := 8*(d+1)
  let j := exactScoreOfflineCap M d
  let q := M%a
  have ha : 0<a := by unfold a; positivity
  have hJ1 : 1≤j := exactScoreOfflineCap_positive hJ
  have hQ : q<a := Nat.mod_lt _ ha
  have hDecomp : a*j+q=M := Nat.div_add_mod _ _
  have hC : a≤a*j := by simpa only [mul_one] using Nat.mul_le_mul_left a hJ1
  have hM : M≤2*(a*j) := by omega
  have H : (M:ℝ)≤2*((a:ℝ)*(j:ℝ)) := by exact_mod_cast hM
  unfold a at H; push_cast at H
  apply (div_le_iff₀ (by positivity : 0<16*((d:ℝ)+1))).2
  linarith only [H]

def exactScoreFloorFamilySize (d : ℕ) : ℕ := ⌊exp ((d:ℝ)/128)⌋₊

theorem exactScoreFamily_exp_bounds (d : ℕ) (hd : (128:ℝ)≤d) :
    (exp ((d:ℝ)/128))/2≤exactScoreFloorFamilySize d ∧
      (exactScoreFloorFamilySize d:ℝ)≤exp ((d:ℝ)/128) := by
  have hE : 2≤exp ((d:ℝ)/128) := exp_one_gt_two.le.trans (exp_le_exp.2 (by linarith only [hd]))
  have hU := Nat.floor_le (exp_nonneg ((d:ℝ)/128))
  have hL := (Nat.lt_floor_add_one (exp ((d:ℝ)/128))).le
  exact ⟨by unfold exactScoreFloorFamilySize; linarith only [hE,hL],hU⟩

theorem exactScoreFloorFamily_packing (d : ℕ) (hd : (128:ℝ)≤d) :
    (2*exactScoreFloorFamilySize d:ℝ)≤(41/40:ℝ)^d := by
  have hL : (1:ℝ)/41≤log (41/40:ℝ) := by
    have H := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<40/41)
    have hEq : (40/41:ℝ)=(41/40:ℝ)⁻¹ := by norm_num
    rw [hEq,log_inv] at H
    linarith only [H]
  have hE : 2≤exp ((d:ℝ)/128) := exp_one_gt_two.le.trans (exp_le_exp.2 (by linarith only [hd]))
  calc
    _ ≤ 2*exp ((d:ℝ)/128) :=
      mul_le_mul_of_nonneg_left (exactScoreFamily_exp_bounds d hd).2 (by norm_num)
    _ ≤ exp ((d:ℝ)/128)*exp ((d:ℝ)/128) :=
      mul_le_mul_of_nonneg_right hE (exp_nonneg _)
    _ = exp ((d:ℝ)/64) := by rw [← exp_add]; congr 1; ring
    _ ≤ exp ((d:ℝ)*log (41/40:ℝ)) :=
      exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) d),hd])
    _ = _ := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<41/40)]

theorem exactScoreFamily_concrete_scales {d N : ℕ} {B : ℝ} (hB : 0<B) (hd : (128:ℝ)≤d)
    (hD : 65536*(B+1)*((d:ℝ)+1)≤exp ((d:ℝ)/256))
    {P : ℝ≥0∞} (hBudget : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp ((d:ℝ)/256))) :
    let M := exactScoreFloorFamilySize d
    32≤M ∧ 8*N≤M ∧ 8*(d+1)≤M ∧
      (2*M:ℝ)≤(41/40:ℝ)^d ∧
      (2*M:ℝ)*exp (-(d:ℝ)/8)≤1/(256*B) ∧
      P/(exactScoreOfflineCap M d:ℝ≥0∞)≤ENNReal.ofReal (1/(2048*B)) := by
  intro M
  let D : ℝ := d
  let X := exp (D/256)
  let e := exp (D/128)
  have hX0 : 0<X := exp_pos _
  have hX : X^2=e := by unfold X e; rw [pow_two,← exp_add]; congr 1; ring
  have hd0 : 0<D := by unfold D; positivity
  have hD0 : 65536*(B+1)*(D+1)≤X := hD
  have hBd := exactScoreFamily_exp_bounds d hd
  have hML : X^2/2≤(M:ℝ) := hX.symm ▸ hBd.1
  have hMU : (M:ℝ)≤e := hBd.2
  have Hd : 1≤D+1 := by linarith only [hd0]
  have HX : 65536*(D+1)≤X :=
    (show 65536*(D+1)≤65536*(B+1)*(D+1) by
      nlinarith only [mul_nonneg hB.le (show 0≤D+1 by positivity)]).trans hD0
  have h1 : 65536≤X := (show 65536≤65536*(D+1) by linarith only [Hd]).trans HX
  have hMX : 16*X≤(M:ℝ) :=
    (show 16*X≤X^2/2 by nlinarith only [mul_le_mul_of_nonneg_right h1 hX0.le]).trans hML
  have hM32 : 32≤M := by exact_mod_cast (show (32:ℝ)≤M by linarith only [h1,hMX])
  have hJ : 8*(d+1)≤M := by
    have H : 8*(D+1)≤(M:ℝ) := by linarith only [Hd,HX,hMX]
    unfold D at H
    exact_mod_cast H
  have hN : 8*N≤M := by
    have H : (N:ℝ≥0∞)≤ENNReal.ofReal X := (le_self_add).trans hBudget
    have J : (N:ℝ)≤X := by
      apply (ENNReal.ofReal_le_ofReal_iff hX0.le).1
      rw [ENNReal.ofReal_natCast]
      exact H
    exact_mod_cast (show 8*(N:ℝ)≤M by linarith only [J,hMX,hX0])
  have hDecode : (2*M:ℝ)*exp (-(d:ℝ)/8)≤1/(256*B) := by
    have hXB : 512*B≤X := by
      have H := mul_le_mul_of_nonneg_left Hd (show 0≤65536*(B+1) by positivity)
      nlinarith only [H,hD0,hB]
    calc
      _ ≤ 2*e*exp (-D/8) := by unfold D; gcongr
      _ = 2*exp (-(15*D/128)) := by unfold e; rw [mul_assoc,← exp_add]; congr 2; ring
      _ ≤ 2*X⁻¹ := by
        unfold X
        rw [← exp_neg]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith only [hd0])) (by norm_num)
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ hX0 (by positivity)).2
        linarith only [hXB]
  have hCap := exactScoreOfflineCap_lower_real hJ
  have hp : P≤ENNReal.ofReal X := (le_add_self).trans hBudget
  have hCap0 : 0<(exactScoreOfflineCap M d:ℝ) := by exact_mod_cast exactScoreOfflineCap_positive hJ
  have hTar : X/(exactScoreOfflineCap M d:ℝ)≤1/(2048*B) := by
    apply (div_le_div_iff₀ hCap0 (by positivity)).2
    have hCap' : (M:ℝ)≤(exactScoreOfflineCap M d:ℝ)*(16*(D+1)) :=
      (div_le_iff₀ (by positivity : 0<16*(D+1))).1 hCap
    have hD' : 65536*B*(D+1)≤X :=
      (show 65536*B*(D+1)≤65536*(B+1)*(D+1) by nlinarith only [Hd]).trans hD0
    have hProd := mul_le_mul_of_nonneg_right hD' hX0.le
    have H : (X*(2048*B))*(16*(D+1))≤(exactScoreOfflineCap M d:ℝ)*(16*(D+1)) := by
      nlinarith only [hCap',hML,hProd]
    simpa only [one_mul] using (mul_le_mul_iff_right₀ (by positivity : 0<16*(D+1))).1 (by simpa only [mul_comm (16*(D+1))] using H)
  refine ⟨hM32,hN,hJ,exactScoreFloorFamily_packing d hd,hDecode,?_⟩
  have H : P/(exactScoreOfflineCap M d:ℝ≥0∞)≤ENNReal.ofReal X/(exactScoreOfflineCap M d:ℝ≥0∞) := by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' hp le_rfl
  refine H.trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_div_of_pos hCap0]
  exact ENNReal.ofReal_le_ofReal hTar

end
end DiffusionLower.Revision20261203
