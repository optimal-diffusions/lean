import DiffusionLower.Revision20261203.PreprocessingExactFloorUniversal

/-! Explicit admissible scales for the repeated exact-score experiment.
The repetition count is fixed before dimension and preprocessing budget. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactParameters
open DiffusionLower DiffusionLower.Revision20261203

theorem six_exp_small {M : ℕ} (hM : 256≤M) : 6*exp (-(M:ℝ)/32)≤1/11 := by
  have he : (256:ℝ)≤exp 8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) exp_one_gt_two.le 8
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have hMR : (256:ℝ)≤M := by exact_mod_cast hM
  have hm : exp (-(M:ℝ)/32) ≤ (256:ℝ)⁻¹ := by
    calc
      _ ≤ exp (-8) := exp_le_exp.2 (by linarith)
      _ = (exp 8)⁻¹ := exp_neg 8
      _ ≤ _ := inv_anti₀ (by norm_num) he
  nlinarith

theorem polynomial_le_exp {n J : ℕ} (hn : 1≤n) (h : (2097152:ℝ)*((J:ℝ)+1)≤n) :
    (J:ℝ)*((n:ℝ)+2) ≤ exp ((n:ℝ)/512) := by
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have he := pow_div_factorial_le_exp ((n:ℝ)/512) (by positivity) 2
  norm_num at he
  have hp := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)
  have hJ0 := Nat.cast_nonneg (α:=ℝ) J
  have hn0 := Nat.cast_nonneg (α:=ℝ) n
  nlinarith

theorem repeated_scales {B : ℝ} (hB : 0<B) {n J N : ℕ}
    (hn : 65536≤n) (hDim : 17179869184*(2*B+1)≤(n:ℝ))
    (hPoly : (2097152:ℝ)*((J:ℝ)+1)≤n) (hN : (N:ℝ)≤exp ((n:ℝ)/512)) :
    let M := exactScoreFloorFamilySize n
    256≤M ∧ 4*(N*J*(n+2))≤M ∧
      (2*M:ℝ)≤(41/40:ℝ)^n ∧
      (4*M:ℝ)*exp (-(n:ℝ)/8)≤1/(256*B) ∧
      6*exp (-(M:ℝ)/32)≤1/11 := by
  intro M
  have hn1 : 1≤n := by omega
  have hnR : (65536:ℝ)≤n := by exact_mod_cast hn
  have hd128 : (128:ℝ)≤n := by linarith
  have hE := exactScoreFloor_large_dimension_exponential n (by positivity : 0<2*B) hn1 hDim
  have hP := polynomial_le_exp hn1 hPoly
  have hBudgetR : ((N*J*(n+2):ℕ):ℝ)≤exp ((n:ℝ)/256) := by
    push_cast
    calc
      (N:ℝ)*J*(n+2) ≤ exp ((n:ℝ)/512)*(J*(n+2)) := by nlinarith [mul_le_mul_of_nonneg_right hN (by positivity : 0≤(J:ℝ)*(n+2))]
      _ ≤ exp ((n:ℝ)/512)*exp ((n:ℝ)/512) := mul_le_mul_of_nonneg_left hP (exp_nonneg _)
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hBudget : ((N*J*(n+2):ℕ):ℝ≥0∞)+0≤ENNReal.ofReal (exp ((n:ℝ)/256)) := by
    rw [add_zero,← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hBudgetR
  obtain ⟨_h32,hCalendar,_hOld,hPack,hDecode,_hDebit⟩ :=
    exactScoreFamily_concrete_scales (by positivity : 0<2*B) hd128 hE hBudget
  have hM : 256≤M := by
    apply Nat.le_floor
    have he := add_one_le_exp ((n:ℝ)/128)
    change (256:ℝ)≤exp ((n:ℝ)/128)
    linarith
  refine ⟨hM,by omega,hPack,?_,six_exp_small hM⟩
  calc
    (4*M:ℝ)*exp (-(n:ℝ)/8) = 2*((2*M:ℝ)*exp (-(n:ℝ)/8)) := by ring
    _ ≤ 2*(1/(256*(2*B))) := mul_le_mul_of_nonneg_left hDecode (by norm_num)
    _ = _ := by ring

end SqrtDiffusion.CurrentMatching.ExactParameters
