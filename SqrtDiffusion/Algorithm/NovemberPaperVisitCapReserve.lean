import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical cap's dimension and confidence inequalities hold together
with a polynomially calibrated source step. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem paper_visit_cap_confidence_reserves {I : ℝ} (hI : 0 < I) :
    ∃ Cstar : ℝ, 512 ≤ Cstar ∧ ∀ {C : ℝ}, Cstar ≤ C →
      ∃ A : ℕ, ∃ CM : ℝ, 0 < CM ∧ 4000000*C ≤ (A:ℝ) ∧
        ∀ {ch L D : ℝ}, 0 < ch → 1 ≤ L → 0 ≤ D → D ≤ 2*Real.exp L →
          1/ch ≤ I*C^3 → ch ≤ ((1/16200000:ℝ)^2)/C^2 →
          C*ch ≤ (1/16200000:ℝ)^2 ∧
          Real.log (60000000*(C*D)^2) ≤ C*L ∧
          Real.log (52*(2*C/ch+1)) ≤ C-5 ∧
          194560000000000*(2*(A:ℝ)+3) ≤ CM*ch := by
  let K := max 0 (Real.log (52*(2*I+1)))
  let Q := max 0 (Real.log 240000000)
  refine ⟨max 512 (max (2*(K+5)) (2*(Q+2))), le_max_left _ _, ?_⟩
  intro C hC
  have h512 : 512 ≤ C := (le_max_left _ _).trans hC
  have hK : 2*(K+5) ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hC)
  have hQ : 2*(Q+2) ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hC)
  have hCp : 0 < C := by linarith only [h512]
  have hCone : 1 ≤ C := by linarith only [h512]
  have hlogCpos : 0 ≤ Real.log C := Real.log_nonneg hCone
  have hlogC : 4*Real.log C ≤ C/2 := by
    have hroot : 16 ≤ Real.sqrt C := (Real.le_sqrt (by norm_num) hCp.le).mpr (by linarith only [h512])
    have h16 := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg C)
    rw [← sq,Real.sq_sqrt hCp.le] at h16
    have h := Real.log_le_rpow_div hCp.le (show (0:ℝ)<1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith only [h,h16]
  let A : ℕ := ⌈4000000*C⌉₊
  let CM : ℝ := 194560000000000*(2*(A:ℝ)+3)*(I*C^3)
  refine ⟨A,CM,by dsimp [CM]; positivity,Nat.le_ceil _,?_⟩
  intro ch L D hch hL hD hDE hInv hTiny
  have hStep := (div_le_iff₀ hch).mp hInv
  have hx := (le_div_iff₀ (sq_pos_of_pos hCp)).mp hTiny
  have hCch : C*ch ≤ ch*C^2 := by
    have hC2 := mul_le_mul_of_nonneg_right hCone hCp.le
    nlinarith only [mul_le_mul_of_nonneg_right hC2 hch.le]
  have hTiny' : C*ch ≤ (1/16200000:ℝ)^2 := hCch.trans hx
  have hCM : 194560000000000*(2*(A:ℝ)+3) ≤ CM*ch := by
    dsimp only [CM]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hStep
  have hCal : Real.log (52*(2*C/ch+1)) ≤ C-5 := by
    have hCal1 : 2*C/ch ≤ (2*C)*(I*C^3) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    have hm : 52*(2*C/ch+1) ≤ (52*(2*I+1))*C^4 := by
      nlinarith only [hCal1,one_le_pow₀ hCone (n := 4)]
    calc
      _ ≤ Real.log ((52*(2*I+1))*C^4) := Real.log_le_log (by positivity) hm
      _ = Real.log (52*(2*I+1))+4*Real.log C := by
        rw [Real.log_mul (by positivity : (0:ℝ)<52*(2*I+1)).ne' (pow_ne_zero 4 hCp.ne'),Real.log_pow]
        norm_num
      _ ≤ _ := by linarith only [hK,hlogC,show Real.log (52*(2*I+1)) ≤ K from le_max_right _ _]
  have hLog : Real.log (60000000*(C*D)^2) ≤ C*L := by
    by_cases hd0 : D=0
    · simp only [hd0,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Real.log_zero]
      positivity
    have hMC := mul_le_mul_of_nonneg_left hDE hCp.le
    have hMC0 : 0 ≤ C*D := mul_nonneg hCp.le hD
    have hCL : 0 < L := zero_lt_one.trans_le hL
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMC0 hMC 2) (show (0:ℝ)≤60000000 by norm_num)
    have hbd : 60000000*(C*D)^2 ≤ (240000000*C^2)*Real.exp (2*L) := by
      rw [show 2*L=L+L by ring,Real.exp_add]
      nlinarith only [hs]
    have hQ0 : 0 ≤ Q := le_max_left _ _
    have hRes := mul_le_mul_of_nonneg_right hQ hCL.le
    have hQL := mul_le_mul_of_nonneg_left hL hQ0
    have hRootL := mul_le_mul_of_nonneg_left hL (show 0 ≤ C/2 by positivity)
    calc
      _ ≤ Real.log ((240000000*C^2)*Real.exp (2*L)) :=
        Real.log_le_log (by have := lt_of_le_of_ne hD (Ne.symm hd0); positivity) hbd
      _ = Real.log 240000000+2*Real.log C+2*L := by
        rw [Real.log_mul (by positivity : (0:ℝ)<240000000*C^2).ne' (Real.exp_pos _).ne',
          Real.log_exp,Real.log_mul (by norm_num : (240000000:ℝ)≠0) (pow_ne_zero 2 hCp.ne'),Real.log_pow]
        norm_num
      _ ≤ _ := by
        nlinarith only [hRes,hQL,hRootL,hlogC,hlogCpos,
          show Real.log 240000000 ≤ Q from le_max_right _ _]
  exact ⟨hTiny',hLog,hCal,hCM⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath
