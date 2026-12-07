import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SqrtDiffusion.Algorithm.NovemberBadChargeFinalScale

/-! Choosing the final confidence cannot treat the numerical multiplier as
fixed: the actual grid, net, tape and probe cardinalities also depend on it.
A polynomial envelope in this multiplier is enough, uniformly in horizon.
The final accuracy receiver retains the exact timeout instead of requiring
the occupation proof before it can be applied. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

open scoped Nat

theorem paper_confidence_absorbs_polynomial {a A B : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (p q : ℕ) :
    ∃ Cstar : ℝ, 1 ≤ Cstar ∧ ∀ {C L ξ : ℝ}, Cstar ≤ C → 1 ≤ L →
      0 < ξ → -Real.log ξ ≤ L →
      A*L^p*C^q*Real.exp ((B-a*C)*L) ≤ ξ^2 := by
  let n := p+q
  let K := (n ! : ℝ)/(a/2)^n
  let Q := max 1 (A*K)
  let Cstar := max 1 (2*(B+2+Real.log Q)/a)
  refine ⟨Cstar,le_max_left _ _,?_⟩
  intro C L ξ hC hL hξ hlogξ
  have hC1 : 1 ≤ C := (le_max_left 1 _).trans hC
  have hC0 : 0 ≤ C := by linarith only [hC1]
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ1
  have hlog0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hhalf : 0 < a/2 := by positivity
  have hden : 0 < (a/2)^n := by positivity
  let x := (a/2)*(C*L)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hFact : (0:ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hPow := (div_le_iff₀ hFact).1 (Real.pow_div_factorial_le_exp x hx n)
  have hSimple : (C*L)^n ≤ K * Real.exp x := by
    calc
      _ = x^n/(a/2)^n := by
        have hxpow : x^n = (a/2)^n*(C*L)^n := mul_pow _ _ _
        rw [hxpow]
        exact (mul_div_cancel_left₀ _ hden.ne').symm
      _ ≤ (Real.exp x * (n ! : ℝ))/(a/2)^n := div_le_div_of_nonneg_right hPow hden.le
      _ = _ := by unfold K; ring
  have hProducts : L^p*C^q ≤ (C*L)^n := by
    have h₁ : L ≤ C*L := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 hL0
    have h₂ : C ≤ C*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hC0
    dsimp [n]
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hL0 h₁ p) (pow_le_pow_left₀ hC0 h₂ q)
      (pow_nonneg hC0 _) (pow_nonneg (mul_nonneg hC0 hL0) _)
  have hCoef : A*K ≤ Real.exp (Real.log Q*L) := by
    calc
      _ ≤ Q := le_max_right _ _
      _ = Real.exp (Real.log Q) := (Real.exp_log hQpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hlog0)
  have hThreshold : B+2+Real.log Q ≤ a*C/2 := by
    have hp : 2*(B+2+Real.log Q)/a ≤ C := (le_max_right 1 _).trans hC
    have h := (div_le_iff₀ ha).1 hp
    linarith only [h]
  have hExpo : Real.log Q*L + x + (B-a*C)*L ≤ -2*L := by
    dsimp [x]
    nlinarith only [mul_le_mul_of_nonneg_right hThreshold hL0]
  calc
    _ = (A*(L^p*C^q))*Real.exp ((B-a*C)*L) := by ring
    _ ≤ (A*(K*Real.exp x))*Real.exp ((B-a*C)*L) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hProducts.trans hSimple) hA) (Real.exp_nonneg _)
    _ = ((A*K)*Real.exp x)*Real.exp ((B-a*C)*L) := by ring
    _ ≤ (Real.exp (Real.log Q*L)*Real.exp x)*Real.exp ((B-a*C)*L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (Real.log Q*L+x+(B-a*C)*L) := by rw [Real.exp_add,Real.exp_add]
    _ ≤ Real.exp (-2*L) := Real.exp_le_exp.mpr hExpo
    _ ≤ Real.exp (2*Real.log ξ) := Real.exp_le_exp.mpr (by linarith only [hlogξ])
    _ = ξ^2 := by rw [show (2:ℝ)*Real.log ξ = Real.log ξ+Real.log ξ by ring,
      Real.exp_add,Real.exp_log hξ,pow_two]

/-- Sharp cap comparison can be plugged in later; no claim that timeout
is already exponentially small is needed for the Hellinger algebra. -/
theorem paper_hellinger_with_timeout {loss ξ η L0 T M Num Bad Late CB : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hL0 : 1 ≤ L0)
    (hT : 0 ≤ T) (hTbound : T ≤ L0) (hM : 0 ≤ M)
    (hNum : Num ≤ ξ^2) (hBad : Bad ≤ ξ^2+CB*L0^6/η*M)
    (hMain : loss ≤ 2*(ξ^2+4*(Num+2*Bad+4*(1+η)^2/η*(T*M)))+4*Late) :
    loss ≤ 26*ξ^2+(16*CB+128)*L0^6/η*M+4*Late := by
  have hb : loss-4*Late+4*ξ^2 ≤
      2*(ξ^2+4*(Num+2*Bad+4*(1+η)^2/η*(T*M)))+4*ξ^2 := by
    linarith only [hMain]
  have H := paper_hellinger_of_paid_inputs hη hη1 hL0 hT hTbound hM
    hNum hBad (Late := ξ^2) le_rfl hb
  linarith only [H]

end SqrtDiffusion.NovemberGridPadding.SinglePath
