import SqrtDiffusion.Algorithm.DigestionFixedSelectorTuning
import SqrtDiffusion.Algorithm.DigestionFixedSelectorProbability

/-! The fixed bank's lower precision and population comparison use
one confidence multiplier only. Its upper precision invoices are local
algebra, including a harmless padded analytic D. -/
noncomputable section
open Real SqrtDiffusion.Posterior
namespace SqrtDiffusion.Algorithm.Digestion

theorem fixedBank_lower_and_bias {σ ell D cS b CBank : ℝ}
    (hσ : σ = cS/ell) (hS : 0 < cS) (hel : 1 ≤ ell) (hD : 0 < D)
    (hlogD : log D ≤ b*ell) (hlogS : -log cS ≤ ell)
    (hBank : 0 ≤ CBank) (hBankTail : sqrt (2*CBank)*exp (-ell) ≤ 1/24) :
    exp (-(b+3)*ell) ≤ selectorPrecision σ ell D ∧
      exp (-(2:ℝ)*ell)*sqrt (2*ell*CBank) ≤ 1/24 := by
  have hell : 0 < ell := zero_lt_one.trans_le hel
  have hPrecEq : selectorPrecision σ ell D = cS/(ell^2*D) := by
    rw [hσ,selectorPrecision]
    field_simp
  have hPrec : 0 < selectorPrecision σ ell D := by rw [hPrecEq]; positivity
  have hx : log ell ≤ ell := (Real.log_le_sub_one_of_pos hell).trans (by linarith)
  constructor
  · apply (Real.log_le_log_iff (Real.exp_pos _) hPrec).mp
    rw [hPrecEq,Real.log_exp,Real.log_div hS.ne' (by positivity : ell^2*D ≠ 0),
      Real.log_mul (pow_ne_zero _ hell.ne') hD.ne',Real.log_pow]
    push_cast
    nlinarith only [hlogD,hlogS,hx]
  · have he : sqrt ell ≤ exp ell := by
      apply (Real.sqrt_le_iff).2
      refine ⟨(Real.exp_pos _).le,?_⟩
      have hl : ell ≤ exp ell := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      exact hl.trans (by simpa only [pow_two] using
        le_mul_of_one_le_right (Real.exp_pos ell).le ((Real.one_le_exp_iff).2 hell.le))
    have H : sqrt (2*ell*CBank) ≤ sqrt (2*CBank)*exp ell := by
      rw [show 2*ell*CBank = (2*CBank)*ell by ring, Real.sqrt_mul (by positivity : 0 ≤ 2*CBank)]
      exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
    calc
      _ ≤ exp (-(2:ℝ)*ell)*(sqrt (2*CBank)*exp ell) :=
        mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
      _ = sqrt (2*CBank)*exp (-ell) := by
        rw [← mul_assoc,mul_comm (exp (-(2:ℝ)*ell)) (sqrt _),mul_assoc,← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := hBankTail

/-- The actual selector precision admits the radius estimate at the padded
analysis dimension. The supplied constants are fixed before taking ℓ large. -/
theorem fixedBank_padded_upper_geometry {σ ell D D' H c : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hel : 1 ≤ ell) (hD : 1 ≤ D)
    (hDlo : D ≤ D') (hDhi : D' ≤ 4*D) (hH : 0 < H)
    (hmin : σ/(2*D) ≤ H) (hmax : H ≤ σ/Real.sqrt D) (hc : 0 < c) :
    let a := selectorPrecision σ ell D
    let tol := σ/(8*H)
    let r := Real.sqrt a*(tol/3)
    a ≤ 1 ∧ 1/8 ≤ tol ∧ r^2 ≤ D' ∧ a*ell*D' ≤ 4*σ ∧ a*r^2*(2*c*ell) ≤ c := by
  intro a tol r
  obtain ⟨ha,htol,hr,hK,hR⟩ := fixedBankToleranceMargins (k := ell) (L := 2*c*ell) (Ck := 1) (CL := 2*c)
    hσ hσ1 hel hD hH (by positivity) hmin hmax (by simp) le_rfl
  have hK' : a*ell*D' ≤ 4*σ := by
    calc
      _ ≤ a*ell*(4*D) := mul_le_mul_of_nonneg_left hDhi
        (show 0 ≤ a*ell by unfold a selectorPrecision; positivity)
      _ = 4*(a*ell*D) := by ring
      _ ≤ _ := by linarith only [hK]
  have hh : (2*c)*σ^2/(144*ell) ≤ c := by
    apply (div_le_iff₀ (by positivity : 0 < 144*ell)).2
    have H := pow_le_pow_left₀ hσ.le hσ1 2
    nlinarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ 2*c by positivity),
      mul_le_mul_of_nonneg_left hel hc.le,hc.le]
  exact ⟨ha,htol,hr.trans hDlo,hK',hR.trans hh⟩

end SqrtDiffusion.Algorithm.Digestion
