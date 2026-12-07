import SqrtDiffusion.Algorithm.NovemberPaperConfidenceLedger
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Keep all realized-grid analytic exceptions in one finite exponential
budget. The selector bank counts once per site and predictor/retention
counts once per candidate. No score term goes into this cardinality factor. -/
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem half_rpow_neg_eq_exp (x : ℝ) :
    (1/2:ℝ)^x = Real.exp (-(Real.log 2)*x) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),
    Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]

theorem paper_exception_count_le_exponential
    {ell tail q k L c Csp α : ℝ} (hell : 0 ≤ ell) 
    (hq : 0 ≤ q)
    (h₁ : α*ell ≤ tail) (h₂ : α*ell ≤ q/256) (h₃ : α*ell ≤ (Real.log 2)*k)
    (h₄ : α*ell ≤ q) (h₅ : α*ell ≤ L/(2*c))
    (h₆ : α ≤ Real.log 2) (h₇ : α ≤ 1/2) (h₈ : α ≤ Csp/2)
    {n j p K D : ℝ} (hn : 0 ≤ n) (hj : 0 ≤ j) (hp : 0 ≤ p) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    let S := 2*Real.exp (-tail)+2*Real.exp (-q/256)+q*((1/2:ℝ)^k)+
      Real.exp (-q)+q*Real.exp (-L/(2*c))
    let P := p*((1/2:ℝ)^ell + Real.exp (-ell/2))
    let Ret := (K+1)*D*Real.exp (-(Csp*ell)/2)
    n*(S+(j+1)*(Ret+P)) ≤
      n*(5+2*q+(j+1)*((K+1)*D+2*p))*Real.exp (-(α*ell)) := by
  intro S P Ret
  let E := Real.exp (-(α*ell))
  have hf (x : ℝ) (h : α*ell ≤ x) : Real.exp (-x) ≤ E :=
    Real.exp_le_exp.mpr (neg_le_neg h)
  have hS : S ≤ (5+2*q)*E := by
    dsimp [S]
    rw [half_rpow_neg_eq_exp, show -Real.log 2*k = -(Real.log 2*k) by ring,
      show -q/256 = -(q/256) by ring, show -L/(2*c) = -(L/(2*c)) by ring]
    calc
      _ ≤ 2*E+2*E+q*E+E+q*E :=
        add_le_add (add_le_add (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left (hf _ h₁) (by norm_num))
            (mul_le_mul_of_nonneg_left (hf _ h₂) (by norm_num)))
          (mul_le_mul_of_nonneg_left (hf _ h₃) hq)) (hf _ h₄))
          (mul_le_mul_of_nonneg_left (hf _ h₅) hq)
      _ = _ := by ring
  have hP : P ≤ (2*p)*E := by
    dsimp [P]
    rw [half_rpow_neg_eq_exp, show -Real.log 2*ell = -(Real.log 2*ell) by ring,
      show -ell/2 = -(ell/2) by ring]
    have hA := hf _ (mul_le_mul_of_nonneg_right h₆ hell)
    have hB := hf _ (by nlinarith only [mul_le_mul_of_nonneg_right h₇ hell] : α*ell ≤ ell/2)
    calc
      _ ≤ p*(E+E) := mul_le_mul_of_nonneg_left (add_le_add hA hB) hp
      _ = _ := by ring
  have hR : Ret ≤ ((K+1)*D)*E := by
    dsimp [Ret]
    rw [show -(Csp*ell)/2 = -((Csp/2)*ell) by ring]
    exact mul_le_mul_of_nonneg_left (hf _ (mul_le_mul_of_nonneg_right h₈ hell)) (by positivity)
  calc
    _ ≤ n*((5+2*q)*E+(j+1)*(((K+1)*D)*E+(2*p)*E)) :=
      mul_le_mul_of_nonneg_left (add_le_add hS
        (mul_le_mul_of_nonneg_left (add_le_add hR hP) (by positivity))) hn
    _ = _ := by ring

theorem two_ennreal_rpow_neg_eq_half (x : ℝ) :
    ENNReal.ofReal 2 ^ (-x) = ENNReal.ofReal ((1/2:ℝ)^x) := by
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0:ℝ)<2)]
  congr 1
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),half_rpow_neg_eq_exp]
  congr 1
  ring

/-- Direct receiver for the probability-valued site and candidate ledger. -/
theorem paper_exception_count_le_exponential_ennreal
    {ell tail k L c Csp α D : ℝ} (hell : 0 ≤ ell) (hD : 0 ≤ D)
    {n j p K q : ℕ}
    (h₁ : α*ell ≤ tail) (h₂ : α*ell ≤ (q:ℝ)/256) (h₃ : α*ell ≤ (Real.log 2)*k)
    (h₄ : α*ell ≤ q) (h₅ : α*ell ≤ L/(2*c))
    (h₆ : α ≤ Real.log 2) (h₇ : α ≤ 1/2) (h₈ : α ≤ Csp/2) :
    let S := 2*ENNReal.ofReal (Real.exp (-tail))+ENNReal.ofReal (2*Real.exp (-(q:ℝ)/256))+
      (q:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^k)+ENNReal.ofReal (Real.exp (-(q:ℝ)))+
      (q:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-L/(2*c)))
    let P := (p:ℝ≥0∞)*(ENNReal.ofReal 2 ^ (-ell)+ENNReal.ofReal (Real.exp (-ell/2)))
    let Ret := ((K+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-(Csp*ell)/2))
    (n:ℝ≥0∞)*(S+(j+1:ℕ)*(Ret+P)) ≤ ENNReal.ofReal
      ((n:ℝ)*(5+2*q+((j:ℝ)+1)*(((K:ℝ)+1)*D+2*p))*Real.exp (-(α*ell))) := by
  dsimp only
  rw [two_ennreal_rpow_neg_eq_half]
  simp only [← ENNReal.ofReal_natCast, Nat.cast_add,Nat.cast_one, ← ENNReal.ofReal_one,
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  exact ENNReal.ofReal_le_ofReal (paper_exception_count_le_exponential hell (Nat.cast_nonneg q)
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (Nat.cast_nonneg n) (Nat.cast_nonneg j)
    (Nat.cast_nonneg p) (Nat.cast_nonneg K) hD)

/-- Common weighted sum in the real and ENNReal forms used by the actual
history. The coefficient of learned score error does not charge the number
of deterministic candidate tests. -/
theorem paper_ledger_budget_log6
    {L0 L1 T η P J conf Cpred Cgrid A ξ M cSel cPred : ℝ}
    (hL0 : 1 ≤ L0) (hL1 : 0 ≤ L1) (hT : 0 ≤ T)
    (hP : 0 ≤ P) (hJ : 0 ≤ J) (hη : 0 < η)
    (hconf : 0 ≤ conf) (hpred : 0 ≤ Cpred) (hgrid : 0 ≤ Cgrid)
    (h1 : L1 ≤ conf*L0) (hPbound : P ≤ Cpred*L0^3)
    (hTbound : T ≤ L0) (hJbound : J ≤ Cgrid*L0)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hS : cSel ≤ A*L1^2/η) (hPr : cPred ≤ A*P*L1/η)
    (numer : ℝ≥0∞) (hNum : numer ≤ ENNReal.ofReal (ξ^2)) :
    numer + ENNReal.ofReal (J*T) *
      ((ENNReal.ofReal cSel + ENNReal.ofReal cPred)*ENNReal.ofReal M) ≤
      ENNReal.ofReal (ξ^2+(A*conf*(Cpred+conf)*Cgrid)*L0^6/η*M) := by
  have hx := paper_bad_charge_log6 hL0 hL1 hT hP hJ hη hconf hpred hgrid
    h1 hPbound hTbound hJbound
  refine (add_le_add hNum (mul_le_mul' le_rfl (mul_le_mul'
    (add_le_add (ENNReal.ofReal_le_ofReal hS) (ENNReal.ofReal_le_ofReal hPr)) le_rfl))).trans ?_
  simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add le_rfl
  calc
    _ = A*(L1*(P+L1)*T*J/η)*M := by ring
    _ ≤ A*((conf*(Cpred+conf)*Cgrid)*L0^6/η)*M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hA) hM
    _ = _ := by ring

end SqrtDiffusion.NovemberGridPadding.SinglePath
