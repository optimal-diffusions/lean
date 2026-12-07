import SqrtDiffusion.Algorithm.NovemberPaperExceptionCount

/-! The confidence-dependent counts have a common polynomial envelope.
The mesh size may shrink polynomially with confidence; no assumption
that the grid size is independent of confidence is made. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem paper_exception_prefactor_envelope
    {C L T D n j p K q ch A Q J P I : ℝ} (power : ℕ)
    (hC : 1 ≤ C) (hL : 1 ≤ L) (hTL : T ≤ L)
    (hD : 0 ≤ D) (hDE : D ≤ 2*Real.exp L)
    (hch : 0 < ch) (hA : 0 ≤ A) (hInv : 1/ch ≤ A*C^power)
    (hN : n ≤ 1+T*D*(C*L)/ch)
    (hj : 0 ≤ j+1) (hJ : j+1 ≤ J*L)
    (hp : 0 ≤ p) (hP : p ≤ P*L^3)
    (hK : 0 ≤ K+1) (hI : K+1 ≤ I*(C*L))
    (hq : 0 ≤ q) (hQ₀ : 0 ≤ Q) (hJ₀ : 0 ≤ J) (hP₀ : 0 ≤ P) (hI₀ : 0 ≤ I)
    (hQ : q ≤ Q*(C*L)) :
    n*(5+2*q+(j+1)*((K+1)*D+2*p)) ≤
      ((1+2*A)*(5+2*Q+2*J*(I+P)))*C^(power+2)*L^6*Real.exp (2*L) := by
  let E := Real.exp L
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by linarith only [hL])
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hLp : L ≤ L^3 := by
    calc
      L = L^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL (by decide : 1 ≤ (3:ℕ))
  have hLq : L ≤ L^4 := by
    calc
      L = L^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL (by decide : 1 ≤ (4:ℕ))
  have hWide : 1 ≤ C*L^4*E := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)) hE
  have hCwide : C*L ≤ C*L^4*E := by
    calc
      _ ≤ C*L^4 := mul_le_mul_of_nonneg_left hLq hC₀
      _ = (C*L^4)*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
  have hPplus : (K+1)*D+2*p ≤ 2*(I+P)*(C*L^3*E) := by
    have hK' : (K+1)*D ≤ (I*(C*L))*(2*E) :=
      mul_le_mul hI hDE hD (by positivity)
    have hK'' : (I*(C*L))*(2*E) ≤ 2*I*(C*L^3*E) := by
      have H := mul_le_mul_of_nonneg_right hLp (show 0 ≤ 2*I*C*E by positivity)
      nlinarith only [H]
    have hECL : 1 ≤ C*E := one_le_mul_of_one_le_of_one_le hC hE
    have hP' : p ≤ P*(C*L^3*E) := by
      have H := mul_le_mul_of_nonneg_left hECL (show 0 ≤ P*L^3 by positivity)
      nlinarith only [hP,H]
    linarith only [hK'.trans hK'', hP']
  have hBounds : 5+2*q+(j+1)*((K+1)*D+2*p) ≤ (5+2*Q+2*J*(I+P))*(C*L^4*E) := by
    have hPplus₀ : 0 ≤ (K+1)*D+2*p := by positivity
    have H := mul_le_mul hJ hPplus hPplus₀ (show 0 ≤ J*L by positivity)
    have hQ' := hQ.trans (mul_le_mul_of_nonneg_left hCwide hQ₀)
    nlinarith only [H,hWide,hQ']
  have hCount : n ≤ (1+2*A)*(C^(power+1)*L^2*E) := by
    have hscale : T*D*(C*L) ≤ L*(2*E)*(C*L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hTL hDE hD hL₀) (by positivity)
    have H : T*D*(C*L)/ch ≤ (L*(2*E)*(C*L))*(A*C^power) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hscale hInv (one_div_pos.mpr hch).le (by positivity)
    have hBase : 1 ≤ C^(power+1)*L^2*E :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hL)) hE
    rw [pow_succ] at hBase ⊢
    nlinarith only [hN,H,hBase]
  calc
    _ ≤ ((1+2*A)*(C^(power+1)*L^2*E))*((5+2*Q+2*J*(I+P))*(C*L^4*E)) :=
      mul_le_mul hCount hBounds (by
        have hh : 0 ≤ (K+1)*D+2*p := by positivity
        have h0 : 0 ≤ (j+1)*((K+1)*D+2*p) := mul_nonneg hj hh
        linarith only [h0,hq]) (by positivity)
    _ = _ := by
      rw [show power+2=(power+1)+1 by omega,pow_succ,show 2*L=L+L by ring,Real.exp_add]
      unfold E
      ring

/-- Select confidence once for the overall numerical exceptional budget.
The same confidence may then be increased to meet the corrector reserve. -/
theorem paper_joint_confidence_for_exception_envelope
    {α W : ℝ} (hα : 0 < α) (hW : 0 ≤ W) (power : ℕ) :
    ∃ Cstar : ℝ, 1 ≤ Cstar ∧ ∀ {C L ξ X : ℝ},
      Cstar ≤ C → 1 ≤ L → 0 < ξ → -Real.log ξ ≤ L →
      X ≤ W*C^(power+2)*L^6*Real.exp (2*L) →
      X*Real.exp (-(α*(C*L))) ≤ ξ^2 := by
  obtain ⟨Cstar,hStar,hAbsorb⟩ := paper_confidence_absorbs_polynomial
    (a := α) (A := W) (B := 2) hα hW 6 (power+2)
  refine ⟨Cstar,hStar,?_⟩
  intro C L ξ X hC hL hξ hlog hX
  calc
    _ ≤ (W*C^(power+2)*L^6*Real.exp (2*L))*Real.exp (-(α*(C*L))) :=
      mul_le_mul_of_nonneg_right hX (Real.exp_nonneg _)
    _ = W*L^6*C^(power+2)*Real.exp ((2-α*C)*L) := by
      rw [show (2-α*C)*L=2*L-(α*(C*L)) by ring,sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ _ := hAbsorb hC hL hξ hlog

end SqrtDiffusion.NovemberGridPadding.SinglePath
