import SqrtDiffusion.CurrentMatching.Constants.Calibration

/-! One final confidence absorbs both the exponential site term and the
literal order-two truncation term, under the same square root. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.Algorithm.Digestion

theorem numerical_polynomial {A F C L D : ℝ} {N : ℕ}
    (hA : 0≤A) (hF : 0≤F) (hD : 1≤D) (he : 1≤C*L)
    (hN : (N:ℝ)≤F*D*(C*L)^2) :
    A*(C*L)^3*D*Real.exp (-(C*L)/1024)+(N:ℝ)*(2:ℝ)^(-(C*L))≤
      (A+F)*D^2*(C*L)^6*Real.exp (-(C*L)/1024) := by
  have he0 : 0≤C*L := zero_le_one.trans he
  have hD0 : 0≤D := zero_le_one.trans hD
  have hlog : (1/1024:ℝ)≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hExp : (2:ℝ)^(-(C*L))≤Real.exp (-(C*L)/1024) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlog he0]
  have hpoly : D*(C*L)^3≤D^2*(C*L)^6 := by
    have hOne := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (n:=3) he)
    nlinarith only [mul_le_mul_of_nonneg_right hOne (by positivity : 0≤D*(C*L)^3)]
  have hpoly2 : D*(C*L)^2≤D^2*(C*L)^6 := by
    have H : (C*L)^2≤(C*L)^3 := pow_le_pow_right₀ he (by norm_num : (2:ℕ)≤3)
    exact (mul_le_mul_of_nonneg_left H hD0).trans hpoly
  have hFirst := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpoly hA) (Real.exp_nonneg (-(C*L)/1024))
  have hSecond := mul_le_mul hN hExp (by positivity : 0≤(2:ℝ)^(-(C*L)))
    (by positivity : 0≤F*D*(C*L)^2)
  have hSecond' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpoly2 hF) (Real.exp_nonneg (-(C*L)/1024))
  nlinarith only [hFirst,hSecond,hSecond']

theorem choose_numerical_confidence {A F M : ℝ} (hA : 0≤A) (hF : 0≤F) (hM : 0≤M) :
    ∃ Cmin : ℝ, 2≤Cmin ∧ ∀ {C L D ε : ℝ} {N : ℕ},
      Cmin≤C → (1/2:ℝ)≤L → 1≤D → D≤(1+C)*Real.exp L →
      0<ε → -Real.log (ε/2)≤L → 1≤C*L → (N:ℝ)≤F*D*(C*L)^2 →
      M*Real.sqrt (A*(C*L)^3*D*Real.exp (-(C*L)/1024)+(N:ℝ)*(2:ℝ)^(-(C*L)))≤ε/4 := by
  obtain ⟨Cmin,hmin,H⟩ := terminal_numerical_absorbs (a:=1/1024)
    (A:=16*M^2*(A+F)) (B:=2) (by norm_num) (by positivity) 6 8
  refine ⟨Cmin,hmin,?_⟩
  intro C L D ε N hC hL hD hGrowth hε hlog he hN
  have hC1 : 1≤C := by linarith only [hC,hmin]
  have hL0 : 0≤L := by linarith only [hL]
  let Q := A*(C*L)^3*D*Real.exp (-(C*L)/1024)+(N:ℝ)*(2:ℝ)^(-(C*L))
  have hQ0 : 0≤Q := by
    have he0 := zero_le_one.trans he
    have hD0 := zero_le_one.trans hD
    dsimp [Q]
    positivity
  have hPoly := numerical_polynomial hA hF hD he hN
  rw [show -(C*L)/1024 = -((1/1024:ℝ)*(C*L)) by ring] at hPoly
  have hQ := hPoly.trans
    (native_numerical_final_envelope (rate:=1/1024) hC1 hL0 (zero_le_one.trans hD)
      (add_nonneg hA hF) hGrowth)
  rw [show -((1/1024:ℝ)*(C*L))=-(C*L)/1024 by ring] at hQ
  have hAbs := H hC hL hε hlog
  have hBound := mul_le_mul_of_nonneg_left hQ (show 0≤4*M^2 by positivity)
  have hSmall : 4*M^2*Q≤ε^2/4 := by
    apply hBound.trans
    convert hAbs using 1
    ring
  apply (sq_le_sq₀ (mul_nonneg hM (Real.sqrt_nonneg _)) (by positivity : 0≤ε/4)).mp
  nlinarith only [hSmall,Real.sq_sqrt hQ0]

end SqrtDiffusion.CurrentMatching.Constants
