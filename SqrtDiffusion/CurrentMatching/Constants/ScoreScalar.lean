import SqrtDiffusion.CurrentMatching.Constants.Depth

/-! Keep the score summand separate until after its final square root. The
constant576 recovers the printed unit coefficient without hiding a constant
in the supplied score error. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants

theorem sharp_score_core {A C L j T : ℝ} (hA : 0≤A) (hC : 1≤C)
    (hL : 0≤L) (_hj : 0≤j) (hT : 0≤T) (hTL : T≤L)
    (hDepth : j≤9*(1+Real.log C)*L) (hMargin : 576*A≤C) :
    A*(C*L)^4*j*T≤(C*L)^6/64 := by
  have hlog : 1+Real.log C≤C := by
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hC)]
  have hlog0 : 0≤1+Real.log C := by linarith only [Real.log_nonneg hC]
  have hC0 : 0≤C := zero_le_one.trans hC
  have hJT := mul_le_mul hDepth hTL hT (by positivity : 0≤9*(1+Real.log C)*L)
  have hAC : 9*A*C≤C^2/64 := by
    nlinarith only [mul_le_mul_of_nonneg_right hMargin hC0]
  calc
    _ = (A*(C*L)^4)*(j*T) := by ring
    _ ≤ (A*(C*L)^4)*(9*(1+Real.log C)*L*L) :=
      mul_le_mul_of_nonneg_left hJT (by positivity)
    _ = (9*A*(1+Real.log C))*(C^4*L^6) := by ring
    _ ≤ (9*A*C)*(C^4*L^6) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
    _ ≤ (C^2/64)*(C^4*L^6) := mul_le_mul_of_nonneg_right hAC (by positivity)
    _ = _ := by ring

theorem sharp_score_amplitude {A C L j T : ℝ} (hA : 0≤A) (hC : 1≤C)
    (hL : 0≤L) (hell : 3≤C*L) (hj : 0≤j) (hT : 0≤T) (hTL : T≤L)
    (hDepth : j≤9*(1+Real.log C)*L) (hMargin : 576*A≤C) :
    3*Real.sqrt T+4*Real.sqrt (A*(C*L)^4*j*T)≤(C*L)^3 := by
  have hc := sharp_score_core hA hC hL hj hT hTL hDepth hMargin
  have hcore0 : 0≤A*(C*L)^4*j*T := by positivity
  have hs := Real.sq_sqrt hcore0
  have hR0 : 0≤(C*L)^3/2 := by positivity
  have hScore : 4*Real.sqrt (A*(C*L)^4*j*T)≤(C*L)^3/2 := by
    apply (sq_le_sq₀ (by positivity) hR0).mp
    nlinarith only [hc,hs]
  have hTCL : T≤C*L := hTL.trans (le_mul_of_one_le_left hL hC)
  have hPow : (36:ℝ)≤(C*L)^5 := (by norm_num : (36:ℝ)≤3^5).trans
    (pow_le_pow_left₀ (by norm_num) hell 5)
  have hAux : 3*Real.sqrt T≤(C*L)^3/2 := by
    apply (sq_le_sq₀ (by positivity) hR0).mp
    have H := mul_le_mul_of_nonneg_right hPow (by positivity : 0≤C*L)
    nlinarith only [H,Real.sq_sqrt hT,hTCL]
  linarith only [hScore,hAux]

/-- The exact score term and the auxiliary contribution together have the
printed coefficient one, including zero score error. -/
theorem sharp_score_loss {A C L j T eta esc S : ℝ} (hA : 0≤A) (hC : 1≤C)
    (hL : 0≤L) (hell : 3≤C*L) (hj : 0≤j) (hT : 0≤T) (hTL : T≤L)
    (hDepth : j≤9*(1+Real.log C)*L) (hMargin : 576*A≤C)
    (heta : 0<eta) (hesc : 0≤esc) (hS : 0≤S)
    (hScore : S≤A*(C*L)^4*esc^2/eta*(j*T)) :
    3*Real.sqrt T*esc/Real.sqrt eta+4*Real.sqrt S≤(C*L)^3*esc/Real.sqrt eta := by
  let R := esc/Real.sqrt eta
  have hR : 0≤R := div_nonneg hesc (Real.sqrt_nonneg _)
  have hQ : 0≤A*(C*L)^4*j*T := by positivity
  have hR2 : R^2=esc^2/eta := by
    dsimp [R]
    rw [div_pow,Real.sq_sqrt heta.le]
  have hSqrt : Real.sqrt S≤Real.sqrt (A*(C*L)^4*j*T)*R := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mp
    rw [Real.sq_sqrt hS,mul_pow,Real.sq_sqrt hQ,hR2]
    convert hScore using 1
    ring
  have H := mul_le_mul_of_nonneg_right
    (sharp_score_amplitude hA hC hL hell hj hT hTL hDepth hMargin) hR
  dsimp [R] at H hSqrt
  calc
    _ = 3*Real.sqrt T*(esc/Real.sqrt eta)+4*Real.sqrt S := by ring
    _ ≤ 3*Real.sqrt T*(esc/Real.sqrt eta)+
        4*(Real.sqrt (A*(C*L)^4*j*T)*(esc/Real.sqrt eta)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hSqrt (by norm_num : (0:ℝ)≤4))
    _ = (3*Real.sqrt T+4*Real.sqrt (A*(C*L)^4*j*T))*(esc/Real.sqrt eta) := by ring
    _ ≤ (C*L)^3*(esc/Real.sqrt eta) := H
    _ = _ := by ring

end SqrtDiffusion.CurrentMatching.Constants
