import SqrtDiffusion.Algorithm.DigestionNativeNumericalProfiles
import SqrtDiffusion.Algorithm.DigestionUniformLogEnvelope
import SqrtDiffusion.Algorithm.DigestionTerminalAbsorption

/-! Single last confidence for the actual capped numerical errors. All
coefficient choices used here precede the final confidence, which remains
the manuscript's exact Cstar times log(2d/(eta delta epsilon)). -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion

def nativeNumericalConstant (F Q P U : ℝ) : ℝ :=
  20*(F*(6+2*Q+3*(4*U+2*P)))+4*(6*F*(2+6*(Real.exp 1+1)))

theorem native_numerical_final_envelope {C L D K rate : ℝ}
    (hC : 1 ≤ C) (_hL : 0 ≤ L) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hd : D ≤ (1+C)*Real.exp L) :
    K*D^2*(C*L)^6*Real.exp (-(rate*(C*L))) ≤
      (4*K)*L^6*C^8*Real.exp ((2-rate*C)*L) := by
  have hC0 := zero_le_one.trans hC
  have hk : D ≤ 2*C*Real.exp L := hd.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hC]) (Real.exp_nonneg _))
  have hd2 := pow_le_pow_left₀ hD hk 2
  have hEven : Real.exp L ^ 2 = Real.exp (2*L) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ K*(2*C*Real.exp L)^2*(C*L)^6*Real.exp (-(rate*(C*L))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd2 hK) (by positivity)) (Real.exp_nonneg _)
    _ = (4*K)*L^6*C^8*(Real.exp L^2*Real.exp (-(rate*(C*L)))) := by ring
    _ = _ := by rw [hEven,← Real.exp_add]; congr 2; ring

theorem native_source_cap_choose_confidence {F Q P U Cp Csp : ℝ}
    (hF : 0 ≤ F) (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hU : 0 ≤ U)
    (hCp : 1 ≤ Cp) (hsp : 1 ≤ Csp) :
    ∃ Cmin : ℝ, 2 ≤ Cmin ∧ ∀ {C L D ε : ℝ} {N J K q np : ℕ},
      Cmin ≤ C → (1/2:ℝ) ≤ L → 1 ≤ D →
      D ≤ (1+C)*Real.exp L → 0 < ε → -Real.log (ε/2) ≤ L →
      let ell := C*L
      1 ≤ ell → (N:ℝ) ≤ F*D*ell^2 → (J:ℝ)+1 ≤ 3*ell →
      (q:ℝ) ≤ Q*ell → (np:ℝ) ≤ P*ell^3 → (K:ℝ)+1 ≤ U*ell →
      let exc := nativeSourceNum N J K q np (4*D) ell Csp
      let eTwo := (2+6*(Real.exp 1+1))*Real.exp (-(4*Cp*ell))
      20*exc+4*((N*(J+1):ℕ):ℝ)*(2*eTwo) ≤ ε^2/6 := by
  let a : ℝ := 1/(512*Csp)
  let M := nativeNumericalConstant F Q P U
  have ha : 0 < a := by unfold a; positivity
  have hM : 0 ≤ M := by unfold M nativeNumericalConstant; positivity
  obtain ⟨Cmin,hmin,hBound⟩ := terminal_numerical_absorbs (a:=a) (A:=6*M) (B:=2) ha
    (by positivity) 6 8
  refine ⟨Cmin,hmin,?_⟩
  intro C L D ε N J K q np hC hL hD hd hε hlog ell hE hN hJ hq hnp hK exc eTwo
  have hC1 : 1 ≤ C := by linarith only [hC,hmin]
  have hEq : ell/(512*Csp) = a*(C*L) := by unfold ell a; ring
  have hl : exc ≤ F*(6+2*Q+3*(4*U+2*P))*D^2*ell^6*Real.exp (-(ell/(512*Csp))) :=
    native_source_numerical_polynomial hD hE hF hQ hP hU hN hJ hq hnp hK
  have hc : ((N*(J+1):ℕ):ℝ)*(2*eTwo) ≤
      (6*F*(2+6*(Real.exp 1+1)))*D^2*ell^6*Real.exp (-(ell/(512*Csp))) :=
    native_timeout_numerical_polynomial hF hD hE hCp hsp hN hJ
  have ht : 20*exc+4*((N*(J+1):ℕ):ℝ)*(2*eTwo) ≤ M*D^2*ell^6*Real.exp (-(a*(C*L))) := by
    unfold M nativeNumericalConstant
    rw [← hEq]
    linarith only [hl,hc]
  have hg := native_numerical_final_envelope (rate := a) hC1 (by linarith only [hL])
    (zero_le_one.trans hD) hM hd
  have h := ht.trans hg
  have h' := hBound hC hL hε hlog
  linarith only [h,h']

theorem native_sum_numerical_reserves {m localNum Num Tail ε : ℝ}
    (hloc : 8*m*localNum ≤ ε^2/12)
    (htail : 20*Num+4*Tail ≤ ε^2/6) :
    8*m*localNum+16*Num+4*(Num+Tail) ≤ ε^2/4 := by
  linarith only [hloc,htail]

end SqrtDiffusion.Algorithm.Digestion
