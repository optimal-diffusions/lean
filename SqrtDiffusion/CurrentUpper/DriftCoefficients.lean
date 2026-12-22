import SqrtDiffusion.Corrector.NovemberGaussianResidual

/-! Sharp source drift coefficients on the actual short panel. The defect
coefficient is retained through eta=1, where it vanishes exactly. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Corrector.RemainingDrift

/-- Source coefficients3,4eta and1-eta, uniform up to eta=1. -/
theorem drift_coefficient_bounds {eta tau : ℝ} (he0 : 0≤eta) (he1 : eta≤1)
    (ht0 : 0≤tau) (ht1 : tau≤1/8) :
    |(1+eta)*scale eta tau|≤3 ∧ |centeredCoefficient eta tau|≤4*eta ∧
      |(1-eta)*(scale eta tau)⁻¹|≤1-eta := by
  let u:=eta*tau
  have hu0 : 0≤u:=mul_nonneg he0 ht0
  have huE : u≤eta/8 := by dsimp [u]; nlinarith only [mul_nonneg he0 (sub_nonneg.mpr ht1)]
  have hu8 : u≤1/8 := by linarith only [huE,he1]
  have hd : 0<1-u := by linarith only [hu8]
  have hB := Real.exp_bound_div_one_sub_of_interval hu0 (by linarith only [hu8] : u<1)
  have hlin : Real.exp u≤1+(8/7:ℝ)*u := hB.trans ((div_le_iff₀ hd).2 (by
    nlinarith only [mul_nonneg hu0 (sub_nonneg.mpr hu8)]))
  have hB8 : Real.exp u≤8/7 := by linarith only [hlin,hu8]
  have hB1 : 1≤Real.exp u := by simpa using Real.exp_le_exp.mpr hu0
  have hIB1 : Real.exp (-u)≤1 := by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hu0)
  have hIB : 1-u≤Real.exp (-u) := by have H:=Real.add_one_le_exp (-u); linarith only [H]
  have hPlus : 0≤1+eta := by linarith only [he0]
  have hMinus : 0≤1-eta := by linarith only [he1]
  have hD0 : 0≤(1+eta)*Real.exp u-(1-eta)*Real.exp (-u) := by
    have h₁:=mul_le_mul_of_nonneg_left hB1 hPlus
    have h₂:=mul_le_mul_of_nonneg_left hIB1 hMinus
    nlinarith only [h₁,h₂,he0]
  have hD : (1+eta)*Real.exp u-(1-eta)*Real.exp (-u)≤4*eta := by
    have h₁:=mul_le_mul_of_nonneg_left hlin hPlus
    have h₂:=mul_le_mul_of_nonneg_left hIB hMinus
    have hEU : eta*u≤u:=by nlinarith only [mul_nonneg (sub_nonneg.mpr he1) hu0]
    nlinarith only [h₁,h₂,hEU,huE,he0]
  unfold scale centeredCoefficient
  change |(1+eta)*Real.exp u|≤3 ∧
    |(1+eta)*Real.exp u-(1-eta)*(Real.exp u)⁻¹|≤4*eta ∧
    |(1-eta)*(Real.exp u)⁻¹|≤1-eta
  rw [← Real.exp_neg]
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_nonneg (mul_nonneg hPlus (Real.exp_pos _).le)]
    have H:=mul_le_mul (by linarith only [he1] : 1+eta≤2) hB8 (Real.exp_pos _).le (by norm_num : (0:ℝ)≤2)
    linarith only [H]
  · rwa [abs_of_nonneg hD0]
  · rw [abs_of_nonneg (mul_nonneg hMinus (Real.exp_pos _).le)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hIB1 hMinus

/-- Sharp deterministic residual estimate; eta=1 needs no bound on defect. -/
theorem norm_remaining_drift_sharp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {eta tau : ℝ} (he0 : 0≤eta) (he1 : eta≤1) (ht0 : 0≤tau) (ht1 : tau≤1/8)
    (cache displacementVelocity mean centered tilt defect : V)
    (hmean : mean=representedMean eta tau cache centered tilt)
    (hvelocity : displacementVelocity=centered-defect) :
    ‖(1+eta) • mean-forcing eta tau cache displacementVelocity‖≤
      3*‖tilt‖+4*eta*‖centered‖+(1-eta)*‖defect‖ := by
  rw [residual_eq eta tau _ _ _ _ _ _ hmean hvelocity]
  have h:=drift_coefficient_bounds he0 he1 ht0 ht1
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg _)

end SqrtDiffusion.CurrentUpper
