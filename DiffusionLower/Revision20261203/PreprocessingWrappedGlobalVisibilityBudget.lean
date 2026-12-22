import DiffusionLower.Revision20261203.PreprocessingWrappedGlobalRates

/-! Scalar budgets for the true fixed-query clipped wrapped oracle. -/
open Real Filter
open scoped ENNReal Topology

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3000000

theorem wrapped_global_exp_from_log {d eps μ : ℝ} (hd : 0<d) (he : 0<eps)
    (hlog : log (d/eps)≤μ) : exp (-μ)≤eps/d := by
  have h := exp_le_exp.2 hlog
  rw [exp_log (div_pos hd he)] at h
  rw [exp_neg]
  have H := (inv_le_inv₀ (exp_pos μ) (div_pos hd he)).2 h
  rwa [inv_div] at H

theorem wrapped_global_public_weight_budget {T c₂ β α γ : ℝ}
    (hT : 0<T) (hc : 0<c₂) (_hβ : 0<β) (_hα : 0<α)
    (hγ : γ≤1/(32*(1+2*T))) (hαβ : β/32*α≤1/(64*(1+2*T))) :
    ∀ᶠ r : ℕ in atTop, ∀ (m d eps t card : ℝ),
      0≤m → (m:ℝ)≤α*r → 0<d → 0<eps → log (d/eps)≤β*m/32 →
      0<t → t≤2*T → card≤exp (γ*r) →
      sqrt r*(card*exp (-((r:ℝ)/4)/(4*(1+t))))≤c₂*(eps/d) := by
  let c := 1/(32*(1+2*T))
  have hc0 : 0<c := by unfold c; positivity
  have Hlim : Tendsto (fun r : ℕ => exp ((c/2)*(r:ℝ))/(r:ℝ)^(1:ℝ)) atTop atTop :=
    (tendsto_exp_mul_div_rpow_atTop 1 (c/2) (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Hlim.eventually (eventually_ge_atTop (1/c₂)),eventually_ge_atTop (1:ℕ)]
    with r hBig hr m d eps t card hm hma hd he hlog ht htT hcard
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hr0 : (0:ℝ)<r := by linarith
  have hR : sqrt (r:ℝ)≤r :=
    (sqrt_le_left hr0.le).2 (by nlinarith [mul_nonneg hr0.le (sub_nonneg.2 hr1)])
  have hCancel : (r:ℝ)≤c₂*exp ((c/2)*(r:ℝ)) := by
    rw [Real.rpow_one] at hBig
    have A := (div_le_div_iff₀ hc hr0).1 hBig
    simpa [mul_comm] using A
  have hExp : γ*r + -((r:ℝ)/4)/(4*(1+t))≤ -(c*r) := by
    have A := div_le_div_of_nonneg_left (show 0≤(r:ℝ)/4 by positivity)
      (show 0<4*(1+t) by positivity) (show 4*(1+t)≤4*(1+2*T) by linarith)
    have E : (r:ℝ)/4/(4*(1+2*T))=2*c*r := by
      unfold c
      field_simp [show 1+2*T≠0 by positivity]
      ring
    rw [E] at A
    have hG : γ≤c := hγ
    rw [neg_div]
    linarith only [A,mul_le_mul_of_nonneg_right hG hr0.le]
  have hBm : β*m/32≤(c/2)*r := by
    have hcD : 1/(64*(1+2*T))=c/2 := by
      unfold c
      field_simp [show 1+2*T≠0 by positivity]
      ring
    rw [hcD] at hαβ
    calc
      β*m/32 = (β/32)*m := by ring
      _ ≤ (β/32)*(α*r) := mul_le_mul_of_nonneg_left hma (by positivity)
      _ = (β/32*α)*r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hαβ hr0.le
  calc
    _ ≤ sqrt r*(exp (γ*r)*exp (-((r:ℝ)/4)/(4*(1+t)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (exp_nonneg _)) (sqrt_nonneg _)
    _ ≤ sqrt r*exp (-(c*r)) := by
      rw [← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hExp) (sqrt_nonneg _)
    _ ≤ (c₂*exp ((c/2)*r))*exp (-(c*r)) :=
      mul_le_mul_of_nonneg_right (hR.trans hCancel) (exp_nonneg _)
    _ = c₂*exp (-((c/2)*r)) := by
      rw [mul_assoc,← exp_add]
      congr 2
      ring
    _ ≤ c₂*(eps/d) := mul_le_mul_of_nonneg_left
      (wrapped_global_exp_from_log hd he (hlog.trans hBm)) hc.le

theorem wrapped_global_late_weight_budget {β L : ℝ} (hβ : 0<β) (_hL : 0≤L) :
    ∀ᶠ m : ℕ in atTop, ∀ d eps R : ℝ,
      1≤d → 0<eps → R≤d → log (d/eps)≤β*(m:ℝ)/32 →
      exp (-(β/16)*(m:ℝ))*(1+R+L)≤eps/2 := by
  have hT : Tendsto (fun m : ℕ => exp ((β/32)*(m:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp (((tendsto_const_mul_atTop_of_pos (by positivity : 0<β/32)).2
      tendsto_id).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hT.eventually (eventually_ge_atTop (2*(2+L)))] with m hm d eps R hd he hR hlog
  have hd0 : 0<d := by linarith
  have hD : 1+R+L≤(2+L)*d := by nlinarith [mul_nonneg (sub_nonneg.2 hd) (show 0≤L by assumption)]
  have hSmall : exp (-((β/32)*(m:ℝ)))≤eps/d :=
    wrapped_global_exp_from_log hd0 he (by linarith only [hlog])
  have hconst : exp (-((β/32)*(m:ℝ)))*(2+L)≤1/2 := by
    rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
    linarith
  calc
    _ = (exp (-((β/32)*(m:ℝ)))*exp (-((β/32)*(m:ℝ))))*(1+R+L) := by
      rw [← exp_add]
      congr 2
      ring
    _ ≤ (exp (-((β/32)*(m:ℝ)))*exp (-((β/32)*(m:ℝ))))*((2+L)*d) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ (exp (-((β/32)*(m:ℝ)))*(eps/d))*((2+L)*d) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSmall (exp_nonneg _)) (by positivity)
    _ = (exp (-((β/32)*(m:ℝ)))*(2+L))*eps := by field_simp [hd0.ne']
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hconst he.le]

theorem wrapped_global_size_visibility_budget {k d m β w : ℝ}
    (hk : 0<k) (hd : 2≤d) (hm : 0≤m) (hmd : m≤d)
    (_hb0 : 0≤β) (hb : β≤1) (hw : 1≤w)
    (hK : k≤1+β*m/(10*w)) : d⁻¹^2+1/k≤2/k := by
  have hw0 : 0<10*w := by linarith
  have hd0 : 0<d := by linarith
  have hW : β*m/(10*w)≤m/10 := by
    apply (div_le_iff₀ hw0).2
    nlinarith [mul_nonneg hm (sub_nonneg.2 hw),mul_le_mul_of_nonneg_right hb hm]
  have hKD : k≤d := by linarith
  have hSq : k≤d^2 := by nlinarith [mul_nonneg hd0.le (show 0≤d-1 by linarith)]
  have hInv : d⁻¹^2≤1/k := by
    rw [inv_pow,one_div]
    exact inv_anti₀ hk hSq
  calc
    _ ≤ 1/k+1/k := add_le_add hInv le_rfl
    _ = 2/k := by ring

theorem wrapped_global_rho_smallness {T t d eps c₂ : ℝ} (_hT : 0<T) (_ht : 0<t) (htT : t≤2*T)
    (hd : 0<d) (he : 0<eps) (hc : 0<c₂)
    (hLarge : 16*c₂*sqrt (2*T)≤d) :
    sqrt t*(4*(c₂*(eps/d)))≤eps/4 := by
  have h := mul_le_mul_of_nonneg_left (sqrt_le_sqrt htT) (by positivity : 0≤16*c₂)
  calc
    _ = (16*c₂*sqrt t)*eps/(4*d) := by ring
    _ ≤ d*eps/(4*d) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.trans hLarge) he.le) (by positivity)
    _ = _ := by field_simp [hd.ne']

end
end DiffusionLower.Revision20261203
