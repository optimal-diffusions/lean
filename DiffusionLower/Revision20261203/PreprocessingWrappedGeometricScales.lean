import DiffusionLower.Revision20261203.PreprocessingWrappedThresholdScale

/-! Physical choice of the gate interval and its separation margin.
Explicitly enough slack remains for the proof's +1 transition strip. -/
open Real Set Filter
open scoped Topology

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3000000

def wrappedGateGeometryRate (T : ℝ) := 1/(32*(1+2*T))

theorem wrapped_gate_geometry_rate_pos {T : ℝ} (hT : 0<T) : 0<wrappedGateGeometryRate T := by
  unfold wrappedGateGeometryRate
  positivity

theorem wrapped_gate_geometry_gap {T r t d : ℝ} (hT : 0<T) (_hr : 0≤r) (ht : 0<t) (htT : t≤2*T)
    (hLarge : 1≤wrappedGateGeometryRate T*sqrt r) (hD : sqrt r/2≤d) :
    2*(wrappedGateGeometryRate T*sqrt r)+1+wrappedGateGeometryRate T*sqrt r≤d/(4*(1+t)) := by
  let a := wrappedGateGeometryRate T*sqrt r
  calc
    _ = 3*a+1 := by unfold a; ring
    _ ≤ 4*a := by linarith only [hLarge]
    _ = (sqrt r/2)/(4*(1+2*T)) := by
      unfold a wrappedGateGeometryRate
      field_simp [show 1+2*T≠0 by positivity]; ring
    _ ≤ d/(4*(1+2*T)) := div_le_div_of_nonneg_right hD (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith only [hD,sqrt_nonneg r])
      (by positivity) (by linarith)

theorem wrapped_eventually_poly_le_positive_exp (c : ℝ) (hc : 0<c) (k : ℕ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C*(m:ℝ)^k ≤ exp (c*m) := by
  have hT := (tendsto_exp_mul_div_rpow_atTop (k:ℝ) c hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ((hT.eventually (eventually_ge_atTop C)).and (eventually_ge_atTop (1:ℕ))).mono ?_
  intro m ⟨hm,hm'⟩
  have hp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  change C≤exp (c*m)/(m:ℝ)^(k:ℝ) at hm
  rw [Real.rpow_natCast] at hm
  exact (le_div_iff₀ (pow_pos hp _)).1 hm

theorem wrapped_gate_geometry_eventual {T : ℝ} (hT : 0<T) :
    ∀ᶠ r : ℕ in atTop, 2≤wrappedGateGeometryRate T*sqrt (r:ℝ) := by
  have h := wrapped_gate_geometry_rate_pos hT
  obtain ⟨r₀,hr₀⟩ := exists_nat_ge ((2/wrappedGateGeometryRate T)^2)
  filter_upwards [eventually_ge_atTop r₀] with r hr
  have hr' : (r₀:ℝ)≤r := by exact_mod_cast hr
  have hS : 2/wrappedGateGeometryRate T≤sqrt (r:ℝ) :=
    (le_sqrt (by positivity) (by positivity)).2 (hr₀.trans hr')
  have hM := mul_le_mul_of_nonneg_right hS h.le
  rwa [div_mul_cancel₀ _ h.ne',mul_comm] at hM

theorem wrapped_label_oracle_scale_budgets
    {T L C β : ℝ} (hT : 1<T) (hL : 0≤L) (hC : 0<C) (hb : 0<β) :
    ∃ α γ : ℝ, 0<α ∧ α≤1 ∧ 0<γ ∧
    (∀ᶠ r : ℕ in atTop, ∀ (m d : ℕ) (eps : ℝ),
      1≤r → 1≤m → r≤d → (m:ℝ)≤α*r → 0<eps → log ((d:ℝ)/eps)≤β*m/32 →
      let u := wrappedGateGeometryRate T*sqrt (r:ℝ)
      let b := (r:ℝ)/4
      let K := exp (C*m)
      let R := sqrt (r:ℝ)
      (∀ t : ℝ, 1/2≤t → t≤2*T →
        exp (γ*r)*exp (-b/(4*(1+t)))≤1/4 ∧
        sqrt t*(exp (-u^2/2)*K*(1+L+R)+2*exp (-u^2/2)*K^2*(1+L+R))≤eps/4)) := by
  let s := wrappedGateGeometryRate T
  let c := s^2/2
  let α := min 1 (c/(2*(2*C+β/32)))
  let γ := 1/(32*(1+2*T))
  have hT' : 0<T := by linarith
  have hs : 0<s := wrapped_gate_geometry_rate_pos hT'
  have hc : 0<c := by unfold c; positivity
  have hα : 0<α := lt_min zero_lt_one (by unfold c; positivity)
  have hα1 : α≤1 := min_le_left _ _
  have hγ : 0<γ := by unfold γ; positivity
  refine ⟨α,γ,hα,hα1,hγ,?_⟩
  filter_upwards [wrapped_eventually_poly_le_positive_exp γ hγ 0 4,
    wrapped_eventually_poly_le_positive_exp (c/2) (by positivity) 0 (12*sqrt (2*T)*(2+L))]
    with r hFour hTail m d eps hr _hm hrd hmα he hTol u b K R t ht htT
  have hdr : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
  have hmd : (r:ℝ)≤d := by exact_mod_cast hrd
  have hR : R≤d := by
    apply le_trans _ hmd
    unfold R
    apply (sqrt_le_left (show 0≤(r:ℝ) by positivity)).2
    nlinarith only [mul_nonneg (show 0≤(r:ℝ) by positivity) (sub_nonneg.2 hr')]
  have hε : exp (-(β/32)*m) ≤ eps/(d:ℝ) := by
    have H := exp_le_exp.2 hTol
    rw [exp_log (by positivity)] at H
    rw [show -(β/32)*(m:ℝ)=-(β*m/32) by ring,exp_neg]
    have W := (inv_le_inv₀ (exp_pos _) (div_pos hdr he)).2 H
    rwa [inv_div] at W
  have hu : u^2/2=c*r := by
    unfold u c s
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg r)]
    ring
  have hAlpha : (2*C+β/32)*m≤c*r/2 := by
    have H := hmα.trans (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ)
      (c/(2*(2*C+β/32)))) (show 0≤(r:ℝ) by positivity))
    apply (mul_le_mul_of_nonneg_left H (by positivity : 0≤2*C+β/32)).trans_eq
    field_simp
  constructor
  · rw [←exp_add]
    have hExp : γ*r + -b/(4*(1+t)) ≤ -(γ*r) := by
      have Hb : 0≤b := by unfold b; positivity
      have H := div_le_div_of_nonneg_left Hb (by positivity : 0<4*(1+t)) (by linarith : 4*(1+t)≤4*(1+2*T))
      have E : b/(4*(1+2*T))=2*γ*r := by
        unfold γ b
        field_simp [show 1+2*T≠0 by positivity]; ring
      rw [E] at H
      rw [neg_div]
      linarith only [H]
    refine (exp_le_exp.2 hExp).trans ?_
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    have H : (4:ℝ)≤exp (γ*r) := by simpa only [pow_zero,mul_one] using hFour
    norm_num at *
    exact H
  · have hKt : 1≤K := one_le_exp (by positivity)
    have hKs : K^2=exp ((2*C)*m) := by unfold K; rw [pow_two,←exp_add]; congr 1; ring
    have hNi : exp (-u^2/2)*K^2≤exp (-(c/2)*r)*exp (-(β/32)*m) := by
      rw [show -u^2/2=-(u^2/2) by ring,hu,hKs,←exp_add,←exp_add]
      apply exp_le_exp.2
      linarith only [hAlpha]
    have hL' : 1+L+R≤(2+L)*(d:ℝ) := by
      have H : 1≤(d:ℝ) := hr'.trans hmd
      nlinarith only [hR,H,mul_nonneg (sub_nonneg.2 H) hL]
    have hKt' : K≤K^2 := by nlinarith only [mul_nonneg (sub_nonneg.2 hKt) (zero_le_one.trans hKt)]
    have hReduce : exp (-u^2/2)*K*(1+L+R)+2*exp (-u^2/2)*K^2*(1+L+R)≤
        3*(exp (-u^2/2)*K^2)*((2+L)*(d:ℝ)) := by
      have HA := mul_le_mul (mul_le_mul_of_nonneg_left hKt' (exp_nonneg (-u^2/2))) hL' (by positivity) (by positivity)
      have HB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL'
        (show 0≤exp (-u^2/2)*K^2 by positivity)) (by norm_num : (0:ℝ)≤2)
      linarith only [HA,HB]
    have hsqrt : sqrt t≤sqrt (2*T) := sqrt_le_sqrt htT
    have hExp' : exp (-(c/2)*r)*(12*sqrt (2*T)*(2+L))≤1 := by
      rw [show -(c/2)*(r:ℝ)=-(c/2*r) by ring,exp_neg,inv_mul_eq_div]
      apply (div_le_iff₀ (exp_pos _)).2
      simpa only [pow_zero,mul_one,one_mul] using hTail
    calc
      _ ≤ sqrt (2*T)*(3*(exp (-u^2/2)*K^2)*((2+L)*(d:ℝ))) :=
        mul_le_mul hsqrt hReduce (by positivity) (sqrt_nonneg _)
      _ ≤ sqrt (2*T)*(3*(exp (-(c/2)*r)*(eps/(d:ℝ)))*((2+L)*(d:ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hNi.trans (mul_le_mul_of_nonneg_left hε (exp_nonneg _))
      _ = exp (-(c/2)*r)*(12*sqrt (2*T)*(2+L))*(eps/4) := by
        field_simp
        ring
      _ ≤ eps/4 := mul_le_of_le_one_left (by positivity) hExp'

end
end DiffusionLower.Revision20261203
