import DiffusionLower.Revision20261203.PreprocessingWrappedGlobalGeometry

/-! Scalar rate and numerical target-mass margins for the original wrapped experiment. -/
open Real Filter
open scoped ENNReal Topology

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3000000

theorem wrapped_global_payload_recognition_eventual :
    ∀ᶠ m : ℕ in atTop, (2/exp 1)^((m:ℝ)/2)≤1/4 := by
  have hc : 0<1-log 2 := by
    rw [sub_pos,←log_exp 1]
    exact log_lt_log (by norm_num) exp_one_gt_two
  let C := log 4/(1-log 2)*2
  obtain ⟨n,hn⟩ := exists_nat_ge C
  filter_upwards [eventually_ge_atTop n] with m hm
  have hN : (n:ℝ)≤m := by exact_mod_cast hm
  have h : log 4≤(1-log 2)*((m:ℝ)/2) := by
    have h0 : log 4/(1-log 2)≤(m:ℝ)/2 := by
      have H : C≤m := hn.trans hN
      unfold C at H
      linarith
    have H := (div_le_iff₀ hc).1 h0
    simpa [mul_comm] using H
  rw [Real.rpow_def_of_pos (by positivity),log_div (by norm_num) (exp_ne_zero _),log_exp,
    ← exp_log (by norm_num : (0:ℝ)<1/4)]
  apply exp_le_exp.2
  rw [show (1/4:ℝ)=4⁻¹ by norm_num,log_inv]
  nlinarith only [h]

theorem wrapped_global_target_mass_numeric {p₁ p₂ t : ℝ}
    (hp₁ : p₁≤1/16) (hp₂ : p₂≤1/16) (ht : t≤1/4) :
    ENNReal.ofReal (1/4) ≤ (1/2)*
        ((1-ENNReal.ofReal p₁)-ENNReal.ofReal p₂)*ENNReal.ofReal (1-t) := by
  have h1 := ENNReal.ofReal_le_ofReal hp₁
  have h2 := ENNReal.ofReal_le_ofReal hp₂
  have h3 : ENNReal.ofReal (3/4)≤ENNReal.ofReal (1-t) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h4 : ((1-ENNReal.ofReal (1/16))-ENNReal.ofReal (1/16))≤
       (1-ENNReal.ofReal p₁)-ENNReal.ofReal p₂ :=
    tsub_le_tsub (tsub_le_tsub le_rfl h1) h2
  calc
    _ ≤ (1/2)*((1-ENNReal.ofReal (1/16))-ENNReal.ofReal (1/16))*ENNReal.ofReal (3/4) := by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub (1:ℝ) (by norm_num : 0≤(1/16:ℝ)),
        ← ENNReal.ofReal_sub (1-1/16:ℝ) (by norm_num : 0≤(1/16:ℝ))]
      rw [mul_assoc,← ENNReal.ofReal_mul (by norm_num : 0≤(1-1/16-1/16:ℝ))]
      rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
        ← ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl h4) h3

theorem wrapped_global_log_normalizer {C L : ℝ} (hC : 0≤C) (hL : log 2≤L) :
    C+4*L≤(C/log 2+4)*L := by
  have h₂ : 0<log 2 := log_pos (by norm_num)
  have H := mul_le_mul_of_nonneg_left hL (div_nonneg hC h₂.le)
  rw [div_mul_cancel₀ _ h₂.ne'] at H
  nlinarith only [H]

theorem wrapped_global_sqrt_rate {α d m L Lbar c k : ℝ}
    (hα : 0<α) (_hd : 0≤d) (hL : 0<L) (hLb : 0<Lbar) (hc : 0<c)
    (hm : α*d/32≤m) (hCap : Lbar≤c*L) (_hk : 0≤k)
    (hK : sqrt (m/Lbar)≤k) :
    sqrt (α/(32*c))*sqrt (d/L)≤k := by
  have hml : 0≤m := (by positivity : 0≤α*d/32).trans hm
  rw [←sqrt_mul (by positivity : 0≤α/(32*c))]
  refine (sqrt_le_sqrt ?_).trans hK
  have hL2 : 0<c*L := by positivity
  calc
    _ = (α*d/32)/(c*L) := by ring
    _ ≤ m/(c*L) := div_le_div_of_nonneg_right hm hL2.le
    _ ≤ m/Lbar := div_le_div_of_nonneg_left hml hLb hCap

end
end DiffusionLower.Revision20261203
