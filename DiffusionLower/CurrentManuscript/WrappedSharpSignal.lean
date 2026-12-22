import DiffusionLower.Revision20261203.PreprocessingWrappedGlobalRates

/-! A near-half target mass leaves a positive gap after the source's .49 TV tolerance. -/
noncomputable section
open Real Filter
open scoped ENNReal Topology
namespace DiffusionLower.CurrentManuscript
theorem current_wrapped_payload_recognition_eventual :
    ∀ᶠ m : ℕ in atTop, (2/exp 1)^((m:ℝ)/2)≤1/1000 := by
  have hc : 0<1-log 2 := by
    rw [sub_pos,←log_exp 1]
    exact log_lt_log (by norm_num) exp_one_gt_two
  let C := log 1000/(1-log 2)*2
  obtain ⟨n,hn⟩ := exists_nat_ge C
  filter_upwards [eventually_ge_atTop n] with m hm
  have hN : (n:ℝ)≤m := by exact_mod_cast hm
  have h : log 1000≤(1-log 2)*((m:ℝ)/2) := by
    have h0 : log 1000/(1-log 2)≤(m:ℝ)/2 := by
      have H : C≤m := hn.trans hN
      unfold C at H
      linarith
    have H := (div_le_iff₀ hc).1 h0
    simpa [mul_comm] using H
  rw [Real.rpow_def_of_pos (by positivity),log_div (by norm_num) (exp_ne_zero _),log_exp,
    ← exp_log (by norm_num : (0:ℝ)<1/1000)]
  apply exp_le_exp.2
  rw [show (1/1000:ℝ)=1000⁻¹ by norm_num,log_inv]
  nlinarith only [h]

theorem current_wrapped_target_mass_numeric {p₁ p₂ t : ℝ}
    (hp₁ : p₁≤1/2000) (hp₂ : p₂≤1/2000) (ht : t≤1/1000) :
    ENNReal.ofReal (499/1000) ≤ (1/2)*
        ((1-ENNReal.ofReal p₁)-ENNReal.ofReal p₂)*ENNReal.ofReal (1-t) := by
  have h1 := ENNReal.ofReal_le_ofReal hp₁
  have h2 := ENNReal.ofReal_le_ofReal hp₂
  have h3 : ENNReal.ofReal (999/1000)≤ENNReal.ofReal (1-t) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h4 : ((1-ENNReal.ofReal (1/2000))-ENNReal.ofReal (1/2000))≤
       (1-ENNReal.ofReal p₁)-ENNReal.ofReal p₂ :=
    tsub_le_tsub (tsub_le_tsub le_rfl h1) h2
  calc
    _ ≤ (1/2)*((1-ENNReal.ofReal (1/2000))-ENNReal.ofReal (1/2000))*ENNReal.ofReal (999/1000) := by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub (1:ℝ) (by norm_num : 0≤(1/2000:ℝ)),
        ← ENNReal.ofReal_sub (1-1/2000:ℝ) (by norm_num : 0≤(1/2000:ℝ))]
      rw [mul_assoc,← ENNReal.ofReal_mul (by norm_num : 0≤(1-1/2000-1/2000:ℝ))]
      rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
        ← ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl h4) h3


theorem current_wrapped_recognition_gap {risk blind : ℝ}
    (hr : risk≤49/100) (hb : blind≤1/1000) :
    (1/200:ℝ)≤(499/1000)*(1-1/1000)-risk-blind := by linarith

end DiffusionLower.CurrentManuscript
