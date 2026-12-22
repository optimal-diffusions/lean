import DiffusionLower.Revision20261203.PreprocessingAmbientActualConditional

/-! Explicit finite tiny-tolerance thresholds. Coupling the two
Bernoulli labels directly is enough: in the tiny branch the training
budget is exponentially smaller than the inverse metric tolerance. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3000000

variable {d N : ℕ} {δ esc α : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

private theorem ambient_tiny_log_monotone {d δ x y : ℝ} (hd : 0<d) (hδ : 0<δ)
    (hx : 0<x) (hxy : x≤y) :
    log (d/(δ*y))≤log (d/(δ*x)) := by
  have hy := hx.trans_le hxy
  exact log_le_log (by positivity : 0<d/(δ*y)) (div_le_div_of_nonneg_left hd.le (by positivity)
    (mul_le_mul_of_nonneg_left hxy hδ.le))

private theorem ambient_tiny_beta_cap : exp (-(64:ℝ))≤1/4 := by
  rw [exp_neg,one_div]
  apply inv_anti₀ (by norm_num)
  linarith only [add_one_le_exp (64:ℝ)]

theorem actual_ambient_tiny_ordinary_H_necessary
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1) (hα : 0<α)
    (hα0 : α≤exp (-64)/64) (hα1 : α≤1/4096)
    (hSmall : (N:ℝ)*(4096*α^2)≤1/2) (kind : TrainingKind)
    (hAcc : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc 3072 →
      (∫ x, ambientConditionalLoss true A F fresh I x
        ∂((Measure.pi (fun _ : Fin N => diffusionObservation kind δ I.prior)).prod offline))≤α) :
    esc^2 < 81920*α^2/log (d/(δ*α)) := by
  by_contra! hEsc
  let β := 4096*α^2
  have hβ0 : 0<β := by unfold β; positivity
  have hβa : β≤α := by
    unfold β
    nlinarith only [mul_le_mul_of_nonneg_right hα1 hα.le]
  have hβ : β≤exp (-64) := hβa.trans (hα0.trans
    (div_le_self (exp_pos _).le (by norm_num)))
  have hβ1 : β≤1/4 := hβ.trans ambient_tiny_beta_cap
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd
  let l := log (sqrt (d/(2*β))/(4*sqrt δ*log (1/β)))
  obtain ⟨_,_,_,_,hl,hLog,_,_,_,_⟩ := ambient_parameters_calibrated hdR hδ hδ1 hβ0 hβ
  have hComp : log (d/(δ*α))≤log (d/(δ*β)) :=
    ambient_tiny_log_monotone (by linarith only [hdR]) hδ hβ0 hβa
  have hLA : 0<log (d/(δ*α)) := by
    apply log_pos
    apply (one_lt_div (by positivity : 0<δ*α)).2
    nlinarith only [hdR,hα1,mul_le_mul_of_nonneg_right hδ1 hα.le]
  have hErr : 5*(1:ℝ)^2*(β/l)≤esc^2 := by
    norm_num
    refine le_trans ?_ hEsc
    calc
      5*(β/l) = 20480*α^2/l := by unfold β; ring
      _ ≤ 20480*α^2/(log (d/(δ*α))/4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          ((div_le_div_of_nonneg_right hComp (by norm_num)).trans hLog)
      _ = _ := by ring
  have hS : sqrt β=64*α := by
    unfold β
    rw [sqrt_mul (by norm_num : (0:ℝ)≤4096),sqrt_sq hα.le]
    norm_num
  have hSep : 4*α<1*sqrt β/(6*sqrt 3) := by
    rw [hS]
    apply (lt_div_iff₀ (by positivity : (0:ℝ)<6*sqrt 3)).2
    have H : sqrt (3:ℝ)≤2 := by
      have J := sqrt_le_sqrt (show (3:ℝ)≤(2:ℝ)^2 by norm_num)
      rw [sqrt_sq (by norm_num : (0:ℝ)≤2)] at J
      exact J
    nlinarith only [mul_le_mul_of_nonneg_left H hα.le,hα]
  exact actual_ambient_tiny_conditional_accuracy_incompatible true A F offline fresh hd hδ hδ1
    hβ0 hβ hβ1 zero_le_one le_rfl hErr kind (by simpa only [one_mul] using hSmall)
    hα.le hSep hAcc

theorem actual_ambient_tiny_TV_necessary
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1) (hα : 0<α)
    (hα0 : α≤exp (-64)/24) (hSmall : (N:ℝ)*(24*α)≤1/2) (kind : TrainingKind)
    (hAcc : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc 3072 →
      (∫ x, ambientConditionalLoss false A F fresh I x
        ∂((Measure.pi (fun _ : Fin N => diffusionObservation kind δ I.prior)).prod offline))≤α) :
    esc^2 < (11520/exp (-64))*α^2/log (exp 1*d/δ) := by
  by_contra! hEsc
  let β := exp (-(64:ℝ))
  let h := 24*α/β
  have hβ0 : 0<β := exp_pos _
  have hβ1 : β≤1/4 := ambient_tiny_beta_cap
  have hh : 0≤h := by unfold h; positivity
  have hh1 : h≤1 := by unfold h; exact (div_le_one hβ0).2 (by linarith only [hα0])
  have hProd : h*β=24*α := by unfold h; field_simp [hβ0.ne']
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd
  let l := log (sqrt (d/(2*β))/(4*sqrt δ*log (1/β)))
  obtain ⟨_,_,_,_,hl,hLog,_,_,_,_⟩ :=
    ambient_parameters_calibrated hdR hδ hδ1 hβ0 (show β≤exp (-64) from le_rfl)
  have hG : exp 1*d/δ≤d/(δ*β) := by
    have hb : exp 1*β≤1 := by
      unfold β
      rw [← exp_add]
      exact exp_le_one_iff.2 (by norm_num)
    apply (le_div_iff₀ (mul_pos hδ hβ0)).2
    calc
      _ = (exp 1*β)*(d:ℝ) := by field_simp [hδ.ne']
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg d)
  have hPos : 0<log (exp 1*d/δ) := by
    apply log_pos
    apply (one_lt_div hδ).2
    have he : 1<exp (1:ℝ) := one_lt_exp_iff.2 zero_lt_one
    nlinarith only [hδ1,mul_lt_mul_of_pos_right he (show (0:ℝ)<d by linarith only [hdR]),hdR]
  have hC := log_le_log (by positivity : 0<exp 1*(d:ℝ)/δ) hG
  have hErr : 5*h^2*(β/l)≤esc^2 := by
    refine le_trans ?_ hEsc
    calc
      _ = ((2880/β)*α^2)/l := by unfold h; field_simp [hβ0.ne']; ring
      _ ≤ ((2880/β)*α^2)/(log (exp 1*d/δ)/4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          ((div_le_div_of_nonneg_right hC (by norm_num)).trans hLog)
      _ = _ := by change _=(11520/β)*α^2/log (exp 1*d/δ); ring
  refine actual_ambient_tiny_conditional_accuracy_incompatible false A F offline fresh hd hδ hδ1
    hβ0 (show β≤exp (-64) from le_rfl) hβ1 hh hh1 hErr kind ?_ hα.le ?_ hAcc
  · rw [hProd]; exact hSmall
  · change 4*α<h*β/3
    rw [hProd]
    linarith only [hα]

end
end DiffusionLower.Revision20261203
