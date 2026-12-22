import DiffusionLower.Revision20261203.AmbientParameters

/-! Calibrate the original untruncated ambient construction separately
for Hellinger and TV, without any min(k,·) or tiny-error branch. -/

open Real

namespace DiffusionLower.Revision20261203

theorem ambient_hellinger_loss_calibrated {d δ ε : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε0 : ε ≤ exp (-64)/32) (hε1 : ε ≤ 1/1024) :
    let β := 1024*ε^2
    let r := 4*sqrt δ*log (1/β)
    let R := sqrt (d/(2*β))
    let J := log (R/r)
    let b := β/J
    0 < β ∧ β ≤ exp (-64) ∧ 5*b ≤ 20480*ε^2/log (d/(δ*ε)) := by
  let β := 1024*ε^2
  let L := log (d/(δ*ε))
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : β ≤ ε := by
    have H := mul_le_mul_of_nonneg_right hε1 hε.le
    unfold β
    nlinarith
  have hE : exp (-(64:ℝ)) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have hβMax : β ≤ exp (-64) := by
    have H : (32*ε)^2 ≤ (exp (-64))^2 :=
      (sq_le_sq₀ (by positivity) (exp_pos _).le).2 (by linarith)
    unfold β
    nlinarith [mul_nonneg (exp_pos (-(64:ℝ))).le (sub_nonneg.mpr hE)]
  obtain ⟨_,_,_,_,hJ1,hJ,_,_,_,_⟩ := ambient_parameters_calibrated hd hδ hδ1 hβ hβMax
  have hL : L ≤ log (d/(δ*β)) := log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left hβ' hδ.le))
  have hL0 : 0 < L := by
    apply log_pos
    apply (lt_div_iff₀ (mul_pos hδ hε)).2
    have hδε : δ*ε ≤ ε := by simpa using mul_le_mul_of_nonneg_right hδ1 hε.le
    nlinarith
  let J := log (sqrt (d/(2*β))/(4*sqrt δ*log (1/β)))
  change 0 < β ∧ β ≤ exp (-64) ∧ 5*(β/J) ≤ 20480*ε^2/L
  have hJlow : L/4 ≤ J := (div_le_div_of_nonneg_right hL (by norm_num)).trans hJ
  refine ⟨hβ,hβMax,?_⟩
  calc
    _ = (5*β)/J := by ring
    _ ≤ (5*β)/(L/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hJlow
    _ = _ := by unfold β; ring

theorem ambient_tv_loss_calibrated {d δ ε : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε0 : ε ≤ exp (-64)/12) :
    let β := exp (-(64:ℝ))
    let r := 4*sqrt δ*log (1/β)
    let R := sqrt (d/(2*β))
    let J := log (R/r)
    let b := β/J
    let h := 12*ε/β
    0 < β ∧ 0 ≤ h ∧ h ≤ 1 ∧ h*β = 12*ε ∧
      5*h^2*b ≤ (2880/β)*ε^2/log (exp 1*d/δ) := by
  let β := exp (-(64:ℝ))
  let h := 12*ε/β
  let L := log (exp 1*d/δ)
  have hβ : 0 < β := exp_pos _
  have hE : exp (1:ℝ)*β ≤ 1 := by unfold β; rw [← exp_add]; exact exp_le_one_iff.2 (by norm_num)
  have hL : L ≤ log (d/(δ*β)) := by
    apply log_le_log (by positivity)
    apply (le_div_iff₀ (mul_pos hδ hβ)).2
    have he : exp 1*d/δ*(δ*β)=d*(exp 1*β) := by field_simp
    rw [he]
    simpa using mul_le_mul_of_nonneg_left hE (show 0 ≤ d by linarith)
  have hL0 : 0 < L := by
    have hExp : (1:ℝ) < exp 1 := by simp
    apply log_pos
    apply (lt_div_iff₀ hδ).2
    have H := mul_le_mul_of_nonneg_left hd (exp_pos (1:ℝ)).le
    linarith
  obtain ⟨_,_,_,_,_,hJ,_,_,_,_⟩ := ambient_parameters_calibrated hd hδ hδ1 hβ le_rfl
  let J := log (sqrt (d/(2*β))/(4*sqrt δ*log (1/β)))
  have hJlow : L/4 ≤ J := (div_le_div_of_nonneg_right hL (by norm_num)).trans hJ
  change 0 < β ∧ 0 ≤ h ∧ h ≤ 1 ∧ h*β = 12*ε ∧
    5*h^2*(β/J) ≤ (2880/β)*ε^2/L
  refine ⟨hβ,(by unfold h; positivity),(div_le_iff₀ hβ).2 (by change 12*ε ≤ _; linarith),?_,?_⟩
  · unfold h; field_simp [hβ.ne']
  · calc
      _ = (5*h^2*β)/J := by ring
      _ ≤ (5*h^2*β)/(L/4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hJlow
      _ = _ := by unfold h; field_simp [hβ.ne',hL0.ne']; ring

end DiffusionLower.Revision20261203
