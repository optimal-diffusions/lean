import DiffusionLower.Revision20261203.CompactParameters

/-!
# Parameter choices for the compact Hellinger and TV tests

The two loss normalizations intentionally choose different tail masses.
The absolute numerical constants are one possible choice in Lemma 5.2.
-/

open Real

namespace DiffusionLower.Revision20261203

private theorem compact_beta0_le_quarter : exp (-(64:ℝ)) ≤ 1/4 := by
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos (64:ℝ))]
  have H := add_one_le_exp (64:ℝ)
  linarith

/-- Explicit Hellinger calibration, including the very small accuracy
branch where β=e^(-k/8). Here b carries the true logarithmic-span saving. -/
theorem compact_hellinger_loss_calibrated {d δ k ε : ℝ}
    (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 512 ≤ k)
    (hε : 0 < ε) (hε0 : ε ≤ exp (-64)/32) (hε1 : ε ≤ 1/1024) :
    let β := max (1024*ε^2) (exp (-k/8))
    let r := 4*sqrt (log (1/β))
    let R := min (exp (k/4)) (sqrt (d/(δ*β)))
    let J := log (R/r)
    let b := β/J
    let h := 32*ε/sqrt β
    let L := log (d/(δ*ε))
    0 < β ∧ β ≤ 1/4 ∧ 0 ≤ h ∧ h ≤ 1 ∧
      h^2 * β = 1024 * ε^2 ∧ exp (-k) ≤ b ∧
      h^2*b ≤ 65536*ε^2/min k L := by
  let β := max (1024*ε^2) (exp (-k/8))
  let r := 4*sqrt (log (1/β))
  let R := min (exp (k/4)) (sqrt (d/(δ*β)))
  let J := log (R/r)
  let b := β/J
  let h := 32*ε/sqrt β
  let L := log (d/(δ*ε))
  let Lβ := log (d/(δ*β))
  have hβmin : exp (-k/8) ≤ β := le_max_right _ _
  have hβ0 : 0 < β := (exp_pos _).trans_le hβmin
  have hβmax : β ≤ exp (-64) := by
    refine max_le ?_ (exp_le_exp.mpr (by linarith))
    have H : (32*ε)^2 ≤ (exp (-64))^2 :=
      (sq_le_sq₀ (by positivity) (exp_pos _).le).2 (by linarith)
    have hE : exp (-(64:ℝ)) ≤ 1 := exp_le_one_iff.2 (by norm_num)
    nlinarith [mul_nonneg (exp_pos (-(64:ℝ))).le (sub_nonneg.mpr hE)]
  have hβ1 : β ≤ 1/4 := hβmax.trans compact_beta0_le_quarter
  obtain ⟨_, _, hJ1, hJlow, _, _, hbMin, _, _⟩ :=
    compact_parameters_calibrated hd hδ0 hδ1 hβ0 hβmin hβmax
  have hs : 0 < sqrt β := sqrt_pos.mpr hβ0
  have hh0 : 0 ≤ h := by unfold h; positivity
  have hh1 : h ≤ 1 := (div_le_iff₀ hs).2 <| by
    rw [one_mul]
    apply le_sqrt_of_sq_le
    nlinarith [le_max_left (1024*ε^2) (exp (-k/8))]
  have hhβ : h^2*β = 1024*ε^2 := by
    unfold h
    field_simp [hs.ne']
    rw [sq_sqrt hβ0.le]
    ring
  have hδβ : 0 < δ*β := mul_pos hδ0 hβ0
  have hδε : 0 < δ*ε := mul_pos hδ0 hε
  have hL0 : 0 < L := by
    have hεlt : ε < 1 := by linarith
    have hδE : δ*ε < 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hδ1)]
    exact log_pos ((lt_div_iff₀ hδε).2 (by linarith))
  have hLbeta : min k L / 8 ≤ min k Lβ := by
    have hk0 : 0 ≤ k := by linarith
    rcases le_total (1024*ε^2) (exp (-k/8)) with hE | hE
    · have hβeq : β=exp (-k/8) := max_eq_right hE
      have hL1 : k/8 ≤ Lβ := by
        have hD : 1 ≤ d/δ := (le_div_iff₀ hδ0).2 (by linarith)
        have H : log (1/β) ≤ Lβ := by
          unfold Lβ
          apply log_le_log (by positivity)
          field_simp
          linarith
        rw [hβeq, one_div, log_inv, log_exp] at H
        linarith
      exact le_min (by linarith [min_le_left k L]) (by linarith [min_le_left k L])
    · have hβeq : β = 1024*ε^2 := max_eq_left hE
      have hβε : β ≤ ε := by
        rw [hβeq]
        nlinarith [mul_nonneg hε.le (show 0 ≤ 1-1024*ε by linarith)]
      have hLL : L ≤ Lβ := log_le_log (by positivity)
        (div_le_div_of_nonneg_left (by linarith) hδβ
          (mul_le_mul_of_nonneg_left hβε hδ0.le))
      exact le_min (by linarith [min_le_left k L]) (by linarith [min_le_right k L])
  have hJ : min k L / 64 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hm0 : 0 < min k L := lt_min (by linarith) hL0
  have hbScore : h^2*b ≤ 65536*ε^2/min k L := by
    calc
      _ = h^2*β/J := by unfold b; ring
      _ = 1024*ε^2/J := by rw [hhβ]
      _ ≤ 1024*ε^2/(min k L/64) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hJ
      _ = _ := by ring
  exact ⟨hβ0, hβ1, hh0, hh1, hhβ, hbMin, hbScore⟩

/-- Explicit TV choice: the base tail mass stays fixed while its relative
change is proportional to the TV tolerance. -/
theorem compact_tv_loss_calibrated {d δ k τ : ℝ}
    (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 512 ≤ k)
    (hτ : 0 < τ) (hτ0 : τ ≤ exp (-64)/12) :
    let β := exp (-(64:ℝ))
    let r := 4*sqrt (log (1/β))
    let R := min (exp (k/4)) (sqrt (d/(δ*β)))
    let J := log (R/r)
    let b := β/J
    let h := 12*τ/β
    let L := log (exp 1*d/δ)
    0 < β ∧ β ≤ 1/4 ∧ 0 ≤ h ∧ h ≤ 1 ∧
      h*β = 12*τ ∧ exp (-k) ≤ b ∧
      h^2*b ≤ (1152/β)*τ^2/min k L := by
  let β := exp (-(64:ℝ))
  let r := 4*sqrt (log (1/β))
  let R := min (exp (k/4)) (sqrt (d/(δ*β)))
  let J := log (R/r)
  let b := β/J
  let h := 12*τ/β
  let L := log (exp 1*d/δ)
  let Lβ := log (d/(δ*β))
  have hβ0 : 0 < β := exp_pos _
  have hβmin : exp (-k/8) ≤ β := exp_le_exp.mpr (by linarith)
  obtain ⟨_, _, hJ1, hJlow, _, _, hbMin, _, _⟩ :=
    compact_parameters_calibrated hd hδ0 hδ1 hβ0 hβmin le_rfl
  have hh0 : 0 ≤ h := by unfold h; positivity
  have hh1 : h ≤ 1 := (div_le_iff₀ hβ0).2 (by unfold β; linarith)
  have hhβ : h*β = 12*τ := div_mul_cancel₀ _ hβ0.ne'
  have hL0 : 0 < L := by
    apply log_pos ((lt_div_iff₀ hδ0).2 ?_)
    have hE : 1 < exp (1:ℝ) := one_lt_exp_iff.mpr (by norm_num)
    have H : exp (1:ℝ) ≤ exp 1*d := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (exp_pos _).le
    linarith
  have hL : L ≤ Lβ := by
    have hE : exp (1:ℝ)*β ≤ 1 := by
      unfold β
      rw [← exp_add]
      exact exp_le_one_iff.2 (by norm_num)
    apply log_le_log (by positivity)
    apply (le_div_iff₀ (mul_pos hδ0 hβ0)).2
    have he : exp (1:ℝ)*d/δ*(δ*β) = d*(exp 1*β) := by
      field_simp [hδ0.ne']
    rw [he]
    simpa using mul_le_mul_of_nonneg_left hE (show 0 ≤ d by linarith)
  have hJ : min k L / 8 ≤ J := by
    have H : min k L ≤ min k Lβ := le_min (min_le_left _ _) ((min_le_right _ _).trans hL)
    linarith
  have hJ0 : 0 < J := by linarith
  have hm0 : 0 < min k L := lt_min (by linarith) hL0
  have hS : h^2*β = 144*τ^2/β := by
    unfold h
    field_simp [hβ0.ne']
    ring
  have hbScore : h^2*b ≤ (1152/β)*τ^2/min k L := by
    calc
      _ = h^2*β/J := by unfold b; ring
      _ = (144*τ^2/β)/J := by rw [hS]
      _ ≤ (144*τ^2/β)/(min k L/8) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hJ
      _ = _ := by ring
  exact ⟨hβ0, compact_beta0_le_quarter, hh0, hh1, hhβ, hbMin, hbScore⟩

end DiffusionLower.Revision20261203
