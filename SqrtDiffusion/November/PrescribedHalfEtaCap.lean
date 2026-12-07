import SqrtDiffusion.November.DyadicRunCount
import SqrtDiffusion.November.CapArithmetic

open Real SqrtDiffusion.Algorithm.UniformDyadicSelector
noncomputable section
namespace SqrtDiffusion.November

/-- The Appendix D upper bound on the rounded coarse length implies that the
prescribed cap already covers every fine cell for η ≥ 1/2 and C_M ≥ 2.
This is pathwise for every estimate stream on the original adaptive sampler. -/
theorem prescribed_half_eta_cannot_exhaust {η U dbar d σ hc hf p CM : ℝ}
    (hη : 1/2 ≤ η) (hU : 0 ≤ U) (hdbar : 0 < dbar) (hσ : 0 < σ) (hhc : 0 < hc)
    (hp : 0 ≤ p) (hCM : 2 ≤ CM)
    (coarse : hc ≤ 4*σ/max (η*dbar) (sqrt dbar)) (J : ℕ) :
    let N := ⌈U*dbar/(4*σ)⌉₊
    let M := prescribedCap CM U hc J p d
    N ≤ M ∧ ∀ est : ℕ → ℝ, fullVisits N J hf σ est ≤ M ∧
      run N J hf σ est (min M (fullVisits N J hf σ est)) = N := by
  intro N M
  have hηp : 0 < η := by linarith
  have hm : 0 < max (η*dbar) (sqrt dbar) := lt_of_lt_of_le (mul_pos hηp hdbar) (le_max_left _ _)
  have hb : η*dbar ≤ 4*σ/hc := (le_max_left _ _).trans ((le_div_iff₀ hhc).mpr (by
    simpa only [mul_comm] using (le_div_iff₀ hm).mp coarse))
  have dh : dbar*hc ≤ 8*σ := by
    have h := (le_div_iff₀ hhc).mp (show dbar/2 ≤ 4*σ/hc by
      nlinarith only [hb,mul_le_mul_of_nonneg_right hη hdbar.le])
    linarith only [h]
  have gr : U*dbar/(4*σ) ≤ 2*U/hc := (div_le_div_iff₀ (by positivity) hhc).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left dh hU])
  rw [mul_div_assoc 2 U hc] at gr
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ U*dbar/(4*σ) by positivity)
  have bonus : 0 ≤ p*U*(sqrt d+U) := by positivity
  have mult := mul_le_mul_of_nonneg_right hCM (show 0 ≤ 1+U/hc+(J:ℝ)+p*U*(sqrt d+U) by positivity)
  have cap := Nat.le_ceil (CM*(1+U/hc+(J:ℝ)+p*U*(sqrt d+U)))
  have nle : (N:ℝ) ≤ M := by
    dsimp only [N,M,prescribedCap]
    linarith only [gr,ceil,mult.trans cap,bonus,Nat.cast_nonneg (α := ℝ) J]
  have nm : N ≤ M := by exact_mod_cast nle
  refine ⟨nm,fun est ↦ ?_⟩
  have K : fullVisits N J hf σ est ≤ M := (Nat.find_min' (p := fun t ↦ run N J hf σ est t = N) _ (run_terminal N J hf σ est)).trans nm
  exact ⟨K,(capped_run_terminal_iff N J M hf σ est).mpr K⟩

end SqrtDiffusion.November
