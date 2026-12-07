import SqrtDiffusion.November.PersistenceSchedule

open Real SqrtDiffusion.Algorithm.UniformDyadicSelector
noncomputable section
namespace SqrtDiffusion.November

/-- Both reserves of the prescribed cap contribute to covering the entire fine grid. -/
theorem scheduled_full_grid_of_reserves {η U d₁ d ch p CM : ℝ}
    (hU : 0 < U) (hd : 1 ≤ d₁) (hch : 0 < ch) (hp : 0 < p)
    (hη : η ≤ 1) (hCM : 0 ≤ CM)
    (budget : d₁ ≤ CM * (max (η*d₁) (sqrt d₁) + ch*(sqrt d+U))) :
    let σ := ch/(4*p)
    let N := ⌈U*d₁/(4*σ)⌉₊
    let hf := U/N
    let J := ⌊logb 2 (4*σ/(hf*max (η*d₁) (sqrt d₁)))⌋₊
    let M := prescribedCap CM U (step hf J) J p d
    N ≤ M ∧ ∀ est : ℕ → ℝ, fullVisits N J hf σ est ≤ M ∧
      run N J hf σ est (min M (fullVisits N J hf σ est)) = N := by
  intro σ N hf J M
  let m := max (η*d₁) (sqrt d₁)
  have hs : 0<σ := div_pos hch (by positivity)
  have hm : 0<m := lt_of_lt_of_le (sqrt_pos.mpr (zero_lt_one.trans_le hd)) (le_max_right _ _)
  obtain ⟨_,hcpos,coarse⟩ := visit_schedule_coarse_upper hU hd hs hη
  change step hf J ≤ 4*σ/m at coarse
  have bound : U*m/(4*σ) ≤ U/step hf J := by
    apply (div_le_div_iff₀ (by positivity) hcpos).mpr
    calc
      _ = U * (step hf J*m) := by ring
      _ ≤ U*(4*σ) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).mp coarse) hU.le
  have bonus : U*(ch*(sqrt d+U))/(4*σ) = p*U*(sqrt d+U) := by
    dsimp [σ]
    field_simp
  have number : N ≤ M := by
    apply Nat.ceil_mono
    calc
      U*d₁/(4*σ) ≤ U*(CM*(m+ch*(sqrt d+U)))/(4*σ) := by gcongr
      _ = CM*(U*m/(4*σ)+U*(ch*(sqrt d+U))/(4*σ)) := by ring
      _ ≤ CM*(1+U/step hf J+J+p*U*(sqrt d+U)) := by
        rw [bonus]
        apply mul_le_mul_of_nonneg_left _ hCM
        linarith only [bound,Nat.cast_nonneg (α := ℝ) J]
  refine ⟨number,fun est ↦ ?_⟩
  have stop : fullVisits N J hf σ est ≤ M :=
    (Nat.find_min' (p := fun t ↦ run N J hf σ est t = N) _ (run_terminal ..)).trans number
  exact ⟨stop,(capped_run_terminal_iff ..).mpr stop⟩

/-- For the printed logarithms, η ≥ √δ ξ ensures L₀ ≤ 2U. -/
theorem visit_log_factor_le_two_horizons {n δ ξ η : ℝ}
    (hn : 0<n) (hδ : 0<δ) (hξ : 0<ξ) (hη : sqrt δ*ξ ≤ η) :
    log (n/(η*sqrt δ*ξ)) ≤ 2*(log (n/(δ*ξ^2))/2) := by
  have q : 0<sqrt δ*ξ := mul_pos (sqrt_pos.mpr hδ) hξ
  have ηpos := q.trans_le hη
  rw [show 2*(log (n/(δ*ξ^2))/2) = log (n/(δ*ξ^2)) by ring]
  apply log_le_log (by positivity)
  apply div_le_div_of_nonneg_left hn.le (by positivity)
  calc
    δ*ξ^2 = (sqrt δ*ξ)*(sqrt δ*ξ) := by nlinarith only [congrArg (· * ξ^2) (sq_sqrt hδ.le)]
    _ ≤ η*(sqrt δ*ξ) := mul_le_mul_of_nonneg_right hη q.le
    _ = _ := by ring

/-- A low-dimensional region of the small-noise sampler needs no persistence, selector
accuracy, marginal or occupation hypotheses. Equality on the last visit is terminal. -/
theorem scheduled_low_dimension_full_grid {η U d ℓ ch p CM : ℝ}
    (hU : 0<U) (hd₁ : 1≤d+ℓ) (hd : d≤U) (hℓ : ℓ≤2*U)
    (hch : 0<ch) (hp : 0<p) (hη : η≤1) (hCM : 0≤CM) (hreserve : 3≤CM*ch) :
    let σ := ch/(4*p)
    let N := ⌈U*(d+ℓ)/(4*σ)⌉₊
    let hf := U/N
    let J := ⌊logb 2 (4*σ/(hf*max (η*(d+ℓ)) (sqrt (d+ℓ))))⌋₊
    let M := prescribedCap CM U (step hf J) J p d
    N ≤ M ∧ ∀ est : ℕ → ℝ, fullVisits N J hf σ est ≤ M ∧
      run N J hf σ est (min M (fullVisits N J hf σ est)) = N := by
  apply scheduled_full_grid_of_reserves hU hd₁ hch hp hη hCM
  have m := (sqrt_nonneg (d+ℓ)).trans (le_max_right (η*(d+ℓ)) _)
  calc
    d+ℓ ≤ 3*U := by linarith
    _ ≤ (CM*ch)*U := mul_le_mul_of_nonneg_right hreserve hU.le
    _ ≤ CM*(max (η*(d+ℓ)) (sqrt (d+ℓ)) + ch*(sqrt d+U)) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hCM
      nlinarith only [m,mul_nonneg hch.le (sqrt_nonneg d)]

end SqrtDiffusion.November
