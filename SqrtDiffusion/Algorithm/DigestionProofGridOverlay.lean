import SqrtDiffusion.Algorithm.DigestionPureSchedule

/-! The older nominal estimates use an intrinsic envelope four times
larger than the executable D. These identities preserve exactly the
actual absolute precision, levels and output; only the proof envelope
changes. -/
noncomputable section
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding
namespace SqrtDiffusion.Algorithm.Digestion

theorem Parameters.proof_grid_overlay (p : Parameters) (d : ℕ)
    (g : p.GridSetup d) {L₁ : ℝ} (hL : 0 ≤ L₁) (j : Level (p.scaleCount d)) :
    let c := p.config d
    let pfD := 4*c.D
    let h := c.stepAt (p.gridCount d) j
    let H := 4*c.sigma/h
    let scaleBudget := L₁*(4*c.sigma)
    0 < h ∧ 1 ≤ H ∧ H ≤ 2*pfD ∧
      L₁*h*H = scaleBudget ∧ L₁*h*Real.sqrt pfD ≤ scaleBudget ∧ L₁*c.eta*h*pfD ≤ scaleBudget := by
  intro c pfD h H sig
  let ν := max (Real.sqrt c.D) (p.eta*c.D)
  have hν1 : 1 ≤ ν := (Real.one_le_sqrt.2 g.dimension).trans (le_max_left _ _)
  have hν : 0 < ν := zero_lt_one.trans_le hν1
  have hh : 0 < h := c.stepAt_pos g.time g.count j
  have hlo : c.hf (p.gridCount d) ≤ h := by
    change (p.config d).hf (p.gridCount d) ≤ (p.config d).stepAt (p.gridCount d) j
    simpa [ProgramConfig.stepAt,step,cells] using
      step_le_of_le g.fine_pos.le (show (0:ℕ) ≤ j.val from Nat.zero_le _)
  have hup : h ≤ c.sigma/ν :=
    (step_le_of_le g.fine_pos.le (Nat.le_of_lt_succ j.isLt)).trans g.coarse_upper
  have hMul := (le_div_iff₀ hν).1 hup
  have hD0 : 0 ≤ c.D := zero_le_one.trans g.dimension
  have hD : 0 < 2*c.D := by linarith only [g.dimension]
  have hDlow := (div_le_iff₀ hD).1 (g.fine_lower.trans hlo)
  have hHlo : 1 ≤ H := by
    have hsh := hup.trans (div_le_self g.step.le hν1)
    change 1 ≤ 4*c.sigma/h
    apply (le_div_iff₀ hh).2
    linarith only [hsh,g.step]
  have hHhi : H ≤ 2*pfD := by
    change 4*c.sigma/h ≤ 2*(4*c.D)
    apply (div_le_iff₀ hh).2
    nlinarith only [hDlow]
  have hs : L₁*h*H = sig := by change L₁*h*(4*c.sigma/h) = L₁*(4*c.sigma); field_simp
  have hDsr : Real.sqrt pfD = 2*Real.sqrt c.D := by
    unfold pfD
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt (4:ℝ) = 2 from by
        rw [show (4:ℝ) = 2^2 from by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  have hS := (mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt c.D) (p.eta*c.D)) hh.le).trans hMul
  have hE := (mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt c.D) (p.eta*c.D)) hh.le).trans hMul
  have hSD : h*Real.sqrt pfD ≤ 4*c.sigma := by rw [hDsr]; nlinarith only [hS,g.step]
  have hED : c.eta*h*pfD ≤ 4*c.sigma := by
    change p.eta*h*(4*c.D) ≤ _
    nlinarith only [hE]
  refine ⟨hh,hHlo,hHhi,hs,?_,?_⟩
  · change L₁*h*Real.sqrt pfD ≤ L₁*(4*c.sigma)
    nlinarith only [mul_le_mul_of_nonneg_left hSD hL]
  · change L₁*c.eta*h*pfD ≤ L₁*(4*c.sigma)
    nlinarith only [mul_le_mul_of_nonneg_left hED hL]

theorem Parameters.proof_grid_finest_covariance (p : Parameters) (d : ℕ)
    (g : p.GridSetup d) {κ f : ℝ} (hκ : 0 ≤ κ) (hf : 32*κ ≤ f) :
    32*(κ*(4*(p.config d).D)) ≤
      f*(4*(p.config d).sigma/(p.config d).hf (p.gridCount d)) := by
  let c := p.config d
  let D := c.D
  let h := c.hf (p.gridCount d)
  have hD : 0 < D := zero_lt_one.trans_le g.dimension
  have hPos : 0 < h := g.fine_pos
  have hU := (le_div_iff₀ hD).1 g.fine_upper
  have hLo : 4*D ≤ 4*c.sigma/h := (le_div_iff₀ hPos).2 (by nlinarith only [hU])
  change 32*(κ*(4*D)) ≤ f*(4*c.sigma/h)
  calc
    _ = (32*κ)*(4*D) := by ring
    _ ≤ f*(4*D) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hLo ((mul_nonneg (by norm_num) hκ).trans hf)

end SqrtDiffusion.Algorithm.Digestion
