import SqrtDiffusion.Algorithm.DigestionCalibration
import SqrtDiffusion.November.PersistenceScheduleBudgets

/-! Literal Table 1 ceiling/floor geometry. The comparison with the old
rounded-grid lemma replaces its internal precision by σ/4 and changes
nothing in the paid mesh or selector. -/
noncomputable section
open Real
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.November
namespace SqrtDiffusion.Algorithm.Digestion

theorem Parameters.gridMargins (p : Parameters) (d : ℕ)
    (hT : 0 < (p.config d).b - (p.config d).a)
    (hD : 1 ≤ (p.config d).D) (hS : 0 < (p.config d).sigma) (hη : p.eta ≤ 1)
    (hbase : (p.config d).sigma ≤ ((p.config d).b-(p.config d).a)*(p.config d).D) :
    let c := p.config d
    let hf := c.hf (p.gridCount d)
    let hc := step hf (p.scaleCount d)
    let ν := max (sqrt c.D) (p.eta*c.D)
    0 < hf ∧ (p.gridCount d:ℝ)*hf = c.b-c.a ∧
      c.sigma/(2*c.D) ≤ hf ∧ 0 < hc ∧ hc ≤ c.sigma/ν := by
  intro c hf hc ν
  have hσ : 4*(c.sigma/4) = c.sigma := by ring
  have hσp : 0 < c.sigma/4 := by positivity
  have hB : 4*(c.sigma/4) ≤ (c.b-c.a)*c.D := by rw [hσ]; exact hbase
  have H := persistence_rounded_budgets hT hD hσp hη hB
  dsimp only at H
  simp only [hσ] at H
  have hcJ : p.scaleCount d = ⌊logb 2 (c.sigma/(hf*max (p.eta*c.D) (sqrt c.D)))⌋₊ := by
    change ⌊Real.log (c.sigma/(ν*hf))/Real.log 2⌋₊ = _
    rw [mul_comm ν hf,show max (p.eta*c.D) (sqrt c.D) = ν from max_comm _ _]
    rfl
  change 0<hf ∧ (p.gridCount d:ℝ)*hf=c.b-c.a ∧
    p.eta*c.D ≤ c.sigma/step hf ⌊logb 2 (c.sigma/(hf*max (p.eta*c.D) (sqrt c.D)))⌋₊ ∧
    sqrt c.D ≤ c.sigma/step hf ⌊logb 2 (c.sigma/(hf*max (p.eta*c.D) (sqrt c.D)))⌋₊ ∧
    c.sigma/hf ≤ 2*c.D at H
  rw [← hcJ] at H
  have hf' : c.sigma/(2*c.D) ≤ hf := by
    have hd2 : 0 < 2*c.D := by linarith
    exact (div_le_iff₀ hd2).2 (by
      have h := (div_le_iff₀ H.1).1 H.2.2.2.2
      simpa only [mul_comm] using h)
  have hp : 0 < hc := step_pos H.1 _
  have hν : 0 < ν := (sqrt_pos.2 (by linarith)).trans_le (le_max_left _ _)
  have hv : ν ≤ c.sigma/hc := max_le H.2.2.2.1 H.2.2.1
  refine ⟨H.1,H.2.1,hf',hp,(le_div_iff₀ hν).2 ?_⟩
  simpa only [mul_comm] using (le_div_iff₀ hp).1 hv

end SqrtDiffusion.Algorithm.Digestion
