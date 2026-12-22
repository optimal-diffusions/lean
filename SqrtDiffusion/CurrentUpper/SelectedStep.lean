import SqrtDiffusion.Algorithm.UniformDyadicSelector

/-! Literal selected-step corollary, including a single available candidate
and the forced-fine choice below a larger capacity. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.UniformDyadicSelector

/-- Source cor:selected. The covariance test is assumed only when the
largest available candidate strictly exceeds the finest step. -/
theorem selected_step_covariance {N J i : ℕ} (hi : i<N) {hf σ F C : ℝ}
    (hhf : 0<hf) (hσ : 0<σ) (hstart : C≤128*(4*σ/hf))
    (haccurate : hf<step hf (capacity J i hi) →
      (3/4:ℝ)*C-σ/(8*step hf (capacity J i hi))≤F ∧
      F≤(5/4:ℝ)*C+σ/(8*step hf (capacity J i hi))) :
    let j := chooseLevel J i hi hf σ F
    C≤128*(4*σ/step hf j) ∧
      (step hf j<step hf (capacity J i hi) → 4*σ/step hf j/16<C) := by
  intro j
  have hj : j≤capacity J i hi := le_capacity hi (chooseLevel_valid hi hf σ F).1
  have hmono : StrictMono (step hf) := strictMono_nat_of_lt_succ fun k => by
    rw [step_succ]
    linarith only [step_pos hhf k]
  by_cases hcap : capacity J i hi=0
  · have hj0 : j=0 := by omega
    simp only [hj0,step_zero]
    exact ⟨hstart,fun ht => (lt_irrefl hf (by simpa only [hcap,step_zero] using ht)).elim⟩
  · have hroom : hf<step hf (capacity J i hi) := by
      simpa only [step_zero] using hmono (Nat.pos_of_ne_zero hcap)
    obtain ⟨hlo,hhi⟩ := haccurate hroom
    have hb := covariance_bounds hi hhf hσ hlo hhi
    constructor
    · by_cases hj0 : j=0
      · simpa only [hj0,step_zero] using hstart
      · have hu := (hb.1 (Nat.pos_of_ne_zero hj0)).2
        have hp : 0<4*σ/step hf j := div_pos (mul_pos (by norm_num) hσ) (step_pos hhf j)
        linarith only [hu,hp]
    · intro ht
      have hjcap : j<capacity J i hi := (hmono.lt_iff_lt).1 ht
      have hl := hb.2 hjcap
      convert hl using 1
      ring

end SqrtDiffusion.CurrentUpper
