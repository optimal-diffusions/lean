import SqrtDiffusion.Predictor.NovemberCausalHorizonTiming
import SqrtDiffusion.Algorithm.UniformDyadicSelector

/-! Deterministic membership of literal score clocks, with the right endpoint
of a dyadic interval certified by the same admissibility inequality as the
executable selector. Cache is index-free; nodal index zero is not paid. -/
open Set
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Predictor.NovemberCausal

/-- The full-horizon shifted query never precedes the step start and never
exceeds the step end, including on the last paid node. -/
theorem paidShiftClock_mem_step {h η c : ℝ} (hh : 0 < h)
    (hη : 0 ≤ η) {m Jp i : ℕ} (hm : 0 < m) (hJp : 0 < Jp)
    (hc : 0 ≤ c) (hmargin : c*η*(m : ℝ) ≤ 1) (hi : i < (Jp+1)*m)
    (s : ℝ) :
    nodeQueryTime s (elapsedTime h m Jp i) (c*η*h) ∈ Icc s (s+h) := by
  refine ⟨?_, fullHorizon_query_le_step_end hh hη hm hJp hc hmargin hi s⟩
  have hMon := (strictMono_nat_of_lt_succ (elapsedTime_lt_succ hh hm Jp)).monotone
  have hzero := hMon (Nat.zero_le i)
  rw [elapsedTime_zero] at hzero
  have hbase : 1 ≤ (1 : ℝ) + c*η*h :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc hη) hh.le)
  have hscale : 1 ≤ nodeQueryScale (c*η*h) := by
    unfold nodeQueryScale
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hbase
  unfold nodeQueryTime
  linarith only [hzero, Real.log_nonneg hscale]

/-- Exact arithmetic of a selected fine-grid address and its admissible dyadic
length. The MSE range is the original, not a padded interval. -/
theorem selectedDyadicPaidScoreClocks_mem
    {a b η c : ℝ} (hab : a < b) {N i j m Jp : ℕ} (hN : 0 < N)
    (hij : i + cells j ≤ N) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hm : 0 < m) (hJp : 0 < Jp) (hmargin : c*η*(m : ℝ) ≤ 1) :
    let hf := (b-a)/(N : ℝ)
    let s := a+(i : ℝ)*hf
    let h := step hf j
    s ∈ Icc a b ∧ ∀ p : Fin ((Jp+1)*m-1),
      nodeQueryTime s (elapsedTime h m Jp (p.val+1)) (c*η*h) ∈ Icc a b := by
  let hf := (b-a)/(N : ℝ)
  let s := a+(i : ℝ)*hf
  let h := step hf j
  change s ∈ Icc a b ∧ ∀ p : Fin ((Jp+1)*m-1),
    nodeQueryTime s (elapsedTime h m Jp (p.val+1)) (c*η*h) ∈ Icc a b
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hhf : 0 < hf := div_pos (sub_pos.mpr hab) hNR
  have hh : 0 < h := step_pos hhf j
  have hslo : a ≤ s := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hhf.le)
  have hiR : (i : ℝ)+(cells j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hij
  have hendeq : (N : ℝ)*hf = b-a := by unfold hf; field_simp
  have hsend : s+h ≤ b := by
    have H := mul_le_mul_of_nonneg_right hiR hhf.le
    rw [add_mul,hendeq] at H
    unfold s h step
    linarith only [H]
  refine ⟨⟨hslo,by linarith only [hsend,hh]⟩,?_⟩
  intro p
  have hp : p.val+1 < (Jp+1)*m := by have H := p.isLt; omega
  have H := paidShiftClock_mem_step hh hη hm hJp hc hmargin hp s
  exact ⟨hslo.trans H.1,H.2.trans hsend⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath
