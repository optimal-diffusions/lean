import SqrtDiffusion.November.PersistenceScheduledJacobianCap

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector
/-- A single retained-bank energy budget handles all actual selected visits.
The bank residual is normalized by the largest candidate H, so the bound
below does not introduce a candidate-level or probe-count union. -/
theorem persistence_rejected_bank_energy {Ω : Type*} [MeasurableSpace Ω]
    (R : Measure Ω) [IsProbabilityMeasure R] (N J : ℕ) {hf σ a : ℝ}
    (hfpos : 0<hf) (sp : 0<σ) (est : Ω→ℕ→ℝ) (F : ℝ→Ω→ℝ)
    (outside : Set Ω) (e : Ω→ℕ→ℝ)
    (hi : Integrable (fun w => ∑ i ∈ Finset.range N,(e w i)^2) R)
    (upper : ∀ w∉outside,∀ t (ht : t<fullVisits N J hf σ (est w)),
      let i := run N J hf σ (est w) t
      let H := step hf (capacity J i (run_lt_before_full ht))
      runLevel N J hf σ (est w) t<capacity J i (run_lt_before_full ht) →
      est w t≤5/4*F (site a hf i) w+σ/(8*H)+e w t/H) :
    ∃ bad : Set Ω,
      R.real bad≤R.real outside+(256/σ^2)*(∫ w,∑ i ∈ Finset.range N,(e w i)^2 ∂R) ∧
      ∀ w∉bad,∀ t (ht : t<fullVisits N J hf σ (est w)),
        runLevel N J hf σ (est w) t<capacity J _ (run_lt_before_full ht) →
        est w t≤5/4*F (site a hf (run N J hf σ (est w) t)) w+
          3*σ/(16*step hf (runLevel N J hf σ (est w) t)) := by
  let mass := fun w => ∑ i ∈ Finset.range N,(e w i)^2
  let high := {w | (σ/16)^2≤mass w}
  have pos : 0<(σ/16)^2 := by positivity
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=R) (f:=mass)
    (ae_of_all _ fun w => Finset.sum_nonneg (fun i _ => sq_nonneg (e w i))) hi ((σ/16)^2)
  have hprob : R.real high≤(256/σ^2)*(∫ w,mass w ∂R) := by
    apply ((le_div_iff₀ pos).mpr (by simpa only [mul_comm] using mark)).trans_eq
    field_simp;ring
  refine ⟨outside ∪ high,(measureReal_union_le _ _).trans (add_le_add le_rfl hprob),?_⟩
  intro w ok t ht rej
  have notbad : w∉outside ∧ w∉high := ⟨fun h => ok (Or.inl h),fun h => ok (Or.inr h)⟩
  have low : mass w<(σ/16)^2 := lt_of_not_ge notbad.2
  have kn : fullVisits N J hf σ (est w)≤N := Nat.find_min' (p:=fun t => run N J hf σ (est w) t=N) _ (run_terminal ..)
  have one : (e w t)^2≤mass w := Finset.single_le_sum (fun i _ => sq_nonneg (e w i)) (Finset.mem_range.mpr (ht.trans_le kn))
  have eps : e w t≤σ/16 := by
    by_contra! big
    exact (not_le_of_gt (one.trans_lt low)) (pow_le_pow_left₀ (by positivity) big.le 2)
  let H := step hf (capacity J _ (run_lt_before_full ht))
  let h := step hf (runLevel N J hf σ (est w) t)
  have Hp : 0<H := step_pos hfpos _
  have hp : 0<h := step_pos hfpos _
  have hH : h≤H := step_le_of_le hfpos.le rej.le
  have ef := div_le_div_of_nonneg_right eps Hp.le
  have b := upper w notbad.1 t ht rej
  change est w t≤5/4*F _ w+σ/(8*H)+e w t/H at b
  change est w t≤5/4*F _ w+3*σ/(16*h)
  have cost : 3*σ/(16*H)≤3*σ/(16*h) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith only [b,ef,cost,show σ/(8*H)+(σ/16)/H=3*σ/(16*H) by ring]

end SqrtDiffusion.November
