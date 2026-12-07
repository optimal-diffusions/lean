import SqrtDiffusion.Complexity.V3Count.Failures
import SqrtDiffusion.Algorithm.V3GridCountSchedule

/-! # `prop:virtual-failures`: the expected failure count over the potential intervals of one length

`docs/implementation/V3-count.md`.

* `virtualFailure S prior cv Z ω p`: the virtual failure at the coarse potential interval `p` of the grid `V3Grid.ofReference S.sched`,
  `¬ VirtualCerts S h prior s (Z_s ω) cv` with `h` the length and `s` the starting time of `p`, for a process `Z` (the exact diffusion);
  only its one-time marginals `Z_s ∼ q_s` enter.
* `expected_failRV_eq`: `E 𝓕_h = ∑_n q_{s_n}{z : ¬ VirtualCerts}` over the starting times `s_n = u_min + n h` of the lattice.
* `lattice_sum_le`: `∑_{n<N} Δ_h(u_min + (n+j)h) ≤ 1024 d⋆ (1 + N h)` for `j ≤ 3`, `N = rootCount · 2^i`
  (all decrements and look-ahead points lie in the time range, `V3Grid.start_add_four_le`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical

namespace SqrtDiffusion.Complexity.V3Count

open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Complexity.V3Mmse

variable {S : DirApproxSchedData}
variable {prior : Measure (EuclideanSpace ℝ (Fin S.data.d))} [IsProbabilityMeasure prior]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The virtual failure at the coarse potential interval `p` of the grid of `S`, along the process `Z` (the exact diffusion):
`¬ VirtualCerts` at `Z_s`, `s` the starting time and `h` the length of `p`.  (Outside the potential intervals there is no failure.) -/
def virtualFailure (S : DirApproxSchedData) (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
    [IsProbabilityMeasure prior] (cv : ℝ) (Z : ℝ → Ω → EuclideanSpace ℝ (Fin S.data.d)) :
    Ω → (Σ _ : ℕ, ℕ) → Prop :=
  fun ω p => p ∈ (V3Grid.ofReference S.sched).coarse ∧ ¬ VirtualCerts S ((V3Grid.ofReference S.sched).mesh p.1) prior
    ((V3Grid.ofReference S.sched).start p) (Z ((V3Grid.ofReference S.sched).start p) ω) cv

theorem measurableSet_virtualFailure (cv : ℝ) {Z : ℝ → Ω → EuclideanSpace ℝ (Fin S.data.d)}
    (hZ : ∀ p ∈ (V3Grid.ofReference S.sched).coarse, Measurable (Z ((V3Grid.ofReference S.sched).start p)))
    (p : Σ _ : ℕ, ℕ) : MeasurableSet {ω | virtualFailure S prior cv Z ω p} := by
  by_cases hp : p ∈ (V3Grid.ofReference S.sched).coarse
  · have := (measurableSet_virtualCerts (S := S) (prior := prior) ((V3Grid.ofReference S.sched).mesh p.1)
      cv ((V3Grid.ofReference S.sched).start p)).compl
    have h2 := (hZ p hp) this
    convert h2 using 1
    ext ω
    simp [virtualFailure, hp]
  · convert MeasurableSet.empty using 1
    ext ω
    simp [virtualFailure, hp]

/-- `δ = A C_* J⁴ h √(L_h/𝔏₂) ≤ h √(c_v L_h)/4` from the schedule fact `A C_* J⁴ ≤ √(c_v 𝔏₂)/4`. -/
theorem auxDelta_le_of_small {h cv : ℝ} (hh : 0 < h) (hcv : 0 ≤ cv)
    (hsmall : coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 ≤ Real.sqrt (cv * S.L2) / 4) :
    auxDelta S h ≤ h * Real.sqrt (cv * S.tol h) / 4 := by
  unfold auxDelta coarseTrajectoryDelta
  have hL := S.tol_pos h
  have hb := S.L2_pos
  have hsq : Real.sqrt (cv * S.L2) * Real.sqrt (S.tol h / S.L2) = Real.sqrt (cv * S.tol h) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  calc coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * h * Real.sqrt (S.tol h / S.L2)
      ≤ (Real.sqrt (cv * S.L2) / 4) * h * Real.sqrt (S.tol h / S.L2) := by
        gcongr
    _ = h * Real.sqrt (cv * S.tol h) / 4 := by rw [← hsq]; ring

section Lattice

variable (S)

/-- The sum of the failure probabilities over the starting times of depth `i`. -/
theorem expected_failRV_eq (cv : ℝ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℝ → Ω → EuclideanSpace ℝ (Fin S.data.d)}
    (hZm : ∀ p ∈ (V3Grid.ofReference S.sched).coarse, Measurable (Z ((V3Grid.ofReference S.sched).start p)))
    (hZ : ∀ p ∈ (V3Grid.ofReference S.sched).coarse,
      μ.map (Z ((V3Grid.ofReference S.sched).start p)) = Channel.outputLaw prior ((V3Grid.ofReference S.sched).start p))
    {i : ℕ} (hi : i < (V3Grid.ofReference S.sched).fineDepth) :
    ∫ ω, (V3Grid.ofReference S.sched).failRV (virtualFailure S prior cv Z) i ω ∂μ =
      ∑ n ∈ range ((V3Grid.ofReference S.sched).rootCount * 2 ^ i),
        (Channel.outputLaw prior ((V3Grid.ofReference S.sched).start ⟨i, n⟩)).real
          {z | ¬ VirtualCerts S ((V3Grid.ofReference S.sched).mesh i) prior
            ((V3Grid.ofReference S.sched).start ⟨i, n⟩) z cv} := by
  set G := V3Grid.ofReference S.sched with hG
  have hfun : G.failRV (virtualFailure S prior cv Z) i = fun ω => ∑ n ∈ range (G.rootCount * 2 ^ i),
      if virtualFailure S prior cv Z ω ⟨i, n⟩ then (1 : ℝ) else 0 := by
    funext ω
    unfold V3Grid.failRV V3Grid.failCount
    rw [Finset.natCast_card_filter]
  rw [hfun, integral_finsetSum _ (fun n _ => ?_)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hm := measurableSet_virtualFailure (S := S) (prior := prior) (Ω := Ω) cv hZm ⟨i, n⟩
    have : (fun ω => if virtualFailure S prior cv Z ω ⟨i, n⟩ then (1 : ℝ) else 0) =
        Set.indicator {ω | virtualFailure S prior cv Z ω ⟨i, n⟩} (fun _ => (1 : ℝ)) := by
      funext ω; simp [Set.indicator]
    rw [this, integral_indicator_const _ hm, smul_eq_mul, mul_one]
    have hp : (⟨i, n⟩ : Σ _ : ℕ, ℕ) ∈ G.coarse := G.mem_coarse.2 ⟨hi, mem_range.1 hn⟩
    have hB : MeasurableSet {z | ¬ VirtualCerts S ((V3Grid.ofReference S.sched).mesh i) prior
        ((V3Grid.ofReference S.sched).start ⟨i, n⟩) z cv} :=
      (measurableSet_virtualCerts (S := S) (prior := prior) _ cv _).compl
    rw [← hZ _ hp, Measure.real, Measure.real, Measure.map_apply (hZm _ hp) hB]
    congr 2
    ext ω
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  · have hm := measurableSet_virtualFailure (S := S) (prior := prior) (Ω := Ω) cv hZm ⟨i, n⟩
    have : (fun ω => if virtualFailure S prior cv Z ω ⟨i, n⟩ then (1 : ℝ) else 0) =
        Set.indicator {ω | virtualFailure S prior cv Z ω ⟨i, n⟩} (fun _ => (1 : ℝ)) := by
      funext ω; simp [Set.indicator]
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator hm

end Lattice

end SqrtDiffusion.Complexity.V3Count
