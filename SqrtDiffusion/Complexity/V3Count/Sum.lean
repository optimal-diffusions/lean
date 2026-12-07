import SqrtDiffusion.Complexity.V3Count.Lattice

/-! # `prop:virtual-failures`: summing the failure probabilities over a lattice

`docs/implementation/V3-count.md`.  `sum_failure_prob_le` sums `virtual_failure_prob_le` over the starting times
`s_n = u_min + n h`, `n < N = rootCount · 2^i`, of the coarse potential intervals of length `h = h_c/2^i`, with
`lattice_sum_le` (`eq:mmse-lattice-sum` on the four shifted lattices `s_n + jh`, `j = 0,…,3`). -/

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

/-- `u_max = -½ log δ` of the grid. -/
theorem uMax_eq (S : DirApproxSchedData) : (V3Grid.ofReference S.sched).uMax = -Real.log S.data.delta / 2 := by
  change -(1 / 2) * Real.log S.data.delta = _
  ring

/-- The lattice sum `eq:mmse-lattice-sum` on the lattice `s_n + jh`, `j ≤ 3`. -/
theorem lattice_sum_le
    (hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar)
    {i : ℕ} (hi : i < (V3Grid.ofReference S.sched).fineDepth) (hN : 1 ≤ (V3Grid.ofReference S.sched).rootCount)
    {j : ℕ} (hj : j ≤ 3) :
    ∑ n ∈ range ((V3Grid.ofReference S.sched).rootCount * 2 ^ i),
        mmseDecrement prior ((V3Grid.ofReference S.sched).mesh i)
          ((V3Grid.ofReference S.sched).start ⟨i, n⟩ + j * (V3Grid.ofReference S.sched).mesh i) ≤
      1024 * S.data.dstar * (1 + ((V3Grid.ofReference S.sched).rootCount * 2 ^ i : ℕ) *
        (V3Grid.ofReference S.sched).mesh i) := by
  set G := V3Grid.ofReference S.sched with hG
  set h := G.mesh i with hh
  have hh0 : 0 < h := G.mesh_pos i
  set N := G.rootCount * 2 ^ i with hNdef
  have hN1 : 1 ≤ N := Nat.mul_pos hN (Nat.two_pow_pos i)
  have hp : (⟨i, N - 1⟩ : Σ _ : ℕ, ℕ) ∈ G.coarse :=
    G.mem_coarse.2 ⟨hi, by simp only [← hNdef]; omega⟩
  have hroom := G.start_add_four_le hp
  have hstart : G.start ⟨i, N - 1⟩ = G.uMin + ((N : ℝ) - 1) * h := by
    unfold V3Grid.start
    rw [Nat.cast_sub hN1]; simp [hh]
  have hmax : G.uMin + j * h + N * h ≤ -Real.log S.data.delta / 2 := by
    rw [← uMax_eq S]
    have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    have : (j : ℝ) * h ≤ 3 * h := mul_le_mul_of_nonneg_right hj' hh0.le
    rw [hstart] at hroom
    nlinarith
  have hs := sum_mmseDecrement_le_intrinsic prior (G.uMin + j * h) hh0.le S.data.delta_pos N hmax hd
  refine le_trans (le_of_eq ?_) hs
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  unfold V3Grid.start
  ring

/-- `N h ≤ L_u` for the number `N = rootCount 2^i` of potential intervals of depth `i`. -/
theorem card_mul_mesh_le (i : ℕ) :
    ((V3Grid.ofReference S.sched).rootCount * 2 ^ i : ℕ) * (V3Grid.ofReference S.sched).mesh i ≤
      (V3Grid.ofReference S.sched).span := by
  have := (V3Grid.ofReference S.sched).coarse_depth_count_le i
  rwa [le_div_iff₀ ((V3Grid.ofReference S.sched).mesh_pos i)] at this


/-- The schedule fact `|β_g| ≪ √L_h` (document: "since `|β_g| ≪ √L_h`", `|β_g| ≲_log √(L_h/𝔏₂)`):
`A C_* J⁴ ≤ √(c_v 𝔏₂)/4`; it holds for `C_{𝔏₂}` large and `C_{𝔏₁}` large relative to `1/c_v`
(constants-before-data), and is not part of `DirApproxCalibration`. -/
def AuxDisplacementSmall (S : DirApproxSchedData) (cv : ℝ) : Prop :=
  coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 ≤ Real.sqrt (cv * S.L2) / 4

/-- The coefficient of the sum of the four decrements. -/
abbrev failCoef (S : DirApproxSchedData) (h cv : ℝ) : ℝ :=
  covTailCoef h (cv * S.tol h) * (1 + Real.exp 1) + 27 * h * S.L2 / cv +
    2 * (S.J : ℝ) ^ 3 * auxCoef S h cv

theorem auxCoef_nonneg {h cv : ℝ} (hh : 0 < h) (hcv : 0 < cv) : 0 ≤ auxCoef S h cv := by
  have hL := S.tol_pos h
  have h1 : 0 ≤ covTailCoef h (cv * S.tol h / 2) := by unfold covTailCoef; positivity
  have h2 := (auxDelta_pos (S := S) hh).le
  unfold auxCoef
  positivity

theorem failCoef_nonneg {h cv : ℝ} (hh : 0 < h) (hcv : 0 < cv) : 0 ≤ failCoef S h cv := by
  have hL := S.tol_pos h
  have h1 : 0 ≤ covTailCoef h (cv * S.tol h) := by unfold covTailCoef; positivity
  have h2 := auxCoef_nonneg (S := S) hh hcv
  have hL2 := S.L2_pos
  unfold failCoef
  positivity

/-- **The sum of the failure probabilities over the potential intervals of depth `i`.** -/
theorem sum_failure_prob_le (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞)
    (hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar)
    {cv : ℝ} (hcv0 : 0 < cv) (hcv1 : cv ≤ 1 / 32000) (hsmall : AuxDisplacementSmall S cv) {i : ℕ}
    (hi : i < (V3Grid.ofReference S.sched).fineDepth) :
    ∑ n ∈ range ((V3Grid.ofReference S.sched).rootCount * 2 ^ i),
        (Channel.outputLaw prior ((V3Grid.ofReference S.sched).start ⟨i, n⟩)).real
          {z | ¬ VirtualCerts S ((V3Grid.ofReference S.sched).mesh i) prior
            ((V3Grid.ofReference S.sched).start ⟨i, n⟩) z cv} ≤
      ((V3Grid.ofReference S.sched).rootCount * 2 ^ i : ℕ) * Real.exp (-S.L1) +
      1024 * S.data.dstar * (1 + ((V3Grid.ofReference S.sched).rootCount * 2 ^ i : ℕ) *
        (V3Grid.ofReference S.sched).mesh i) * failCoef S ((V3Grid.ofReference S.sched).mesh i) cv +
      S.L2 / cv * (23040 * (V3Grid.ofReference S.sched).mesh i ^ 2 * S.data.dstar) *
        ((V3Grid.ofReference S.sched).rootCount * 2 ^ i : ℕ) := by
  set G := V3Grid.ofReference S.sched with hG
  set h := G.mesh i with hh
  have hh0 : 0 < h := G.mesh_pos i
  set N := G.rootCount * 2 ^ i with hNdef
  have hdstar : 0 ≤ S.data.dstar := (zero_le_one).trans S.data.one_le_dstar
  have hL2 := S.L2_pos
  have hfc := failCoef_nonneg (S := S) hh0 hcv0
  rcases Nat.eq_zero_or_pos G.rootCount with hr0 | hr
  · have hN0 : N = 0 := by simp [hNdef, hr0]
    rw [hN0]
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero, zero_add, mul_zero]
    have : 0 ≤ 1024 * S.data.dstar * failCoef S h cv := by positivity
    linarith
  have hN1 : 1 ≤ G.rootCount := hr
  have hper : ∀ n ∈ range N, (Channel.outputLaw prior (G.start ⟨i, n⟩)).real
      {z | ¬ VirtualCerts S h prior (G.start ⟨i, n⟩) z cv} ≤
      (Real.exp (-S.L1) + S.L2 / cv * (2560 * (3 * h) ^ 2 * S.data.dstar)) +
      covTailCoef h (cv * S.tol h) * mmseDecrement prior h (G.start ⟨i, n⟩ + (0 : ℕ) * h) +
      Real.exp 1 * covTailCoef h (cv * S.tol h) * mmseDecrement prior h (G.start ⟨i, n⟩ + (3 : ℕ) * h) +
      S.L2 / cv * (3 * (3 * h)) *
        (mmseDecrement prior h (G.start ⟨i, n⟩ + (0 : ℕ) * h) +
          mmseDecrement prior h (G.start ⟨i, n⟩ + (1 : ℕ) * h) +
          mmseDecrement prior h (G.start ⟨i, n⟩ + (2 : ℕ) * h)) +
      (2 * (S.J : ℝ) ^ 3) * auxCoef S h cv * mmseDecrement prior h (G.start ⟨i, n⟩ + (3 : ℕ) * h) := by
    intro n hn
    have hp : (⟨i, n⟩ : Σ _ : ℕ, ℕ) ∈ G.coarse := G.mem_coarse.2 ⟨hi, mem_range.1 hn⟩
    have hlo : S.hF ≤ h := (G.hF_lt_mesh hp).le
    have hhi : h ≤ S.hC := G.mesh_le_hC i
    have hs : G.start ⟨i, n⟩ ≤ -Real.log S.data.delta / 2 := by
      rw [← uMax_eq S]; exact (G.start_lt_uMax hp).le
    have hδ := auxDelta_le_of_small (S := S) hh0 hcv0.le hsmall
    have hA := virtual_failure_prob_le hprior hlo hhi hcv0 hcv1 hs hd hδ
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
    refine hA.trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum hper).trans ?_
  have hS : ∀ j : ℕ, j ≤ 3 → ∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (j : ℕ) * h) ≤
      1024 * S.data.dstar * (1 + N * h) := fun j hj => lattice_sum_le hd hi hN1 hj
  have hS0 := hS 0 (by norm_num)
  have hS1 := hS 1 (by norm_num)
  have hS2 := hS 2 (by norm_num)
  have hS3 := hS 3 (by norm_num)
  have hD0 : ∀ j : ℕ, 0 ≤ ∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (j : ℕ) * h) := by
    intro j
    exact Finset.sum_nonneg fun n _ => mmseDecrement_nonneg prior _ hh0
  set D := 1024 * S.data.dstar * (1 + N * h) with hD
  have hDn : 0 ≤ D := by positivity
  have hcov := (show 0 ≤ covTailCoef h (cv * S.tol h) by
    have := S.tol_pos h; unfold covTailCoef; positivity)
  have hcv' : 0 ≤ S.L2 / cv := by positivity
  have hexp1 := (Real.exp_pos 1).le
  have hm := (auxCoef_nonneg (S := S) hh0 hcv0)
  -- distribute the sums
  have hsum : ∑ n ∈ range N, ((Real.exp (-S.L1) + S.L2 / cv * (2560 * (3 * h) ^ 2 * S.data.dstar)) +
      covTailCoef h (cv * S.tol h) * mmseDecrement prior h (G.start ⟨i, n⟩ + (0 : ℕ) * h) +
      Real.exp 1 * covTailCoef h (cv * S.tol h) * mmseDecrement prior h (G.start ⟨i, n⟩ + (3 : ℕ) * h) +
      S.L2 / cv * (3 * (3 * h)) *
        (mmseDecrement prior h (G.start ⟨i, n⟩ + (0 : ℕ) * h) +
          mmseDecrement prior h (G.start ⟨i, n⟩ + (1 : ℕ) * h) +
          mmseDecrement prior h (G.start ⟨i, n⟩ + (2 : ℕ) * h)) +
      (2 * (S.J : ℝ) ^ 3) * auxCoef S h cv * mmseDecrement prior h (G.start ⟨i, n⟩ + (3 : ℕ) * h)) =
      N * (Real.exp (-S.L1) + S.L2 / cv * (2560 * (3 * h) ^ 2 * S.data.dstar)) +
      covTailCoef h (cv * S.tol h) * ∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (0 : ℕ) * h) +
      Real.exp 1 * covTailCoef h (cv * S.tol h) *
        ∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (3 : ℕ) * h) +
      S.L2 / cv * (3 * (3 * h)) *
        (∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (0 : ℕ) * h) +
          ∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (1 : ℕ) * h) +
          ∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (2 : ℕ) * h)) +
      (2 * (S.J : ℝ) ^ 3) * auxCoef S h cv *
        ∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (3 : ℕ) * h) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum]
  have e3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hc3 : 0 ≤ S.L2 / cv * (3 * (3 * h)) := by positivity
  have hJ0 : 0 ≤ (2 * (S.J : ℝ) ^ 3) * auxCoef S h cv := by positivity
  have hb1 : covTailCoef h (cv * S.tol h) * ∑ n ∈ range N, mmseDecrement prior h
      (G.start ⟨i, n⟩ + (0 : ℕ) * h) ≤ covTailCoef h (cv * S.tol h) * D :=
    mul_le_mul_of_nonneg_left hS0 hcov
  have hb2 : Real.exp 1 * covTailCoef h (cv * S.tol h) * ∑ n ∈ range N, mmseDecrement prior h
      (G.start ⟨i, n⟩ + (3 : ℕ) * h) ≤ Real.exp 1 * covTailCoef h (cv * S.tol h) * D :=
    mul_le_mul_of_nonneg_left hS3 (by positivity)
  have hb3 : S.L2 / cv * (3 * (3 * h)) * (∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (0 : ℕ) * h) +
          ∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (1 : ℕ) * h) +
          ∑ n ∈ range N, mmseDecrement prior h (G.start ⟨i, n⟩ + (2 : ℕ) * h)) ≤
      S.L2 / cv * (3 * (3 * h)) * (3 * D) :=
    mul_le_mul_of_nonneg_left (by linarith) hc3
  have hb4 : (2 * (S.J : ℝ) ^ 3) * auxCoef S h cv * ∑ n ∈ range N, mmseDecrement prior h
      (G.start ⟨i, n⟩ + (3 : ℕ) * h) ≤ (2 * (S.J : ℝ) ^ 3) * auxCoef S h cv * D :=
    mul_le_mul_of_nonneg_left hS3 hJ0
  have hfin : N * (Real.exp (-S.L1) + S.L2 / cv * (2560 * (3 * h) ^ 2 * S.data.dstar)) +
      covTailCoef h (cv * S.tol h) * D + Real.exp 1 * covTailCoef h (cv * S.tol h) * D +
      S.L2 / cv * (3 * (3 * h)) * (3 * D) + (2 * (S.J : ℝ) ^ 3) * auxCoef S h cv * D =
      N * Real.exp (-S.L1) + D * failCoef S h cv + S.L2 / cv * (23040 * h ^ 2 * S.data.dstar) * N := by
    unfold failCoef
    ring
  exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hb1) hb2) hb3) hb4) (le_of_eq hfin)

end SqrtDiffusion.Complexity.V3Count
