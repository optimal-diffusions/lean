import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundaryStep
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndWork

/-! # `lem:boundary-step`: boundary workload and total score error contribution (approximate schedule)

Manuscript: `lem:boundary-step`, last three paragraphs of the proof (`predictor_approximate_scores.tex`), and
`global_accuracy.tex` l. 132 ("the boundary strips together have at most `𝔡₂𝔏₂^C` predetermined intervals, and
Lemma `boundary-step` bounds the score error contribution of each by `𝔏₂^C esc²/𝔡₂`").

* `stripNode_succ_sub_le`, `strip_cell_length`: each cell of the fine strip `[u,v]` with mesh `h_f` has length in `(0,h_f]`
  (so every cell is a prescribed boundary interval of the lemma);
* `boundary_failure_sum`: for `N` boundary intervals `(s_j, h_j)` with restricted measures `μ_j ≤ q_{s_j}`,
  `Σ_j μ_j(boundaryException) ≤ N (2𝔏₂²ε_sc²/𝔡₂ + e^{-𝔏₁})` (the sum of the per-interval bounds of `boundary_step_approx`);
* `strip_regime_cache_sum_le`, `whole_range_cache_sum_le`: with the deterministic counts of `DirApproxV3BndWork`
  (`N < 2c₀n₀/𝔏₂²+2` for two strips of length `≤ c₀h_c`; `N < (u_max-u_min)𝔏₂⁷(n₀+𝔏₁)+1` when `h_c ≤ h_f`) the total cache
  failure weight is at most `4(c₀+1)𝔏₂²ε_sc²`, respectively `(2 L_u 𝔏₂⁹ + 2𝔏₂²) ε_sc²` (both `≤ 𝔏₂^C ε_sc²`);
* `strip_regime_workload_le`, `whole_range_workload_le`: the deterministic workload `N · A`, where `A` is the allowance of one
  invocation (one score evaluation of the predictor plus the corrector's bounded-drift allowance, a hypothesis here:
  `thm:bounded-drift` is not in Lean), is `≤ (2c₀+2) n₀ A` and `≤ (2 L_u 𝔏₂⁷𝔏₁ + 1) n₀ A`, i.e. `Õ(n₀)` for `A ≤ C𝔏₁^k`.

The number of intervals of the actual prescribed grid is not constructed here (T6/T8: the v3 grid); the counts are those of the
strips of `Algorithm.FineStrip` with mesh `h_f`.
-/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndConsumer

/-! ### Cells of a strip -/

theorem stripNode_succ_sub_le {u v f : ℝ} (hf : 0 < f) {j : ℕ} (hj : j < stripCount u v f) :
    stripNode u v f (j + 1) - stripNode u v f j ≤ f := by
  have hleft := strip_start_lt hf hj
  have e0 : stripNode u v f j = u + j * f := by
    simp only [stripNode]; exact min_eq_right hleft.le
  have : stripNode u v f (j + 1) ≤ u + ((j + 1 : ℕ) : ℝ) * f := min_le_right _ _
  push_cast at this
  rw [e0]
  nlinarith

/-- Each cell of the strip `[u,v]` of mesh `f` has length in `(0, f]`. -/
theorem strip_cell_length {u v f : ℝ} (hf : 0 < f) {j : ℕ} (hj : j < stripCount u v f) :
    0 < stripNode u v f (j + 1) - stripNode u v f j ∧
      stripNode u v f (j + 1) - stripNode u v f j ≤ f :=
  ⟨sub_pos.2 (stripNode_step hf hj), stripNode_succ_sub_le hf hj⟩

theorem stripNode_le {u v f : ℝ} (j : ℕ) : stripNode u v f j ≤ v := min_le_left _ _

/-! ### Failure sums -/

section Fail
variable (S : DirApproxSchedData)
local notation "E" => EuclideanSpace ℝ (Fin S.data.d)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- **Sum of the per-interval first exceptions** over `N` boundary intervals. -/
theorem boundary_failure_sum (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    {umax εsc : ℝ} (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hcm : S.X.cm ≤ 1 / 32) (hCm : 512 * S.X.cm ≤ S.X.Cm)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤
      S.data.dstar)
    (N : ℕ) (s h : ℕ → ℝ) (μ : ℕ → Measure E)
    (hs : ∀ j < N, s j ≤ umax ∧ s j ≤ -Real.log S.data.delta / 2)
    (hμ : ∀ j < N, μ j ≤ Channel.outputLaw prior (s j)) :
    (∑ j ∈ range N, μ j (cacheFailureSet S prior score (s j) (h j))) ≤
        N * ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) ∧
    (∑ j ∈ range N, μ j (startBad S prior (s j))) ≤ N * ENNReal.ofReal (Real.exp (-S.L1)) ∧
    (∑ j ∈ range N, μ j (boundaryException S prior score (s j) (h j))) ≤
        N * (ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + ENNReal.ofReal (Real.exp (-S.L1))) := by
  have h1 : ∀ j ∈ range N, μ j (cacheFailureSet S prior score (s j) (h j)) ≤
      ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) := fun j hj => by
    have hj' := mem_range.1 hj
    exact cacheFailure_le S prior score hscore (h j) hass (hs j hj').1 (μ j) (hμ j hj')
  have h2 : ∀ j ∈ range N, μ j (startBad S prior (s j)) ≤ ENNReal.ofReal (Real.exp (-S.L1)) :=
    fun j hj => by
    have hj' := mem_range.1 hj
    exact startBad_measure_le S prior hcm hCm (hs j hj').2 hdim (μ j) (hμ j hj')
  have h3 : ∀ j ∈ range N, μ j (boundaryException S prior score (s j) (h j)) ≤
      ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + ENNReal.ofReal (Real.exp (-S.L1)) :=
    fun j hj => (measure_union_le _ _).trans (add_le_add (h1 j hj) (h2 j hj))
  have hc := fun (f : ℕ → ℝ≥0∞) (b : ℝ≥0∞) (hf : ∀ j ∈ range N, f j ≤ b) =>
    (sum_le_card_nsmul (range N) f b hf)
  refine ⟨?_, ?_, ?_⟩
  · simpa [nsmul_eq_mul] using hc _ _ h1
  · simpa [nsmul_eq_mul] using hc _ _ h2
  · simpa [nsmul_eq_mul, mul_add] using hc _ _ h3

end Fail

/-! ### Counts and totals, approximate schedule -/

end SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary

namespace SqrtDiffusion.Parameters.DirApproxSchedData
variable (S : DirApproxSchedData)

theorem n0_le_d2 : S.sched.n0 ≤ S.d2 := by
  have h1 := S.sched.retainedCal_n0_add_L1_le_d1
  have hL1 := S.L1_pos
  have hd1 := S.d1_pos
  have hL2 : 1 ≤ S.L2 := S.L2_ge_one
  have : S.d2 = S.L2 * S.d1 := rfl
  nlinarith

theorem n0_add_L1_le_d2 : S.sched.n0 + S.L1 ≤ S.d2 := by
  have h1 := S.sched.retainedCal_n0_add_L1_le_d1
  have hd1 := S.d1_pos
  have hL2 : 1 ≤ S.L2 := S.L2_ge_one
  have : S.d2 = S.L2 * S.d1 := rfl
  nlinarith

theorem one_le_d2 : 1 ≤ S.d2 := S.sched.common.one_lt_d2.le

/-- Strip regime: `N ≤ 2c₀ n₀/𝔏₂² + 2` boundary intervals carry a cache failure weight `N · 2𝔏₂²ε²/𝔡₂ ≤ 4(c₀+1)𝔏₂²ε²`. -/
theorem strip_regime_cache_sum_le {N : ℕ} {c0 ε : ℝ} (hc0 : 0 ≤ c0)
    (hN : (N : ℝ) ≤ 2 * (c0 * (S.sched.n0 / S.L2 ^ 2)) + 2) :
    (N : ℝ) * (2 * S.L2 ^ 2 * ε ^ 2 / S.d2) ≤ 4 * (c0 + 1) * S.L2 ^ 2 * ε ^ 2 := by
  have hn := S.one_le_n0
  have hL2 := S.L2_pos
  have hL1 : 1 ≤ S.L2 := S.L2_ge_one
  have hd := S.d2_pos
  have hd1 := S.one_le_d2
  have hnd := S.n0_le_d2
  have hq : 0 ≤ 2 * S.L2 ^ 2 * ε ^ 2 / S.d2 := by positivity
  calc (N : ℝ) * (2 * S.L2 ^ 2 * ε ^ 2 / S.d2)
      ≤ (2 * (c0 * (S.sched.n0 / S.L2 ^ 2)) + 2) * (2 * S.L2 ^ 2 * ε ^ 2 / S.d2) :=
        mul_le_mul_of_nonneg_right hN hq
    _ = (4 * c0 * S.sched.n0 / S.d2 + 4 * S.L2 ^ 2 / S.d2) * ε ^ 2 := by
        field_simp
        ring
    _ ≤ (4 * c0 + 4 * S.L2 ^ 2) * ε ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
        have e1 : 4 * c0 * S.sched.n0 / S.d2 ≤ 4 * c0 := by
          rw [div_le_iff₀ hd]; nlinarith
        have e2 : 4 * S.L2 ^ 2 / S.d2 ≤ 4 * S.L2 ^ 2 := by
          rw [div_le_iff₀ hd]; nlinarith [sq_nonneg S.L2]
        linarith
    _ ≤ 4 * (c0 + 1) * S.L2 ^ 2 * ε ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
        have h1 : 1 ≤ S.L2 ^ 2 := one_le_pow₀ hL1
        nlinarith [mul_le_mul_of_nonneg_left h1 hc0]

/-- Whole-range regime (`h_c ≤ h_f`): `N ≤ L_u 𝔏₂⁷(n₀+𝔏₁) + 1` intervals carry a cache failure weight
`N · 2𝔏₂²ε²/𝔡₂ ≤ (2 L_u 𝔏₂⁹ + 2𝔏₂²) ε²`. -/
theorem whole_range_cache_sum_le {N : ℕ} {Lu ε : ℝ} (hLu : 0 ≤ Lu)
    (hN : (N : ℝ) ≤ Lu * S.L2 ^ 7 * (S.sched.n0 + S.L1) + 1) :
    (N : ℝ) * (2 * S.L2 ^ 2 * ε ^ 2 / S.d2) ≤ (2 * Lu * S.L2 ^ 9 + 2 * S.L2 ^ 2) * ε ^ 2 := by
  have hL2 := S.L2_pos
  have hd := S.d2_pos
  have hnd := S.n0_add_L1_le_d2
  have hq : 0 ≤ 2 * S.L2 ^ 2 * ε ^ 2 / S.d2 := by positivity
  calc (N : ℝ) * (2 * S.L2 ^ 2 * ε ^ 2 / S.d2)
      ≤ (Lu * S.L2 ^ 7 * (S.sched.n0 + S.L1) + 1) * (2 * S.L2 ^ 2 * ε ^ 2 / S.d2) :=
        mul_le_mul_of_nonneg_right hN hq
    _ = (2 * Lu * S.L2 ^ 9 * ((S.sched.n0 + S.L1) / S.d2) + 2 * S.L2 ^ 2 / S.d2) * ε ^ 2 := by
        field_simp
    _ ≤ (2 * Lu * S.L2 ^ 9 + 2 * S.L2 ^ 2) * ε ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg ε)
        have e1 : (S.sched.n0 + S.L1) / S.d2 ≤ 1 := by rw [div_le_one hd]; exact hnd
        have e2 : 2 * S.L2 ^ 2 / S.d2 ≤ 2 * S.L2 ^ 2 := by
          have := S.one_le_d2
          rw [div_le_iff₀ hd]; nlinarith [sq_nonneg S.L2]
        have e3 : 0 ≤ 2 * Lu * S.L2 ^ 9 := by positivity
        nlinarith

/-- Strip regime workload: `N ≤ 2c₀n₀/𝔏₂²+2` invocations of allowance at most `A` use at most `(2c₀+2) n₀ A` score
evaluations. -/
theorem strip_regime_workload_le {N : ℕ} {c0 A : ℝ} (hc0 : 0 ≤ c0) (hA : 0 ≤ A)
    (hN : (N : ℝ) ≤ 2 * (c0 * (S.sched.n0 / S.L2 ^ 2)) + 2) :
    (N : ℝ) * A ≤ (2 * c0 + 2) * S.sched.n0 * A := by
  have hn := S.one_le_n0
  have hL1 : 1 ≤ S.L2 := S.L2_ge_one
  have h1 : S.sched.n0 / S.L2 ^ 2 ≤ S.sched.n0 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg S.L2, one_le_pow₀ hL1 (n := 2)]
  have : (N : ℝ) ≤ (2 * c0 + 2) * S.sched.n0 := by nlinarith
  exact mul_le_mul_of_nonneg_right this hA

/-- Whole-range workload: `N ≤ L_u 𝔏₂⁷(n₀+𝔏₁)+1` invocations of allowance at most `A` use at most
`(2 L_u 𝔏₂⁷ 𝔏₁ + 1) n₀ A` score evaluations. -/
theorem whole_range_workload_le {N : ℕ} {Lu A : ℝ} (hLu : 0 ≤ Lu) (hA : 0 ≤ A)
    (hN : (N : ℝ) ≤ Lu * S.L2 ^ 7 * (S.sched.n0 + S.L1) + 1) :
    (N : ℝ) * A ≤ (2 * Lu * S.L2 ^ 7 * S.L1 + 1) * S.sched.n0 * A := by
  have hn := S.one_le_n0
  have hL1 : 1 ≤ S.L1 := S.sched.common.one_lt_L1.le
  have hL2 := S.L2_pos
  have h1 : S.sched.n0 + S.L1 ≤ 2 * S.L1 * S.sched.n0 := by nlinarith
  have h2 : Lu * S.L2 ^ 7 * (S.sched.n0 + S.L1) ≤ Lu * S.L2 ^ 7 * (2 * S.L1 * S.sched.n0) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have : (N : ℝ) ≤ (2 * Lu * S.L2 ^ 7 * S.L1 + 1) * S.sched.n0 := by nlinarith
  exact mul_le_mul_of_nonneg_right this hA

/-- The two prescribed strips: the total number of intervals is `< 2c₀n₀/𝔏₂²+2` (`DirApproxV3BndWork`), hence the
hypothesis of the `strip_regime_*` theorems with `N = N₁ + N₂`. -/
theorem two_strips_count {u₁ v₁ u₂ v₂ c0 : ℝ} (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) (hc0 : 0 ≤ c0)
    (hl₁ : v₁ - u₁ ≤ c0 * S.hC) (hl₂ : v₂ - u₂ ≤ c0 * S.hC) :
    (((Algorithm.stripCount u₁ v₁ S.hF + Algorithm.stripCount u₂ v₂ S.hF : ℕ)) : ℝ) ≤
      2 * (c0 * (S.sched.n0 / S.L2 ^ 2)) + 2 := by
  have := S.bnd_two_strips_count_lt h₁ h₂ hc0 hl₁ hl₂
  push_cast
  linarith

theorem whole_range_count (h : S.hC ≤ S.hF) {u v : ℝ} (huv : u ≤ v) :
    ((Algorithm.stripCount u v S.hF : ℕ) : ℝ) ≤ (v - u) * S.L2 ^ 7 * (S.sched.n0 + S.L1) + 1 :=
  (S.bnd_whole_range_count_lt h huv).le

end SqrtDiffusion.Parameters.DirApproxSchedData
