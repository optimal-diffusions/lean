import SqrtDiffusion.Parameters.DirApproxV3BndScales
import SqrtDiffusion.Algorithm.FineStrip
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxFailEvals

/-! # `lem:approximate-boundary-step`: deterministic workload and the first cache exception

Manuscript: `main_upper_v3_sections/predictor_approximate_scores.tex` l. 692-710 (the last two paragraphs of the proof).

**Workload (deterministic).** The boundary intervals of the prescribed grid lie in the fine strips (`Algorithm.FineStrip`:
`stripCount u v f = ⌈(v-u)/f⌉`).  With `h_c/h_f = d₁/((n₀+𝔏₁)𝔏₂²)`:

* `hC_div_hF`, `hC_div_hF_le`: `h_c/h_f = d₁/((n₀+𝔏₁)𝔏₂²) ≤ n₀/𝔏₂²` (as `d* ≤ n₀²`, `n₀ ≥ 1`);
* `bnd_strip_count_lt`: a strip of length at most `ℓ` has `< ℓ/h_f + 1` cells; with `ℓ ≤ c₀ h_c` this is
  `< c₀ h_c/h_f + 1 ≤ c₀ n₀/𝔏₂² + 1`;
* `bnd_whole_range_*`: if `h_c ≤ h_f` then `d₁ ≤ 𝔏₂²(n₀+𝔏₁)`, and the whole-range count satisfies
  `(u_max - u_min)/h_f = (u_max - u_min) 𝔏₂⁵ d₁ ≤ (u_max - u_min) 𝔏₂⁷ (n₀+𝔏₁)`.

**Cache exception.** `markov_restricted`: for a measure `μ ≤ q` and `∫⁻ ‖F‖² dq ≤ ε²`, `μ{E < ‖F‖} ≤ ε²/E²`.
`bnd_cache_failure_le`: the raw cache `m̂_s(z)`, queried under a restricted measure `μ ≤ q_s`, violates `E_b` with
`μ`-measure at most `2𝔏₂² ε_sc²/d₂` (the score error assumption `ScoreErrorAssumption`, `E_b² = d₂/(2𝔏₂²)`);
`bnd_failure_budget*`: the sums over the boundary intervals are `4𝔏₂²ε_sc²/d₂ + 4𝔏₂⁶ h_c ε_sc²` (strip regime, two strips)
and `2𝔏₂²ε_sc²/d₂ + 2 (u_max-u_min) 𝔏₂⁶ ε_sc²` (whole-range regime): both are `≤ 𝔏₂^C ε_sc²`.

The grid construction itself, the per-invocation allowance `poly(𝔏₁)` of `thm:bounded-drift`, and `prop:guiding-trajectory`
are not in Lean; the counts are stated for the strips of `FineStrip` and the allowance is a parameter.
-/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Parameters.DirApproxSchedData
variable (S : DirApproxSchedData)

/-- `1/h_f = 𝔏₂⁵ d₁`. -/
theorem inv_hF : 1 / S.hF = S.L2 ^ 5 * S.d1 := by
  have hL := S.L2_pos
  have hd := S.d1_pos
  have hd2 : S.sched.common.d2 = S.sched.common.L2 * S.sched.common.d1 := rfl
  show 1 / S.sched.hF = S.sched.common.L2 ^ 5 * S.sched.common.d1
  unfold ReferenceSchedule.hF
  rw [hd2]
  field_simp

/-- `1/h_f = 𝔏₂⁴ d₂`. -/
theorem inv_hF4 : 1 / S.hF = S.L2 ^ 4 * S.d2 := by
  have hL := S.L2_pos
  have hd := S.d2_pos
  show 1 / S.sched.hF = S.sched.common.L2 ^ 4 * S.sched.common.d2
  unfold ReferenceSchedule.hF
  field_simp

/-- `h_c/h_f = d₁/((n₀+𝔏₁)𝔏₂²)`. -/
theorem hC_div_hF : S.hC / S.hF = S.d1 / ((S.sched.n0 + S.L1) * S.L2 ^ 2) := by
  have hn := S.sched.retainedCal_one_le_n0_add_L1
  have hL := S.L2_pos
  have hd := S.d1_pos
  have hd2 : S.sched.common.d2 = S.sched.common.L2 * S.sched.common.d1 := rfl
  show S.sched.hC / S.sched.hF = S.sched.common.d1 /
    ((S.sched.n0 + S.sched.common.L1) * S.sched.common.L2 ^ 2)
  unfold ReferenceSchedule.hC ReferenceSchedule.hF
  rw [hd2]
  field_simp

theorem one_le_n0 : 1 ≤ S.sched.n0 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt S.data.dstar := by
    have := S.data.one_le_dstar
    simpa using Real.sqrt_le_sqrt this
  exact h1.trans S.sched.sqrt_dstar_le

theorem dstar_le_n0_sq : S.data.dstar ≤ S.sched.n0 ^ 2 := by
  have h1 := S.sched.sqrt_dstar_le
  have h2 : (0 : ℝ) ≤ Real.sqrt S.data.dstar := Real.sqrt_nonneg _
  have h3 := Real.sq_sqrt (show 0 ≤ S.data.dstar by linarith [S.data.one_le_dstar])
  nlinarith

/-- `d₁ ≤ n₀ (n₀ + 𝔏₁)`. -/
theorem d1_le_n0_mul : S.d1 ≤ S.sched.n0 * (S.sched.n0 + S.L1) := by
  have h1 := S.dstar_le_n0_sq
  have hn := S.one_le_n0
  have hL1 := S.L1_pos
  show S.data.dstar + S.sched.common.L1 ≤ _
  nlinarith

/-- `h_c/h_f ≤ n₀/𝔏₂²` (hence the boundary count `C(1 + h_c/h_f)` is `O(1 + n₀/𝔏₂²)`). -/
theorem hC_div_hF_le : S.hC / S.hF ≤ S.sched.n0 / S.L2 ^ 2 := by
  rw [S.hC_div_hF]
  have hn := S.sched.retainedCal_one_le_n0_add_L1
  have hL := S.L2_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := S.d1_le_n0_mul
  nlinarith [pow_pos hL 2]

/-- If `h_c ≤ h_f` (no coarse interval): `d₁ ≤ 𝔏₂² (n₀ + 𝔏₁)`. -/
theorem d1_le_of_hC_le_hF (h : S.hC ≤ S.hF) : S.d1 ≤ S.L2 ^ 2 * (S.sched.n0 + S.L1) := by
  have h1 := S.hC_div_hF
  have hF := S.sched.hF_pos
  have hn := S.sched.retainedCal_one_le_n0_add_L1
  have hL := S.L2_pos
  have h2 : S.hC / S.hF ≤ 1 := (div_le_one hF).2 h
  rw [h1, div_le_one (by positivity)] at h2
  linarith

/-- The number of cells of a strip of length at most `c₀ h_c` is less than `c₀ n₀/𝔏₂² + 1`. -/
theorem bnd_strip_count_lt {u v c0 : ℝ} (huv : u ≤ v) (hc0 : 0 ≤ c0) (hlen : v - u ≤ c0 * S.hC) :
    (Algorithm.stripCount u v S.hF : ℝ) < c0 * (S.sched.n0 / S.L2 ^ 2) + 1 := by
  have hF := S.sched.hF_pos
  have hb := (Algorithm.stripCount_bounds huv hF).2
  have h1 : (v - u) / S.hF ≤ c0 * (S.hC / S.hF) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlen hF.le
  have h2 := S.hC_div_hF_le
  have h3 : c0 * (S.hC / S.hF) ≤ c0 * (S.sched.n0 / S.L2 ^ 2) := mul_le_mul_of_nonneg_left h2 hc0
  linarith

/-- Two strips (both boundary strips, any prescribed phase): total count `< 2 c₀ n₀/𝔏₂² + 2`. -/
theorem bnd_two_strips_count_lt {u₁ v₁ u₂ v₂ c0 : ℝ} (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) (hc0 : 0 ≤ c0)
    (hl₁ : v₁ - u₁ ≤ c0 * S.hC) (hl₂ : v₂ - u₂ ≤ c0 * S.hC) :
    (Algorithm.stripCount u₁ v₁ S.hF : ℝ) + Algorithm.stripCount u₂ v₂ S.hF <
      2 * (c0 * (S.sched.n0 / S.L2 ^ 2)) + 2 := by
  have a := S.bnd_strip_count_lt h₁ hc0 hl₁
  have b := S.bnd_strip_count_lt h₂ hc0 hl₂
  linarith

/-- Whole-range count when `h_c ≤ h_f`: `(u_max - u_min)/h_f = (u_max - u_min) 𝔏₂⁵ d₁ ≤ (u_max - u_min) 𝔏₂⁷(n₀+𝔏₁)`. -/
theorem bnd_whole_range_le (h : S.hC ≤ S.hF) {Lu : ℝ} (hLu : 0 ≤ Lu) :
    Lu / S.hF ≤ Lu * S.L2 ^ 7 * (S.sched.n0 + S.L1) := by
  have h1 := S.d1_le_of_hC_le_hF h
  have h2 : Lu / S.hF = Lu * (S.L2 ^ 5 * S.d1) := by
    rw [div_eq_mul_one_div, S.inv_hF]
  rw [h2]
  have hL := S.L2_pos
  have : S.L2 ^ 5 * S.d1 ≤ S.L2 ^ 5 * (S.L2 ^ 2 * (S.sched.n0 + S.L1)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  calc Lu * (S.L2 ^ 5 * S.d1) ≤ Lu * (S.L2 ^ 5 * (S.L2 ^ 2 * (S.sched.n0 + S.L1))) :=
        mul_le_mul_of_nonneg_left this hLu
    _ = Lu * S.L2 ^ 7 * (S.sched.n0 + S.L1) := by ring

/-- The whole-range strip count is `< (u_max - u_min) 𝔏₂⁷ (n₀ + 𝔏₁) + 1` when `h_c ≤ h_f`. -/
theorem bnd_whole_range_count_lt (h : S.hC ≤ S.hF) {u v : ℝ} (huv : u ≤ v) :
    (Algorithm.stripCount u v S.hF : ℝ) < (v - u) * S.L2 ^ 7 * (S.sched.n0 + S.L1) + 1 := by
  have hF := S.sched.hF_pos
  have hb := (Algorithm.stripCount_bounds huv hF).2
  have := S.bnd_whole_range_le h (Lu := v - u) (sub_nonneg.2 huv)
  linarith

/-- The sum of the per-interval weights over the strip regime: `2 (1 + h_c/h_f) (2𝔏₂²ε²/d₂) =
4𝔏₂²ε²/d₂ + 4𝔏₂⁶ h_c ε²`. -/
theorem bnd_failure_budget (eps : ℝ) :
    2 * (1 + S.hC / S.hF) * (2 * S.L2 ^ 2 * eps ^ 2 / S.d2) =
      4 * S.L2 ^ 2 * eps ^ 2 / S.d2 + 4 * S.L2 ^ 6 * S.hC * eps ^ 2 := by
  have h1 : S.hC / S.hF = S.hC * (S.L2 ^ 4 * S.d2) := by
    rw [div_eq_mul_one_div, S.inv_hF4]
  have hd := S.d2_pos
  rw [h1]
  field_simp
  ring

/-- Whole-range regime: `(1 + L_u/h_f)(2𝔏₂²ε²/d₂) = 2𝔏₂²ε²/d₂ + 2 L_u 𝔏₂⁶ ε²`. -/
theorem bnd_failure_budget_whole (Lu eps : ℝ) :
    (1 + Lu / S.hF) * (2 * S.L2 ^ 2 * eps ^ 2 / S.d2) =
      2 * S.L2 ^ 2 * eps ^ 2 / S.d2 + 2 * Lu * S.L2 ^ 6 * eps ^ 2 := by
  have h1 : Lu / S.hF = Lu * (S.L2 ^ 4 * S.d2) := by
    rw [div_eq_mul_one_div, S.inv_hF4]
  have hd := S.d2_pos
  rw [h1]
  field_simp

end SqrtDiffusion.Parameters.DirApproxSchedData

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Parameters SqrtDiffusion.Posterior

/-- **Markov's inequality under a restricted measure**: `μ ≤ q`, `∫⁻ ‖F‖² dq ≤ ε²` give `μ{E < ‖F‖} ≤ ε²/E²`. -/
theorem markov_restricted {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    {q μ : Measure α} (hμ : μ ≤ q) {F : α → V} (hF : Measurable (fun x => ‖F x‖)) {E ε2 : ℝ} (hE : 0 < E)
    (hint : (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂q) ≤ ENNReal.ofReal ε2) :
    μ {x | E < ‖F x‖} ≤ ENNReal.ofReal (ε2 / E ^ 2) := by
  have hm : Measurable (fun x => ENNReal.ofReal (‖F x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hF.pow_const 2)
  have hsub : {x | E < ‖F x‖} ⊆ {x | ENNReal.ofReal (E ^ 2) ≤ ENNReal.ofReal (‖F x‖ ^ 2)} := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ E := hE.le
    nlinarith [hx.out]
  have h1 := mul_meas_ge_le_lintegral₀ hm.aemeasurable (ENNReal.ofReal (E ^ 2)) (μ := q)
  have h2 : q {x | E < ‖F x‖} ≤ q {x | ENNReal.ofReal (E ^ 2) ≤ ENNReal.ofReal (‖F x‖ ^ 2)} :=
    measure_mono hsub
  have hE2 : 0 < E ^ 2 := by positivity
  have h3 : ENNReal.ofReal (E ^ 2) * q {x | E < ‖F x‖} ≤ ENNReal.ofReal ε2 :=
    (by gcongr : ENNReal.ofReal (E ^ 2) * q {x | E < ‖F x‖} ≤
      ENNReal.ofReal (E ^ 2) * q {x | ENNReal.ofReal (E ^ 2) ≤ ENNReal.ofReal (‖F x‖ ^ 2)}).trans
      (h1.trans hint)
  have h4 : q {x | E < ‖F x‖} ≤ ENNReal.ofReal ε2 / ENNReal.ofReal (E ^ 2) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hE2.ne')) (Or.inl ENNReal.ofReal_ne_top)]
    rwa [mul_comm]
  rw [ENNReal.ofReal_div_of_pos hE2]
  exact (hμ _).trans h4

/-- **The first cache exception** (`lem:approximate-boundary-step`, last paragraph): the raw cache `m̂_s(z)` queried under a
restricted measure `μ ≤ q_s` violates `E_b = ε_b/𝔏₂` with `μ`-measure at most `2𝔏₂² ε_sc²/d₂`, by the score error
assumption `eq:score-assumption-normalized` and `E_b² = d₂/(2𝔏₂²)`. -/
theorem bnd_cache_failure_le (S : DirApproxSchedData)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
    (field : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (hf : Measurable (Function.uncurry field)) {umax εsc s : ℝ}
    (hass : ScoreErrorAssumption prior field umax εsc) (hs : s ≤ umax)
    (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (hμ : μ ≤ Channel.outputLaw prior s) :
    μ {z | S.bndE < ‖Tests.meanHistoryScoreError prior field s z‖} ≤
      ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) := by
  have hE := S.bndE_pos
  have hm := Tests.measurable_meanHistoryScoreError prior field hf s
  have hint := hass s hs
  have := markov_restricted hμ hm.norm hE hint
  refine this.trans (le_of_eq ?_)
  congr 1
  have hL := S.L2_pos
  have hd := S.d2_pos
  have hd1 := S.d1_pos
  rw [S.bndE_sq, show S.d2 = S.L2 * S.d1 from rfl]
  field_simp

/-- The weighted form `E_{z∼q_s}[w(z) 1{|m̂_s(z) - m_s(z)| > E_b}] ≤ 2𝔏₂² ε_sc²/d₂`, `0 ≤ w ≤ 1` (the manuscript's
"weighted probability"): the restricted measure is `μ = q_s.withDensity w ≤ q_s`. -/
theorem bnd_cache_failure_weighted_le (S : DirApproxSchedData)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
    (field : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (hf : Measurable (Function.uncurry field)) {umax εsc s : ℝ}
    (hass : ScoreErrorAssumption prior field umax εsc) (hs : s ≤ umax)
    (w : EuclideanSpace ℝ (Fin S.data.d) → ℝ≥0∞) (_hw : Measurable w) (hw1 : ∀ z, w z ≤ 1) :
    (∫⁻ z in {z | S.bndE < ‖Tests.meanHistoryScoreError prior field s z‖}, w z ∂Channel.outputLaw prior s) ≤
      ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) := by
  have hμ : (Channel.outputLaw prior s).withDensity w ≤ Channel.outputLaw prior s := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [withDensity_apply _ hA]
    calc ∫⁻ z in A, w z ∂Channel.outputLaw prior s ≤ ∫⁻ _ in A, 1 ∂Channel.outputLaw prior s :=
          lintegral_mono fun z => hw1 z
      _ = Channel.outputLaw prior s A := by simp
  have hm := Tests.measurable_meanHistoryScoreError prior field hf s
  have hA : MeasurableSet {z | S.bndE < ‖Tests.meanHistoryScoreError prior field s z‖} :=
    measurableSet_lt measurable_const hm.norm
  have := bnd_cache_failure_le S prior field hf hass hs _ hμ
  rwa [withDensity_apply _ hA] at this

end SqrtDiffusion.Algorithm.DirectApprox
