import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Sequences

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace T2IntegralContinuity

variable {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E]

/-- A uniformly L²-bounded family is uniformly integrable in L¹. -/
theorem unifIntegrable_one_of_eLpNorm_two_le {f : ι → Ω → E} {C : ℝ≥0}
    (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : ∀ i, eLpNorm (f i) 2 μ ≤ C) : UnifIntegrable f 1 μ := by
  have ht : Tendsto (fun ε : ℝ≥0∞ => (C : ℝ≥0∞) * ε ^ (1 / 2 : ℝ))
      (𝓝 0) (𝓝 0) := by
    have hr : Tendsto (fun ε : ℝ≥0∞ => ε ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)
    simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
      hr (Or.inr ENNReal.coe_ne_top)
  apply tendsto_nhds_bot_mono ht
  filter_upwards [] with ε
  simp only [iSup_le_iff]
  intro i s hs
  calc
    eLpNorm (f i) 1 (μ.restrict s) ≤
        eLpNorm (f i) 2 (μ.restrict s) * (μ s) ^ (1 / 2 : ℝ) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := μ.restrict s) (p := 1) (q := 2) (by norm_num) (hm i).restrict using 1
      norm_num
    _ ≤ (C : ℝ≥0∞) * ε ^ (1 / 2 : ℝ) := by
      gcongr
      exact (eLpNorm_restrict_le (f i) 2 μ s).trans (hb i)


variable [IsFiniteMeasure μ] [NormedSpace ℝ E]

/-- Vitali convergence for a sequence with a common finite L² bound. -/
theorem tendsto_integral_of_eLpNorm_two_le {f : ℕ → Ω → E} {g : Ω → E} {C : ℝ≥0}
    (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : ∀ n, eLpNorm (f n) 2 μ ≤ C)
    (hg : MemLp g 2 μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hi : ∀ n, Integrable (f n) μ := fun n =>
    (show MemLp (f n) 2 μ from lt_of_le_of_lt (hb n) ENNReal.coe_lt_top).integrable
      (by norm_num)
  exact tendsto_integral_of_L1' g (Eventually.of_forall hi)
    (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hm
      (memLp_one_iff_integrable.mpr (hg.integrable (by norm_num)))
      (unifIntegrable_one_of_eLpNorm_two_le hm hb) ht)

/-- A finite-measure integral is continuous at a parameter under a global L² bound
and almost-everywhere pointwise continuity at that parameter. -/
theorem continuousAt_integral_of_eLpNorm_two_le
    {T : Type*} [TopologicalSpace T] [FrechetUrysohnSpace T]
    {f : T → Ω → E} {t₀ : T} {C : ℝ≥0}
    (hm : ∀ t, AEStronglyMeasurable (f t) μ)
    (hb : ∀ t, eLpNorm (f t) 2 μ ≤ C)
    (hc : ∀ᵐ x ∂μ, ContinuousAt (fun t => f t x) t₀) :
    ContinuousAt (fun t => ∫ x, f t x ∂μ) t₀ := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  apply tendsto_integral_of_eLpNorm_two_le (fun n => hm (u n)) (fun n => hb (u n))
    (lt_of_le_of_lt (hb t₀) ENNReal.coe_lt_top)
  filter_upwards [hc] with x hx
  exact hx.tendsto.comp hu


/-- Local uniform L² control suffices; the conclusion includes actual integrability
at the base point so no convention for a nonintegrable Bochner integral is used. -/
theorem integrable_and_continuousAt_integral_of_locally_bdd_eLpNorm_two
    {T : Type*} [TopologicalSpace T] [FrechetUrysohnSpace T]
    {f : T → Ω → E} {t₀ : T}
    (hb : ∃ C : ℝ≥0, ∀ᶠ t in 𝓝 t₀, eLpNorm (f t) 2 μ ≤ C)
    (hc : ∀ᵐ x ∂μ, ContinuousAt (fun t => f t x) t₀) :
    Integrable (f t₀) μ ∧ ContinuousAt (fun t => ∫ x, f t x ∂μ) t₀ := by
  classical
  obtain ⟨C, hC⟩ := hb
  have h₀ : eLpNorm (f t₀) 2 μ ≤ C := hC.self_of_nhds
  have hL₂ : MemLp (f t₀) 2 μ := lt_of_le_of_lt h₀ ENNReal.coe_lt_top
  refine ⟨hL₂.integrable (by norm_num), ?_⟩
  let F : T → Ω → E := fun t => if eLpNorm (f t) 2 μ ≤ C then f t else f t₀
  have hF : ∀ t, eLpNorm (F t) 2 μ ≤ C := by
    intro t
    dsimp [F]
    split_ifs with h
    · exact h
    · exact h₀
  have hFm : ∀ t, AEStronglyMeasurable (F t) μ := fun t =>
    (show MemLp (F t) 2 μ from lt_of_le_of_lt (hF t) ENNReal.coe_lt_top).aestronglyMeasurable
  have hFc : ∀ᵐ x ∂μ, ContinuousAt (fun t => F t x) t₀ := by
    filter_upwards [hc] with x hx
    apply hx.congr_of_eventuallyEq
    filter_upwards [hC] with t ht
    simp [F, ht]
  apply (continuousAt_integral_of_eLpNorm_two_le hFm hF hFc).congr_of_eventuallyEq
  filter_upwards [hC] with t ht
  simp [F, ht]


/-- A real integral-square bound can be used in place of an extended L² bound.
Square-integrability is explicitly required, since a real Bochner integral alone
can equal zero by convention when its integrand is not integrable. -/
theorem integrable_and_continuousAt_integral_of_locally_bdd_integral_sq_norm
    {T : Type*} [TopologicalSpace T] [FrechetUrysohnSpace T]
    {f : T → Ω → E} {t₀ : T}
    (hm : ∀ t, AEStronglyMeasurable (f t) μ)
    (hb : ∃ B : ℝ, ∀ᶠ t in 𝓝 t₀,
      Integrable (fun x => ‖f t x‖ ^ 2) μ ∧ (∫ x, ‖f t x‖ ^ 2 ∂μ) ≤ B)
    (hc : ∀ᵐ x ∂μ, ContinuousAt (fun t => f t x) t₀) :
    Integrable (f t₀) μ ∧ ContinuousAt (fun t => ∫ x, f t x ∂μ) t₀ := by
  apply integrable_and_continuousAt_integral_of_locally_bdd_eLpNorm_two ?_ hc
  obtain ⟨B, hB⟩ := hb
  refine ⟨(ENNReal.ofReal (B ^ (1 / 2 : ℝ))).toNNReal, ?_⟩
  filter_upwards [hB] with t ht
  have hL₂ : MemLp (f t) 2 μ := (memLp_two_iff_integrable_sq_norm (hm t)).mpr ht.1
  rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
    hL₂.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow (integral_nonneg (fun x => sq_nonneg ‖f t x‖)) ht.2 (by positivity)

/-- Scalar version of the local square-bound continuity criterion. -/
theorem integrable_and_continuousAt_integral_of_locally_bdd_integral_sq
    {T : Type*} [TopologicalSpace T] [FrechetUrysohnSpace T]
    {f : T → Ω → ℝ} {t₀ : T}
    (hm : ∀ t, AEStronglyMeasurable (f t) μ)
    (hb : ∃ B : ℝ, ∀ᶠ t in 𝓝 t₀,
      Integrable (fun x => f t x ^ 2) μ ∧ (∫ x, f t x ^ 2 ∂μ) ≤ B)
    (hc : ∀ᵐ x ∂μ, ContinuousAt (fun t => f t x) t₀) :
    Integrable (f t₀) μ ∧ ContinuousAt (fun t => ∫ x, f t x ∂μ) t₀ := by
  apply integrable_and_continuousAt_integral_of_locally_bdd_integral_sq_norm hm ?_ hc
  simpa only [Real.norm_eq_abs, sq_abs] using hb

end T2IntegralContinuity
