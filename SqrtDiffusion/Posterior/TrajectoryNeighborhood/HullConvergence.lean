import SqrtDiffusion.Posterior.HullAnalytic
import SqrtDiffusion.Posterior.TiltedHullControl.TiltIntegrals

/-! # Open convergence of tilted finite hulls with linear/quadratic observables -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Topology
namespace SqrtDiffusion.Posterior
variable {Ω κ E : Type*} [MeasurableSpace Ω] [Fintype κ]
  [NormedAddCommGroup E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem memLp_interpolationWeight_two_of_integrable (σ : κ → ℂ) (ℓ : κ → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ℓ i))
    (hint : ∀ i, Integrable (fun x => Real.exp (ℓ i x)) μ)
    (hre : ∀ i, 0 ≤ (σ i).re) (hcap : 2 * ∑ i, (σ i).re ≤ 1) :
    MemLp (interpolationWeight Finset.univ σ ℓ) 2 μ := by
  have hA := measurable_interpolationWeight Finset.univ σ ℓ (fun i _ => hmeas i)
  have hsum : Integrable (fun x => ∑ i, (σ i).re * Real.exp (ℓ i x)) μ :=
    integrable_finsetSum _ (fun i _ => (hint i).const_mul _)
  have hdom : Integrable (fun x => 1 - 2 * ∑ i, (σ i).re +
      2 * ∑ i, (σ i).re * Real.exp (ℓ i x)) μ :=
    (integrable_const _).add (hsum.const_mul 2)
  have hsquare : Integrable (fun x => ‖interpolationWeight Finset.univ σ ℓ x‖ ^ 2) μ := by
    apply hdom.mono' (hA.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact complex_exp_sum_norm_sq_le Finset.univ σ (fun i => ℓ i x)
      (fun i _ => hre i) (by simpa using hcap)
  apply (integrable_norm_rpow_iff hA.aestronglyMeasurable
    (p := (2 : ENNReal)) (by norm_num) (by norm_num)).mp
  simpa using hsquare

omit [IsProbabilityMeasure μ] in
theorem memLp_norm_mul_exp_of_growth {V : Ω → E} {Θ : Ω → ℝ} {θ a : ℝ}
    (hV : AEStronglyMeasurable V μ) (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    (hbound : ∀ x, ‖V x‖ ≤ 1 + Θ x) (ha : 2*a < θ)
    (hexp : Integrable (fun x => Real.exp (θ * Θ x)) μ) :
    MemLp (fun x => ‖V x‖ * Real.exp (a * Θ x)) 2 μ := by
  have he : Integrable (fun x => Real.exp ((2*a+(θ-2*a))*Θ x)) μ := by
    simpa only [add_sub_cancel] using hexp
  have h0 := integrable_exp_mul_of_le hΘm hΘ ha.le hexp
  have h1 := integrable_rpow_mul_exp_of_exponential hΘm hΘ
    (p := 1) (by norm_num) (a := θ-2*a) (b := 2*a) (by linarith) he
  have h2 := integrable_rpow_mul_exp_of_exponential hΘm hΘ
    (p := 2) (by norm_num) (a := θ-2*a) (b := 2*a) (by linarith) he
  simp only [Real.rpow_one, Real.rpow_two] at h1 h2
  have hI : Integrable (fun x => (1 + Θ x)^2 * Real.exp ((2*a)*Θ x)) μ := by
    convert (h0.add (h1.const_mul 2)).add h2 using 1
    ext x; simp only [Pi.add_apply]; ring
  have hm : AEStronglyMeasurable (fun x => ‖V x‖ * Real.exp (a * Θ x)) μ :=
    hV.norm.mul (hΘm.const_mul a).exp.aestronglyMeasurable
  have hi : Integrable (fun x => ‖‖V x‖ * Real.exp (a * Θ x)‖ ^ 2) μ := by
    apply hI.mono' (hm.norm.pow 2)
    filter_upwards [] with x
    simp only [Pi.pow_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), mul_pow]
    have heq : Real.exp (a * Θ x)^2 = Real.exp ((2*a)*Θ x) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2)
      (Real.exp_nonneg _)
  apply (integrable_norm_rpow_iff hm (p := (2:ENNReal)) (by norm_num) (by norm_num)).mp
  simpa using hi

/-- The added residual statistic has a coefficient of either sign. -/
def optionHullStatistics (ℓ : κ → Ω → ℝ) (g : Ω → ℝ) : Option κ → Ω → ℝ
  | none => g
  | some i => ℓ i

theorem mem_hullDomain_option_of_exp {V : Ω → E} {ℓ : κ → Ω → ℝ} {g Θ : Ω → ℝ}
    {θ : ℝ} (hV : AEStronglyMeasurable V μ) (hℓ : ∀ i, Measurable (ℓ i))
    (hℓexp : ∀ i, Integrable (fun x => Real.exp (ℓ i x)) μ)
    (hg : Measurable g) (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    (hgΘ : ∀ x, |g x| ≤ Θ x) (hbound : ∀ x, ‖V x‖ ≤ 1 + Θ x)
    (hexp : Integrable (fun x => Real.exp (θ * Θ x)) μ) (r : Option κ → ℝ)
    (hr : ∀ i, 0 ≤ r (some i)) (hsum : 2 * ∑ i, r (some i) ≤ 1)
    (htilt : 2 * |r none| < θ) :
    r ∈ hullDomain μ V (optionHullStatistics ℓ g) := by
  let A := interpolationWeight Finset.univ (fun i => (r (some i) : ℂ)) ℓ
  have hA : MemLp A 2 μ := memLp_interpolationWeight_two_of_integrable _ ℓ hℓ hℓexp
    (by simpa using hr) (by simpa using hsum)
  have hB := memLp_norm_mul_exp_of_growth hV hΘm hΘ hbound htilt hexp
  have hI := hA.norm.integrable_mul hB
  have hm : AEStronglyMeasurable
      (fun x => ‖V x‖ * Real.exp (∑ i, r i * optionHullStatistics ℓ g i x)) μ := by
    refine hV.norm.mul ?_
    apply Measurable.aestronglyMeasurable
    apply Measurable.exp
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (by cases i <;> simp_all [optionHullStatistics]))
  apply hI.mono' hm
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (by positivity)]
  have hAn : ‖A x‖ = Real.exp (∑ i, r (some i) * ℓ i x) := by
    dsimp [A, interpolationWeight, interpolationExponent]
    rw [Complex.norm_exp]
    simp
  simp only [Pi.mul_apply] at *
  rw [hAn]
  have hrg : r none * g x ≤ |r none| * Θ x := calc
    _ ≤ |r none * g x| := le_abs_self _
    _ = |r none| * |g x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hgΘ x) (abs_nonneg _)
  rw [Fintype.sum_option]
  change ‖V x‖ * Real.exp (r none * g x + ∑ i, r (some i) * ℓ i x) ≤ _
  have he := Real.exp_le_exp.mpr (add_le_add_right hrg (∑ i, r (some i) * ℓ i x))
  calc
    _ ≤ ‖V x‖ * Real.exp (|r none| * Θ x + ∑ i, r (some i) * ℓ i x) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using he) (norm_nonneg _)
    _ = _ := by rw [Real.exp_add]; ring

theorem mem_interior_hullDomain_option_of_exp {V : Ω → E} {ℓ : κ → Ω → ℝ} {g Θ : Ω → ℝ}
    {θ : ℝ} (hV : AEStronglyMeasurable V μ) (hℓ : ∀ i, Measurable (ℓ i))
    (hℓexp : ∀ i, Integrable (fun x => Real.exp (ℓ i x)) μ)
    (hg : Measurable g) (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    (hgΘ : ∀ x, |g x| ≤ Θ x) (hbound : ∀ x, ‖V x‖ ≤ 1 + Θ x)
    (hexp : Integrable (fun x => Real.exp (θ * Θ x)) μ) (r : Option κ → ℝ)
    (hr : ∀ i, 0 < r (some i)) (hsum : 2 * ∑ i, r (some i) < 1)
    (htilt : 2 * |r none| < θ) :
    r ∈ interior (hullDomain μ V (optionHullStatistics ℓ g)) := by
  have ho1 : IsOpen {v : Option κ → ℝ | ∀ i, 0 < v (some i)} := by
    simpa only [ofPred_forall] using isOpen_iInter_of_finite
      (fun i : κ => isOpen_lt continuous_const (continuous_apply (some i)))
  have ho2 : IsOpen {v : Option κ → ℝ | 2 * ∑ i, v (some i) < 1} :=
    isOpen_lt (continuous_const.mul (continuous_finsetSum _ (fun i _ => continuous_apply (some i))))
      continuous_const
  have ho3 : IsOpen {v : Option κ → ℝ | 2 * |v none| < θ} :=
    isOpen_lt (continuous_const.mul ((continuous_apply none).abs)) continuous_const
  exact interior_maximal (fun v hv => mem_hullDomain_option_of_exp hV hℓ hℓexp hg hΘm hΘ
    hgΘ hbound hexp v (fun i => (hv.1 i).le) hv.2.1.le hv.2.2)
    (ho1.inter (ho2.inter ho3)) ⟨hr, hsum, htilt⟩
end SqrtDiffusion.Posterior
