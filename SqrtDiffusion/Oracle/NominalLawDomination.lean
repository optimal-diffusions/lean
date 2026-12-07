import SqrtDiffusion.Posterior.EulerDensity
import SqrtDiffusion.Oracle.AnchorQueryDomination
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Nominal-law domination by change of variables

The step "image of the restricted starting measure `μ_s ≤ q_s` has density at most
`e^B q_u`" of the manuscript (proof of Proposition `prop:exact-score`, `lem:euler-density`
and `lem:perturbed-euler-density`), for the actual channel laws `Channel.outputLaw`.

`map_restrict_le_of_density_distortion` is the abstract change-of-variables statement for an
injective map that is differentiable within a measurable set. `eulerMap_pushforward_le` and
`perturbedEulerMap_pushforward_le` instantiate it with the density distortion bounds of
`Posterior.EulerDensity`. Their conclusion is exactly the premise `hnom` of
`Oracle.retained_anchor_query_domination`, with the unnormalized restricted measure
`μ.restrict S`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Change of variables for density domination.** Let `T` be injective on a measurable set
`S`, differentiable within `S` with derivative `T' z`, and measurable. Let `μ` have density at
most `q_s` with respect to the Haar measure `ν`, and suppose that on `S`
`q_s(z) ≤ q_u(T z) · |det T'(z)| · K`. Then the image of the restricted (unnormalized) measure
`μ.restrict S` under `T` is dominated by `K · q_u ν`. -/
theorem map_restrict_le_of_density_distortion (ν : Measure E) [ν.IsAddHaarMeasure]
    {S : Set E} (hS : MeasurableSet S) {T : E → E} {T' : E → E →L[ℝ] E}
    (hTm : Measurable T) (hT' : ∀ z ∈ S, HasFDerivWithinAt T (T' z) S z)
    (hinj : Set.InjOn T S) {qs qu : E → ℝ} (hqu : ∀ x, 0 ≤ qu x) {μ : Measure E}
    (hμ : μ ≤ ν.withDensity (fun z => ENNReal.ofReal (qs z))) {K : ℝ}
    (hK : ∀ z ∈ S, qs z ≤ qu (T z) * |(T' z).det| * K) :
    (μ.restrict S).map T ≤
      ENNReal.ofReal K • ν.withDensity (fun x => ENNReal.ofReal (qu x)) := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply hTm hA, Measure.restrict_apply (hTm hA), Measure.smul_apply,
    withDensity_apply _ hA, smul_eq_mul]
  set s' : Set E := T ⁻¹' A ∩ S with hs'def
  have hs' : MeasurableSet s' := (hTm hA).inter hS
  have hpt : ∀ z ∈ s', ENNReal.ofReal (qs z) ≤
      ENNReal.ofReal K * (ENNReal.ofReal |(T' z).det| * ENNReal.ofReal (qu (T z))) := by
    intro z hz
    refine (ENNReal.ofReal_le_ofReal (hK z hz.2)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg (hqu _) (abs_nonneg _)), ENNReal.ofReal_mul (hqu _)]
    ring
  have hsub : s' ⊆ S := Set.inter_subset_right
  calc μ s' ≤ (ν.withDensity (fun z => ENNReal.ofReal (qs z))) s' := Measure.le_iff'.1 hμ s'
    _ = ∫⁻ z in s', ENNReal.ofReal (qs z) ∂ν := withDensity_apply _ hs'
    _ ≤ ∫⁻ z in s', ENNReal.ofReal K *
          (ENNReal.ofReal |(T' z).det| * ENNReal.ofReal (qu (T z))) ∂ν :=
        setLIntegral_mono' hs' hpt
    _ = ENNReal.ofReal K * ∫⁻ z in s', ENNReal.ofReal |(T' z).det| * ENNReal.ofReal (qu (T z)) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal K * ∫⁻ x in T '' s', ENNReal.ofReal (qu x) ∂ν := by
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul ν hs'
          (fun z hz => (hT' z (hsub hz)).mono hsub) (hinj.mono hsub)]
    _ ≤ ENNReal.ofReal K * ∫⁻ x in A, ENNReal.ofReal (qu x) ∂ν := by
        gcongr
        rintro _ ⟨z, hz, rfl⟩
        exact hz.1

/-- Logarithmic form of `map_restrict_le_of_density_distortion`: the density distortion
`log q_s(z) / (q_u(T z) |det T'(z)|)` is at most `Bf z ≤ B` on `S`. -/
theorem map_restrict_le_of_log_density_distortion (ν : Measure E) [ν.IsAddHaarMeasure]
    {S : Set E} (hS : MeasurableSet S) {T : E → E} {T' : E → E →L[ℝ] E}
    (hTm : Measurable T) (hT' : ∀ z ∈ S, HasFDerivWithinAt T (T' z) S z)
    (hinj : Set.InjOn T S) {qs qu : E → ℝ} (hqu : ∀ x, 0 ≤ qu x) {μ : Measure E}
    (hμ : μ ≤ ν.withDensity (fun z => ENNReal.ofReal (qs z)))
    (hpos : ∀ z ∈ S, 0 < qu (T z) * |(T' z).det|) {Bf : E → ℝ} {B : ℝ}
    (hlog : ∀ z ∈ S, Real.log (qs z / (qu (T z) * |(T' z).det|)) ≤ Bf z)
    (hB : ∀ z ∈ S, Bf z ≤ B) :
    (μ.restrict S).map T ≤
      ENNReal.ofReal (Real.exp B) • ν.withDensity (fun x => ENNReal.ofReal (qu x)) := by
  refine map_restrict_le_of_density_distortion ν hS hTm hT' hinj hqu hμ (fun z hz => ?_)
  by_cases hq : qs z ≤ 0
  · exact hq.trans (mul_nonneg (hpos z hz).le (Real.exp_pos B).le)
  · rw [not_le] at hq
    have h1 := (Real.log_le_iff_le_exp (div_pos hq (hpos z hz))).1 ((hlog z hz).trans (hB z hz))
    rw [div_le_iff₀ (hpos z hz)] at h1
    linarith [mul_comm (qu (T z) * |(T' z).det|) (Real.exp B)]

end Abstract

section Channel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem eulerJacobian_det_pos (s τ : ℝ) (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ ι) :
    0 < (Posterior.eulerJacobian prior s τ z).det := by
  rw [Posterior.det_eulerJacobian]
  exact Posterior.det_one_add_smul_posSemidef_pos (Posterior.channelCovMat_posSemidef prior s z) _
    (by have := Real.one_le_exp hτ; linarith)

/-- **Nominal-law domination along the Euler map** (`lem:euler-density` and the change of
variables of `prop:exact-score`). If `μ ≤ q_s` (for instance `μ = q_s.restrict R`, the restricted
starting measure) and the Euler density distortion is at most `B` on the measurable set `S`
of starting points, then the image of `μ.restrict S` under `z ↦ Z^E(u)` is at most
`e^B q_u`, `u = s + τ`. No normalization of `μ.restrict S` is used. -/
theorem eulerMap_pushforward_le (hμ : MemLp id 2 prior) (s τ : ℝ) (hτ : 0 ≤ τ)
    {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S) {μ : Measure (EuclideanSpace ℝ ι)}
    (hμs : μ ≤ Channel.outputLaw prior s) {B : ℝ}
    (hB : ∀ z ∈ S, (Real.exp τ - 1) ^ 2 / 2 *
      (Matrix.trace (Posterior.channelCovMat prior s z) +
        Posterior.frobeniusSq (Posterior.channelCovMat prior s z)) ≤ B) :
    (μ.restrict S).map (Posterior.eulerMap prior s τ) ≤
      ENNReal.ofReal (Real.exp B) • Channel.outputLaw prior (s + τ) := by
  rw [Channel.outputLaw_eq_withDensity] at hμs ⊢
  refine map_restrict_le_of_density_distortion volume hS (T' := Posterior.eulerJacobian prior s τ)
    (Posterior.measurable_eulerMap prior hμ s τ)
    (fun z _ => (Posterior.hasFDerivAt_eulerMap prior hμ s τ z).hasFDerivWithinAt)
    ((Posterior.injective_eulerMap prior hμ s τ hτ).injOn)
    (fun x => (Channel.outputDensity_pos prior (s + τ) x).le) hμs (fun z hz => ?_)
  rw [abs_of_pos (eulerJacobian_det_pos prior s τ hτ z)]
  refine (Posterior.outputDensity_le_eulerMap prior s τ hτ z).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hB z hz)) (mul_pos
    (Channel.outputDensity_pos prior _ _) (eulerJacobian_det_pos prior s τ hτ z)).le

/-- **Nominal-law domination along a perturbed Euler map** (`lem:perturbed-euler-density` and
the change of variables of `prop:exact-score`), for a measurable perturbation `Δ` that is
differentiable within `S` with derivative `DΔ(z)` of Frobenius norm at most `1/2`, under the
injectivity hypothesis of the manuscript. The distortion bound `B` is the right-hand side of
`eq:query-density`. -/
theorem perturbedEulerMap_pushforward_le (hμ : MemLp id 2 prior) (s τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    {μ : Measure (EuclideanSpace ℝ ι)} (hμs : μ ≤ Channel.outputLaw prior s)
    {Δ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Δ' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔm : Measurable Δ) (hΔ : ∀ z ∈ S, HasFDerivWithinAt Δ (Δ' z) S z)
    (hD : ∀ z ∈ S, Posterior.clmFrobeniusSq (Δ' z) ≤ 1 / 4)
    (hinj : Set.InjOn (fun z => Posterior.eulerMap prior s τ z + Δ z) S) {B : ℝ}
    (hB : ∀ z ∈ S, ⟪z - Channel.posteriorMean prior s z, Δ z⟫ - Channel.operatorTrace (Δ' z) +
      4 * (τ ^ 2 * Matrix.trace (Posterior.channelCovMat prior s z) +
        τ ^ 2 * Posterior.frobeniusSq (Posterior.channelCovMat prior s z) + ‖Δ z‖ ^ 2 +
        Posterior.clmFrobeniusSq (Δ' z)) ≤ B) :
    (μ.restrict S).map (fun z => Posterior.eulerMap prior s τ z + Δ z) ≤
      ENNReal.ofReal (Real.exp B) • Channel.outputLaw prior (s + τ) := by
  rw [Channel.outputLaw_eq_withDensity] at hμs ⊢
  refine map_restrict_le_of_density_distortion volume hS
    (T' := fun z => Posterior.eulerJacobian prior s τ z + Δ' z)
    ((Posterior.measurable_eulerMap prior hμ s τ).add hΔm)
    (fun z hz => ((Posterior.hasFDerivAt_eulerMap prior hμ s τ z).hasFDerivWithinAt).add (hΔ z hz))
    hinj (fun x => (Channel.outputDensity_pos prior (s + τ) x).le) hμs (fun z hz => ?_)
  obtain ⟨hdet, h⟩ := Posterior.outputDensity_le_perturbedEulerPoint prior s τ hτ0 hτ1 z (Δ z)
    (Δ' z) (hD z hz)
  rw [Posterior.channelEulerPoint_eq_eulerMap_add] at h
  rw [abs_of_pos hdet]
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hB z hz)) (mul_pos
    (Channel.outputDensity_pos prior _ _) hdet).le


/-- The Euler nominal-law domination has exactly the form of the premise `hnom` of
`retained_anchor_query_domination`: the retained anchor query at the Euler point
`Z^E(u)` (displaced by a measurable `Δ₀`) is dominated by a multiple of `q_{u - log b}`. -/
theorem eulerMap_retained_anchor_query_domination (hμ : MemLp id 2 prior) (s τ : ℝ)
    (hτ : 0 ≤ τ) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    {μ : Measure (EuclideanSpace ℝ ι)} (hμs : μ ≤ Channel.outputLaw prior s) {B : ℝ}
    (hB : ∀ z ∈ S, (Real.exp τ - 1) ^ 2 / 2 *
      (Matrix.trace (Posterior.channelCovMat prior s z) +
        Posterior.frobeniusSq (Posterior.channelCovMat prior s z)) ≤ B)
    (a L c : ℝ) (ha : 0 < a) (hL : 0 < L) (hc : 0 < c)
    (Δ₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hΔ₀ : Measurable Δ₀)
    (hsmall : ∀ᵐ z ∂(μ.restrict S), ‖Δ₀ z‖ ^ 2 / a ≤ c / L) :
    (((μ.restrict S).prod (stdGaussian (EuclideanSpace ℝ ι))).restrict
        (anchorQueryRetention a Δ₀)).map
        (displacedAnchorQuery a (Posterior.eulerMap prior s τ) Δ₀) ≤
      ENNReal.ofReal (Real.exp B * Real.exp (1 + c / (2 * L))) •
        Channel.outputLaw prior (s + τ - Real.log (queryScale a)) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le (Channel.outputLaw prior s) hμs
  exact retained_anchor_query_domination (μ.restrict S) prior (s + τ) a L c (Real.exp B) ha hL hc
    (Real.exp_pos B).le (Posterior.eulerMap prior s τ) Δ₀
    (Posterior.measurable_eulerMap prior hμ s τ) hΔ₀ hsmall
    (eulerMap_pushforward_le prior hμ s τ hτ hS hμs hB)

end Channel

end SqrtDiffusion.Oracle
