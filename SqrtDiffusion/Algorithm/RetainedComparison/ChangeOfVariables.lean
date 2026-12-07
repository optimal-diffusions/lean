import SqrtDiffusion.Oracle.NominalLawDomination
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of variables for domination, variants for a good set (Track A1)

`Oracle.map_restrict_le_of_density_distortion` (`Oracle/NominalLawDomination.lean`) already states
the change-of-variables domination: for `T` measurable, injective on a measurable `S`,
differentiable within `S`, and `q_s(z) ≤ K q_u(T z) |det T'(z)|` on `S`, the image of `μ.restrict S`
under `T` is at most `K q_u ν`.  This file adds only the variants needed for the retained
comparison, in which the hypotheses hold on a *good set* and only `S` is known to be measurable:

* `retainedCmp_map_restrict_le_of_density_ineq`: global measurability of `T` is replaced by
  measurability of the restriction `T|_S` (a map that is only measurable on the good set), the
  determinant is assumed **positive on `S`** (so no absolute value), and the density inequality is
  `q_s ≤ K (q_u ∘ T) det T'` on `S`.
* `retainedCmp_map_restrict_le_of_density_ineq_good`: the hypotheses are given on a (not necessarily
  measurable) good set `G ⊇ S`, and the conclusion is for any measurable `S ⊆ G`.
* `retainedCmp_perturbedEulerMap_pushforward_le`: the channel statement
  `perturbedEulerMap_pushforward_le` for a perturbation `Δ` that is only measurable on `S`.

The conclusion is the unnormalized pushforward bound; no normalization of `μ.restrict S` is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.RetainedComparison

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A1.** Change of variables for density domination, for a map measurable only on `S`.
Let `S` be measurable, `T` injective on `S`, differentiable within `S` with derivative `T' z` of
positive determinant, with `S.domRestrict T` measurable.  If `μ ≤ q_s ν` and on `S`
`q_s z ≤ K · (q_u (T z) · det T'(z))`, then `(μ.restrict S).map T ≤ K q_u ν`. -/
theorem retainedCmp_map_restrict_le_of_density_ineq (ν : Measure E) [ν.IsAddHaarMeasure]
    {S : Set E} (hS : MeasurableSet S) {T : E → E} {T' : E → E →L[ℝ] E}
    (hTm : Measurable (S.domRestrict T)) (hT' : ∀ z ∈ S, HasFDerivWithinAt T (T' z) S z)
    (hinj : Set.InjOn T S) (hdet : ∀ z ∈ S, 0 < (T' z).det) {qs qu : E → ℝ}
    (hqu : ∀ x, 0 ≤ qu x) {μ : Measure E}
    (hμ : μ ≤ ν.withDensity (fun z => ENNReal.ofReal (qs z))) {K : ℝ}
    (hK : ∀ z ∈ S, qs z ≤ K * (qu (T z) * (T' z).det)) :
    (μ.restrict S).map T ≤
      ENNReal.ofReal K • ν.withDensity (fun x => ENNReal.ofReal (qu x)) := by
  have hae : AEMeasurable T (μ.restrict S) :=
    (aemeasurable_restrict_iff_comap_subtype hS).2 hTm.aemeasurable
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply_of_aemeasurable hae hA, Measure.restrict_apply' hS, Measure.smul_apply,
    withDensity_apply _ hA, smul_eq_mul]
  set s' : Set E := T ⁻¹' A ∩ S with hs'def
  have hs' : MeasurableSet s' := by
    have h1 : MeasurableSet ((Subtype.val : S → E) '' ((S.domRestrict T) ⁻¹' A)) :=
      MeasurableSet.subtype_image hS (hTm hA)
    convert h1 using 1
    ext z
    constructor
    · rintro ⟨hz1, hz2⟩
      exact ⟨⟨z, hz2⟩, hz1, rfl⟩
    · rintro ⟨⟨w, hw⟩, hw1, rfl⟩
      exact ⟨hw1, hw⟩
  have hsub : s' ⊆ S := Set.inter_subset_right
  have hpt : ∀ z ∈ s', ENNReal.ofReal (qs z) ≤
      ENNReal.ofReal K * (ENNReal.ofReal |(T' z).det| * ENNReal.ofReal (qu (T z))) := by
    intro z hz
    have hd := hdet z hz.2
    refine (ENNReal.ofReal_le_ofReal (hK z hz.2)).trans (le_of_eq ?_)
    rw [abs_of_pos hd, mul_comm K, ENNReal.ofReal_mul (mul_nonneg (hqu _) hd.le),
      ENNReal.ofReal_mul (hqu _)]
    ring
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

/-- **A1, good-set form.** The hypotheses (differentiability within `G`, injectivity on `G`,
positive determinant, density inequality, measurability of `G.domRestrict T`) hold on a good set `G`
that need not be measurable; the conclusion is for every measurable `S ⊆ G`. -/
theorem retainedCmp_map_restrict_le_of_density_ineq_good (ν : Measure E) [ν.IsAddHaarMeasure]
    {G S : Set E} (hSG : S ⊆ G) (hS : MeasurableSet S) {T : E → E} {T' : E → E →L[ℝ] E}
    (hTm : Measurable (S.domRestrict T)) (hT' : ∀ z ∈ G, HasFDerivWithinAt T (T' z) G z)
    (hinj : Set.InjOn T G) (hdet : ∀ z ∈ G, 0 < (T' z).det) {qs qu : E → ℝ}
    (hqu : ∀ x, 0 ≤ qu x) {μ : Measure E}
    (hμ : μ ≤ ν.withDensity (fun z => ENNReal.ofReal (qs z))) {K : ℝ}
    (hK : ∀ z ∈ G, qs z ≤ K * (qu (T z) * (T' z).det)) :
    (μ.restrict S).map T ≤
      ENNReal.ofReal K • ν.withDensity (fun x => ENNReal.ofReal (qu x)) :=
  retainedCmp_map_restrict_le_of_density_ineq ν hS hTm
    (fun z hz => (hT' z (hSG hz)).mono hSG) (hinj.mono hSG) (fun z hz => hdet z (hSG hz)) hqu hμ
    (fun z hz => hK z (hSG hz))

end Abstract


section Channel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Nominal-law domination along a perturbed Euler map**, for a perturbation `Δ` that is only
measurable on the measurable set `S` (`Oracle.perturbedEulerMap_pushforward_le` assumes global
measurability).  `Δ` is differentiable within `S` with derivative `Δ' z` of squared Frobenius norm at
most `1/4`, the perturbed Euler map is injective on `S`, and the distortion bound `B` is the
right-hand side of `eq:query-density` (`lem:perturbed-euler-density`).  The image of the restricted
unnormalized measure `μ.restrict S` is at most `e^B q_u`, `u = s + τ`. -/
theorem retainedCmp_perturbedEulerMap_pushforward_le (hμ : MemLp id 2 prior) (s τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    {μ : Measure (EuclideanSpace ℝ ι)} (hμs : μ ≤ Channel.outputLaw prior s)
    {Δ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Δ' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔm : Measurable (S.domRestrict Δ)) (hΔ : ∀ z ∈ S, HasFDerivWithinAt Δ (Δ' z) S z)
    (hD : ∀ z ∈ S, Posterior.clmFrobeniusSq (Δ' z) ≤ 1 / 4)
    (hinj : Set.InjOn (fun z => Posterior.eulerMap prior s τ z + Δ z) S) {B : ℝ}
    (hB : ∀ z ∈ S, ⟪z - Channel.posteriorMean prior s z, Δ z⟫ - Channel.operatorTrace (Δ' z) +
      4 * (τ ^ 2 * Matrix.trace (Posterior.channelCovMat prior s z) +
        τ ^ 2 * Posterior.frobeniusSq (Posterior.channelCovMat prior s z) + ‖Δ z‖ ^ 2 +
        Posterior.clmFrobeniusSq (Δ' z)) ≤ B) :
    (μ.restrict S).map (fun z => Posterior.eulerMap prior s τ z + Δ z) ≤
      ENNReal.ofReal (Real.exp B) • Channel.outputLaw prior (s + τ) := by
  rw [Channel.outputLaw_eq_withDensity] at hμs ⊢
  have hdet : ∀ z ∈ S, 0 < (Posterior.eulerJacobian prior s τ z + Δ' z).det := fun z hz =>
    (Posterior.outputDensity_le_perturbedEulerPoint prior s τ hτ0 hτ1 z (Δ z) (Δ' z)
      (hD z hz)).1
  refine retainedCmp_map_restrict_le_of_density_ineq volume hS
    (T := fun z => Posterior.eulerMap prior s τ z + Δ z)
    (T' := fun z => Posterior.eulerJacobian prior s τ z + Δ' z)
    (((Posterior.measurable_eulerMap prior hμ s τ).comp measurable_subtype_coe).add hΔm)
    (fun z hz => ((Posterior.hasFDerivAt_eulerMap prior hμ s τ z).hasFDerivWithinAt).add (hΔ z hz))
    hinj hdet (fun x => (Channel.outputDensity_pos prior (s + τ) x).le) hμs (fun z hz => ?_)
  obtain ⟨hdet', h⟩ := Posterior.outputDensity_le_perturbedEulerPoint prior s τ hτ0 hτ1 z (Δ z)
    (Δ' z) (hD z hz)
  rw [Posterior.channelEulerPoint_eq_eulerMap_add] at h
  refine h.trans ?_
  calc _ ≤ Channel.outputDensity prior (s + τ) (Posterior.eulerMap prior s τ z + Δ z) *
        (Posterior.eulerJacobian prior s τ z + Δ' z).det * Real.exp B :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hB z hz)) (mul_pos
          (Channel.outputDensity_pos prior _ _) hdet').le
    _ = _ := by ring

end Channel

end SqrtDiffusion.RetainedComparison
