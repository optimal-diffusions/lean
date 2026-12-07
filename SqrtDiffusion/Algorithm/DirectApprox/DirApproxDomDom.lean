import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomGood
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropFailure
import SqrtDiffusion.Oracle.EstimateQueryDomination
import SqrtDiffusion.Oracle.NominalLawDomination

/-!
# Domination of the restricted query law by `C_dom q_u` (gap D)

Manuscript: `lem:propagation` (d) and `eq:query-domination`: the restricted query measure of the next score
evaluation at time `u` is at most `C_dom q_u`, for `μ_u^res` the image, under the query map, of the history
measure restricted to the retained histories.

The chain assembled here, in the form consumed by `dirProp_firstScoreFailure_le`
(`restrictedQueryLaw μ (retained t) (query t) ≤ C • ν t`):

1. `dirDom_map_restrict_le`: **the certified set carries the retained histories.**  If the retained set
   `R ⊆ H` of the stage lies in `zOf ⁻¹' S` (every retained history starts at a point of the measurable set `S`
   of starting points carrying `RhoGood`) and `μ_H.map zOf ≤ μ_s`, then for every exact-score nominal map `T`
   (it reads the starting point only) `(μ_H.restrict R).map (T ∘ zOf) ≤ (μ_s.restrict S).map T`.
2. The exact-score nominal domination `(μ_s.restrict S).map T ≤ C_0 q_u`
   (`rhoJ_comparison_domination_schedule_of_goodG`): at the Euler point, at the auxiliary points, and at the real
   values of the candidate (the nodes of the next round).
3. `Oracle.retained_anchor_query_domination` / `retained_estimate_pair_domination` with the history measure
   `μ_H.restrict R`, the fresh Gaussian draw `g`, and the **displacement hypothesis** `‖Δ‖²/a ≤ c/L` on `R`
   (`Δ` = computed nominal point minus its exact counterpart, bounded by `DirApproxDomLip.lean`).
   The retention event (`anchorQueryRetention`, `estimateQueryRetention`: the density ratio bound of the
   Gaussian perturbation) is part of the retained set (`𝒢_u` of the manuscript); its exceptional probability is
   `Oracle.anchor_query_exception_mass`.

The history space `H` is abstract: the program's flat draws are instantiated as the pair `(history, own draw)` through
`dirApproxSlot_measurePreserving_histFresh` (not done here).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior

section Pushforward

variable {H E' F : Type*} [MeasurableSpace H] [MeasurableSpace E'] [MeasurableSpace F]

/-- **The retained histories start in the certified set.**  If `R ⊆ zOf ⁻¹' S` and `μ_H.map zOf ≤ μ_z`, the image of
the retained history measure under a nominal map `T ∘ zOf` is at most the image of `μ_z.restrict S` under `T`. -/
theorem dirDom_map_restrict_le (μH : Measure H) (zOf : H → E') (hz : Measurable zOf) (μz : Measure E')
    (hμ : μH.map zOf ≤ μz) {S : Set E'} (hS : MeasurableSet S) {R : Set H} (hR : R ⊆ zOf ⁻¹' S)
    {T : E' → F} (hT : Measurable T) :
    (μH.restrict R).map (T ∘ zOf) ≤ (μz.restrict S).map T := by
  refine Measure.le_iff.2 fun B hB => ?_
  have hTz : Measurable (T ∘ zOf) := hT.comp hz
  have hTB : MeasurableSet (T ⁻¹' B) := hT hB
  rw [Measure.map_apply hTz hB, Measure.restrict_apply (hTz hB), Measure.map_apply hT hB,
    Measure.restrict_apply hTB]
  have h1 : (T ∘ zOf) ⁻¹' B ∩ R ⊆ zOf ⁻¹' (T ⁻¹' B ∩ S) := by
    intro x hx
    exact ⟨hx.1, hR hx.2⟩
  calc μH ((T ∘ zOf) ⁻¹' B ∩ R) ≤ μH (zOf ⁻¹' (T ⁻¹' B ∩ S)) := measure_mono h1
    _ = (μH.map zOf) (T ⁻¹' B ∩ S) := (Measure.map_apply hz (hTB.inter hS)).symm
    _ ≤ μz (T ⁻¹' B ∩ S) := Measure.le_iff'.1 hμ _

end Pushforward

section Query

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- The restricted Gaussian query law of a retained stage, as a measure on `H × E`:
`(μ_H ⊗ γ)` restricted to `R × univ` and to the Gaussian retention event. -/
theorem dirDom_prod_restrict_eq (μH : Measure H) [SFinite μH] {R : Set H} (hR : MeasurableSet R) (A : Set (H × E))
    (hA : MeasurableSet A) :
    ((μH.restrict R).prod γ).restrict A = (μH.prod γ).restrict (A ∩ R ×ˢ univ) := by
  have h1 : (μH.restrict R).prod γ = (μH.prod γ).restrict (R ×ˢ univ) := by
    have := Measure.prod_restrict (μ := μH) (ν := γ) R univ
    rwa [Measure.restrict_univ] at this
  rw [h1, Measure.restrict_restrict hA]

/-- **Domination of the anchor query** (the evaluation at `x^{anc}`), in the form of
`dirProp_firstScoreFailure_le`.  `T` is an exact-score nominal map (reading the starting point only) with
`(μ_z.restrict S).map T ≤ C_0 q_u`; `Δ` is the displacement of the computed nominal point from `T (zOf h)`. -/
theorem dirDom_anchor_domination (μH : Measure H) [IsFiniteMeasure μH]
    (prior : Measure E) [IsProbabilityMeasure prior] (u a L c C0 : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hc : 0 < c) (hC0 : 0 ≤ C0)
    (zOf : H → E) (hz : Measurable zOf) (μz : Measure E) (hμ : μH.map zOf ≤ μz)
    {S : Set E} (hS : MeasurableSet S) {R : Set H} (hRm : MeasurableSet R) (hR : R ⊆ zOf ⁻¹' S)
    {T : E → E} (hT : Measurable T)
    (hnom : (μz.restrict S).map T ≤ ENNReal.ofReal C0 • Channel.outputLaw prior u)
    (Δ : H → E) (hΔ : Measurable Δ) (hsmall : ∀ x ∈ R, ‖Δ x‖ ^ 2 / a ≤ c / L) :
    Oracle.restrictedQueryLaw (μH.prod γ)
        (Oracle.anchorQueryRetention a Δ ∩ R ×ˢ univ) (Oracle.displacedAnchorQuery a (T ∘ zOf) Δ) ≤
      ENNReal.ofReal (C0 * Real.exp (1 + c / (2 * L))) •
        Channel.outputLaw prior (u - Real.log (Oracle.queryScale a)) := by
  have hae : ∀ᵐ x ∂(μH.restrict R), ‖Δ x‖ ^ 2 / a ≤ c / L :=
    (ae_restrict_iff' hRm).mpr (Filter.Eventually.of_forall hsmall)
  have hnom' : (μH.restrict R).map (T ∘ zOf) ≤ ENNReal.ofReal C0 • Channel.outputLaw prior u :=
    (dirDom_map_restrict_le μH zOf hz μz hμ hS hR hT).trans hnom
  have key := Oracle.retained_anchor_query_domination (μH.restrict R) prior u a L c C0 ha hL hc hC0
    (T ∘ zOf) Δ (hT.comp hz) hΔ hae hnom'
  unfold Oracle.restrictedQueryLaw
  rw [← dirDom_prod_restrict_eq μH hRm _ (Oracle.measurableSet_anchorQueryRetention a Δ hΔ)]
  exact key

/-- **Domination of the evaluation at `x^{est}`** (the second evaluation at a nominal point; the anchor
estimate `β` is part of the history).  The conclusion is the marginal of the joint domination of the pair
`(nominal point, query point)` of `lem:gaussian-query`(b). -/
theorem dirDom_estimate_domination (μH : Measure H) [IsFiniteMeasure μH]
    (prior : Measure E) [IsProbabilityMeasure prior] (u a L c C0 traceBudget : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hc : 0 < c) (hC0 : 0 ≤ C0) (hT0 : 0 ≤ traceBudget)
    (zOf : H → E) (hz : Measurable zOf) (μz : Measure E) (hμ : μH.map zOf ≤ μz)
    {S : Set E} (hS : MeasurableSet S) {R : Set H} (hRm : MeasurableSet R) (hR : R ⊆ zOf ⁻¹' S)
    {T : E → E} (hT : Measurable T)
    (hnom : (μz.restrict S).map T ≤ ENNReal.ofReal C0 • Channel.outputLaw prior u)
    (Δ β : H → E) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hsmall : ∀ x ∈ R, ‖Oracle.estimateHistoryShift prior u a (T ∘ zOf) Δ β x‖ ^ 2 ≤ c / L)
    (htrace : ∀ x ∈ R, a * Matrix.trace (channelCovarianceMatrix prior u (T (zOf x))) ≤ traceBudget) :
    Oracle.restrictedQueryLaw (μH.prod γ)
        (Oracle.estimateQueryRetention prior u a (T ∘ zOf) Δ β ∩ R ×ˢ univ)
        (Oracle.displacedEstimateQuery a (T ∘ zOf) Δ β) ≤
      ENNReal.ofReal (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) •
        Channel.outputLaw prior (u + Real.log (Oracle.queryScale a)) := by
  have hae1 : ∀ᵐ x ∂(μH.restrict R),
      ‖Oracle.estimateHistoryShift prior u a (T ∘ zOf) Δ β x‖ ^ 2 ≤ c / L :=
    (ae_restrict_iff' hRm).mpr (Filter.Eventually.of_forall hsmall)
  have hae2 : ∀ᵐ x ∂(μH.restrict R),
      a * Matrix.trace (channelCovarianceMatrix prior u ((T ∘ zOf) x)) ≤ traceBudget :=
    (ae_restrict_iff' hRm).mpr (Filter.Eventually.of_forall htrace)
  have hnom' : (μH.restrict R).map (T ∘ zOf) ≤ ENNReal.ofReal C0 • Channel.outputLaw prior u :=
    (dirDom_map_restrict_le μH zOf hz μz hμ hS hR hT).trans hnom
  have key := Oracle.retained_estimate_pair_domination (μH.restrict R) prior u a L c C0 traceBudget ha hL hc
    hC0 hT0 (T ∘ zOf) Δ β (hT.comp hz) hΔ hβ hae1 hae2 hnom'
  have hm := Measure.map_mono key (measurable_snd (α := E) (β := E))
  rw [Measure.map_map measurable_snd (Oracle.measurable_displacedEstimatePair a (T ∘ zOf) Δ β
    (hT.comp hz) hΔ hβ), Measure.map_smul _ measurable_snd.aemeasurable, Oracle.localizationCoupling_second_marginal prior u a ha] at hm
  unfold Oracle.restrictedQueryLaw
  rw [← dirDom_prod_restrict_eq μH hRm _
    (Oracle.measurableSet_estimateQueryRetention prior u a (T ∘ zOf) Δ β (hT.comp hz) hΔ hβ)]
  exact hm

end Query

end SqrtDiffusion.Algorithm.DirectApprox
