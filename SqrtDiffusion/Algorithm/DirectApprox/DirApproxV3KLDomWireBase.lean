import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGood
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomStage
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxR0Node

/-!
# Wiring the domination of the query law into the v3 KL assembly: the engine

`docs/implementation/T5-v3-dom-wire.md`.  Generic (program-free) statements about a history space `Ω` that splits, under a measure-preserving
map `pair : Ω → H × E`, into a pre-draw history `H` and the fresh Gaussian draw of the evaluation.

* `restrictedQueryLaw_le_of_pair`: the restricted query law of `Ω` is at most the restricted query law of the pair space, for a retained set
  inside the preimage of a measurable set of pairs;
* `dirKL_estimate_evalDomination`: `lem:gaussian-query` and the nominal-law domination give `restrictedQueryLaw M Rq query ≤ C q_{u + log b}` for the
  query `x^est = estimateQuery a (x̄ + Δ) β g` of a retained evaluation (the retained set lies over a measurable set `R_h` of histories carrying
  the three margins, and over the Gaussian retention event `⟨g, ζ⟩ ≤ 1`);
* `dirKL_ownException_mass`: the mass of `{‖ζ‖² ≤ c/L ∧ ⟨g, ζ⟩ > 1}` is at most `μ_H(univ) e^{-L/(2c)}` (`Oracle.gaussian_translation_exception_bound`
  pointwise in the history: no almost sure smallness is needed because the smallness is part of the event).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior
universe u

section Engine

variable {ι : Type u} [Fintype ι] {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- **Reduction to the pair space**: a retained set inside the preimage of a measurable set `B` of pairs, and a query that factors through the pair,
have a restricted query law at most the restricted query law of `B` under the product measure. -/
theorem restrictedQueryLaw_le_of_pair (M : Measure Ω) (νH : Measure H) (pair : Ω → H × E)
    (hmp : MeasurePreserving pair M (νH.prod γ)) (Rq : Set Ω) (B : Set (H × E)) (hB : MeasurableSet B)
    (hR : Rq ⊆ pair ⁻¹' B) (query' : H × E → E) (hq' : Measurable query') (query : Ω → E)
    (hquery : ∀ q, query q = query' (pair q)) :
    Oracle.restrictedQueryLaw M Rq query ≤ Oracle.restrictedQueryLaw (νH.prod γ) B query' := by
  unfold Oracle.restrictedQueryLaw
  have hq : query = query' ∘ pair := funext hquery
  rw [hq, ← Measure.map_map hq' hmp.measurable]
  refine Measure.map_mono ?_ hq'
  calc (M.restrict Rq).map pair ≤ (M.restrict (pair ⁻¹' B)).map pair :=
        Measure.map_mono (Measure.restrict_mono hR le_rfl) hmp.measurable
    _ = (M.map pair).restrict B := (Measure.restrict_map hmp.measurable hB).symm
    _ = (νH.prod γ).restrict B := by rw [hmp.map_eq]

/-- **Domination of the evaluation at a perturbed nominal point** (`lem:gaussian-query`, assembled with the nominal-law domination `hnom`).

`pair : Ω → H × E` splits `Ω` into the pre-draw history and the fresh Gaussian of the evaluation; `x̂ = x̄ + Δ` is the computed nominal point,
`x̄ = T (zOf x)` its exact-score counterpart (`hnom`: `(μ_z.restrict S).map T ≤ C₀ q_u`), `β` the anchor.  The retained set `Rq` lies over a measurable set
`R_h` of histories on which the likelihood shift is small (`‖ζ‖² ≤ c/L`) and the trace is bounded, and over the Gaussian retention event. -/
theorem dirKL_estimate_evalDomination
    (prior : Measure E) [IsProbabilityMeasure prior] (μH : Measure H) [IsFiniteMeasure μH]
    (M : Measure Ω) (pair : Ω → H × E) (hmp : MeasurePreserving pair M (μH.prod γ))
    (u a L c C0 traceBudget : ℝ) (ha : 0 < a) (hL : 0 < L) (hc : 0 < c) (hC0 : 0 ≤ C0) (hT0 : 0 ≤ traceBudget)
    (zOf : H → E) (hz : Measurable zOf) (μz : Measure E) (hμ : μH.map zOf ≤ μz)
    {S : Set E} (hS : MeasurableSet S) {T : E → E} (hT : Measurable T)
    (hnom : (μz.restrict S).map T ≤ ENNReal.ofReal C0 • Channel.outputLaw prior u)
    (Δ β : H → E) (hΔ : Measurable Δ) (hβ : Measurable β)
    (Rh : Set H) (hRm : MeasurableSet Rh) (hRS : Rh ⊆ zOf ⁻¹' S)
    (hsmall : ∀ x ∈ Rh, ‖Oracle.estimateHistoryShift prior u a (T ∘ zOf) Δ β x‖ ^ 2 ≤ c / L)
    (htrace : ∀ x ∈ Rh, a * Matrix.trace (channelCovarianceMatrix prior u (T (zOf x))) ≤ traceBudget)
    (Rq : Set Ω)
    (hRq : ∀ q ∈ Rq, (pair q).1 ∈ Rh ∧ pair q ∈ Oracle.estimateQueryRetention prior u a (T ∘ zOf) Δ β)
    (query : Ω → E) (hquery : ∀ q, query q = Oracle.displacedEstimateQuery a (T ∘ zOf) Δ β (pair q)) :
    Oracle.restrictedQueryLaw M Rq query ≤
      ENNReal.ofReal (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) •
        Channel.outputLaw prior (u + Real.log (Oracle.queryScale a)) := by
  have hTz : Measurable (T ∘ zOf) := hT.comp hz
  have hBm : MeasurableSet (Oracle.estimateQueryRetention prior u a (T ∘ zOf) Δ β ∩ Rh ×ˢ univ) :=
    (Oracle.measurableSet_estimateQueryRetention prior u a (T ∘ zOf) Δ β hTz hΔ hβ).inter
      (hRm.prod MeasurableSet.univ)
  refine (restrictedQueryLaw_le_of_pair M μH pair hmp Rq _ hBm ?_
    (Oracle.displacedEstimateQuery a (T ∘ zOf) Δ β)
    (Oracle.measurable_displacedEstimateQuery a (T ∘ zOf) Δ β hTz hΔ hβ) query hquery).trans ?_
  · intro q hq
    exact ⟨(hRq q hq).2, (hRq q hq).1, mem_univ _⟩
  · exact dirDom_estimate_domination μH prior u a L c C0 traceBudget ha hL hc hC0 hT0 zOf hz μz hμ hS hRm hRS hT hnom
      Δ β hΔ hβ hsmall htrace

/-- **The exceptional event of the own draw**: `{‖ζ‖² ≤ c/L ∧ 1 < ⟨g, ζ⟩}` has mass at most `μ_H(univ) e^{-L/(2c)}`. -/
theorem dirKL_ownException_mass (μH : Measure H) [IsFiniteMeasure μH] (M : Measure Ω) (pair : Ω → H × E)
    (hmp : MeasurePreserving pair M (μH.prod γ)) (ζ : H → E) (hζ : Measurable ζ) (L c : ℝ) (hL : 0 < L)
    (hc : 0 < c) :
    M {q | ‖ζ (pair q).1‖ ^ 2 ≤ c / L ∧ 1 < ⟪(pair q).2, ζ (pair q).1⟫} ≤
      μH univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
  have hA : MeasurableSet {p : H × E | ‖ζ p.1‖ ^ 2 ≤ c / L ∧ 1 < ⟪p.2, ζ p.1⟫} := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_le (f := fun p : H × E => ‖ζ p.1‖ ^ 2) (g := fun _ => c / L)
        ((hζ.comp measurable_fst).norm.pow_const 2) measurable_const
    · exact measurableSet_lt (f := fun _ : H × E => (1 : ℝ)) (g := fun p : H × E => ⟪p.2, ζ p.1⟫) measurable_const
        ((continuous_inner : Continuous fun p : E × E => ⟪p.1, p.2⟫).measurable.comp (measurable_snd.prodMk (hζ.comp measurable_fst)))
  have hpre : {q | ‖ζ (pair q).1‖ ^ 2 ≤ c / L ∧ 1 < ⟪(pair q).2, ζ (pair q).1⟫} =
      pair ⁻¹' {p : H × E | ‖ζ p.1‖ ^ 2 ≤ c / L ∧ 1 < ⟪p.2, ζ p.1⟫} := rfl
  rw [hpre, ← Measure.map_apply hmp.measurable hA, hmp.map_eq, Measure.prod_apply hA]
  calc ∫⁻ x, γ (Prod.mk x ⁻¹' {p : H × E | ‖ζ p.1‖ ^ 2 ≤ c / L ∧ 1 < ⟪p.2, ζ p.1⟫}) ∂μH
      ≤ ∫⁻ _ : H, ENNReal.ofReal (Real.exp (-L / (2 * c))) ∂μH := by
        refine lintegral_mono fun x => ?_
        by_cases hx : ‖ζ x‖ ^ 2 ≤ c / L
        · refine le_trans (measure_mono ?_) (Oracle.gaussian_translation_exception_bound (ζ x) L c hL hc hx)
          intro g hg
          exact hg.2
        · have : Prod.mk x ⁻¹' {p : H × E | ‖ζ p.1‖ ^ 2 ≤ c / L ∧ 1 < ⟪p.2, ζ p.1⟫} = ∅ := by
            ext g
            simp only [mem_preimage, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            exact fun h' => absurd h' hx
          rw [this, measure_empty]
          exact zero_le
    _ = μH univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
        rw [lintegral_const]; exact mul_comm _ _

end Engine

end SqrtDiffusion.Algorithm.DirectApprox
