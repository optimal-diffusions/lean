import SqrtDiffusion.Oracle.AnchorAccuracy
import SqrtDiffusion.Tests.FirstFailure

/-!
# Fixed-point fresh Gaussian assembly with a computed anchor

The first Gaussian draw determines the anchor. Only its admissible event is
retained before applying the later likelihood bound; its mass is not normalized.
The complement is explicitly counted in the unrestricted failure bound.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle
noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Joint measurability follows from the genuine weighted-integral mean formula. -/
lemma measurable_posteriorMean :
    Measurable (Function.uncurry (Channel.posteriorMean prior)) := by
  have hw : StronglyMeasurable (fun p : (ℝ × E) × E =>
      Channel.quadraticWeight (Real.exp p.1.1) p.1.2 p.2 • (Real.exp p.1.1 • p.2)) := by
    unfold Channel.quadraticWeight
    fun_prop
  have hi : Measurable (fun p : ℝ × E =>
      ∫ y, Channel.quadraticWeight (Real.exp p.1) p.2 y • (Real.exp p.1 • y) ∂prior) :=
    hw.integral_prod_right'.measurable
  have hm := (Channel.measurable_normalizer prior).inv.smul hi
  have he : Function.uncurry (Channel.posteriorMean prior) =
      fun p : ℝ × E => (Channel.normalizer prior p.1 p.2)⁻¹ •
        ∫ y, Channel.quadraticWeight (Real.exp p.1) p.2 y • (Real.exp p.1 • y) ∂prior :=
    funext (fun p => Channel.posteriorMean_eq_normalized_integral prior p.1 p.2)
  rw [he]
  exact hm

def likelihoodErrorScale (u a p c₁ R : ℝ) (x : E) : ℝ :=
  32 * (1 + 1 / c₁) * Real.sqrt (a * p) *
    (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) +
      Real.exp (-c₁ * R ^ 2 / 8))

lemma likelihoodErrorScale_pos (u a p c₁ R : ℝ) (x : E)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c₁) :
    0 < likelihoodErrorScale prior u a p c₁ R x := by
  unfold likelihoodErrorScale
  positivity

def anchorGoodSet (u R : ℝ) (x : E) (anchor : E → E) : Set E :=
  {g0 | ‖anchor g0 - Channel.posteriorMean prior u x‖ ≤ R}

lemma measurableSet_anchorGoodSet (u R : ℝ) (x : E) {anchor : E → E}
    (hanchor : Measurable anchor) : MeasurableSet (anchorGoodSet prior u R x anchor) :=
  measurableSet_le (hanchor.sub measurable_const).norm measurable_const

lemma measurable_randomEstimate_error (u a : ℝ) (x : E) {anchor : E → E}
    (hanchor : Measurable anchor) :
    Measurable (fun g : E × E => exactEstimateAtAnchor prior u a x (anchor g.1) g.2 -
      Channel.posteriorMean prior u x) := by
  have ha : Measurable (fun g : E × E => anchor g.1) := hanchor.comp measurable_fst
  have hq : Measurable (fun g : E × E =>
      (u + Real.log (queryScale a), estimateQuery a x (anchor g.1) g.2)) := by
    unfold estimateQuery
    fun_prop
  have hb : Measurable (fun _ : E × E => (queryScale a)⁻¹) := measurable_const
  exact (hb.smul ((measurable_posteriorMean prior).comp hq)).sub measurable_const

/-- Apply the later bound only on the actual pre-draw admissible anchor event. -/
lemma retained_randomAnchor_likelihood_tail (u a p c₁ K R κ : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c₁) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (hsmall : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c₁ ≤ R ^ 2) (hκ : 1 < κ)
    (x : E) (anchor : E → E) (hanchor : Measurable anchor)
    (hexp : Integrable (fun y => Real.exp (c₁ * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c₁ * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    (freshGaussianLaw (ι := ι)) {g | g.1 ∈ anchorGoodSet prior u R x anchor ∧
      κ * likelihoodErrorScale prior u a p c₁ R x <
        ‖exactEstimateAtAnchor prior u a x (anchor g.1) g.2 - Channel.posteriorMean prior u x‖} ≤
      ENNReal.ofReal κ ^ (-p) * (stdGaussian E) (anchorGoodSet prior u R x anchor) := by
  let bad : Set (E × E) := {g | κ * likelihoodErrorScale prior u a p c₁ R x <
    ‖exactEstimateAtAnchor prior u a x (anchor g.1) g.2 - Channel.posteriorMean prior u x‖}
  have hbad : MeasurableSet bad :=
    measurableSet_lt measurable_const (measurable_randomEstimate_error prior u a x hanchor).norm
  have h := Tests.measure_retainedFailure_le_const (stdGaussian E)
    (Kernel.const E (stdGaussian E)) (anchorGoodSet prior u R x anchor) bad
    (measurableSet_anchorGoodSet prior u R x hanchor) hbad (ENNReal.ofReal κ ^ (-p)) (by
      intro g0 hg0
      have hnorm := (exactEstimateAtAnchor_memLp_bound prior u a p c₁ K R ha hp hc hK1 hR
        hsmall hcut x (anchor g0) hg0 hexp hK).2
      exact real_order_norm_tail (stdGaussian E)
        (fun g1 => exactEstimateAtAnchor prior u a x (anchor g0) g1 - Channel.posteriorMean prior u x)
        p (likelihoodErrorScale prior u a p c₁ R x) κ (by linarith)
        (likelihoodErrorScale_pos prior u a p c₁ R x ha hp hc) (by linarith) hnorm)
  rw [Measure.compProd_const] at h
  convert h using 1
  congr 1
  ext g
  simp [Tests.retainedFailure, bad]

/-- The discarded anchor event remains visible in the unrestricted joint failure bound. -/
lemma randomAnchor_likelihood_tail (u a p c₁ K R κ : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c₁) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (hsmall : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c₁ ≤ R ^ 2) (hκ : 1 < κ)
    (x : E) (anchor : E → E) (hanchor : Measurable anchor)
    (hexp : Integrable (fun y => Real.exp (c₁ * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c₁ * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    (freshGaussianLaw (ι := ι)) {g | κ * likelihoodErrorScale prior u a p c₁ R x <
      ‖exactEstimateAtAnchor prior u a x (anchor g.1) g.2 - Channel.posteriorMean prior u x‖} ≤
      (stdGaussian E) (anchorGoodSet prior u R x anchor)ᶜ + ENNReal.ofReal κ ^ (-p) := by
  let Γ := anchorGoodSet prior u R x anchor
  let bad : Set (E × E) := {g | κ * likelihoodErrorScale prior u a p c₁ R x <
    ‖exactEstimateAtAnchor prior u a x (anchor g.1) g.2 - Channel.posteriorMean prior u x‖}
  have hs : bad ⊆ (Γᶜ ×ˢ Set.univ) ∪ {g : E × E | g.1 ∈ Γ ∧ g ∈ bad} := by
    intro g hg
    by_cases hgood : g.1 ∈ Γ
    · exact Or.inr ⟨hgood, hg⟩
    · exact Or.inl ⟨hgood, Set.mem_univ _⟩
  have hret := retained_randomAnchor_likelihood_tail prior u a p c₁ K R κ
    ha hp hc hK1 hR hsmall hcut hκ x anchor hanchor hexp hK
  have hmass : (stdGaussian E) Γ ≤ 1 := by
    simpa using (measure_mono (Set.subset_univ Γ) : (stdGaussian E) Γ ≤ (stdGaussian E) Set.univ)
  calc
    _ ≤ (freshGaussianLaw (ι := ι)) ((Γᶜ ×ˢ Set.univ) ∪ {g : E × E | g.1 ∈ Γ ∧ g ∈ bad}) :=
      measure_mono hs
    _ ≤ (freshGaussianLaw (ι := ι)) (Γᶜ ×ˢ Set.univ) +
        (freshGaussianLaw (ι := ι)) {g : E × E | g.1 ∈ Γ ∧ g ∈ bad} := measure_union_le _ _
    _ ≤ (stdGaussian E) Γᶜ + ENNReal.ofReal κ ^ (-p) * (stdGaussian E) Γ := by
      simpa only [Γ, bad, Set.mem_ofPred_eq, freshGaussianLaw, Measure.prod_prod, measure_univ, mul_one] using
        add_le_add (le_refl ((freshGaussianLaw (ι := ι)) (Γᶜ ×ˢ Set.univ))) hret
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      calc
        _ ≤ ENNReal.ofReal κ ^ (-p) * 1 := by gcongr
        _ = _ := mul_one _

/-- The actual approximate field supplies a measurable computed anchor. -/
lemma measurable_anchorEstimate_fixed {field : ℝ → E → E}
    (hfield : Measurable (Function.uncurry field)) (u a : ℝ) (x : E) :
    Measurable (anchorEstimate field u a x) :=
  (measurable_anchorEstimate hfield).comp
    (show Measurable (fun g : E => ((u, a), (x, g, (0 : E)))) from by fun_prop)

/-- Exact-score likelihood error at the query determined by the actual computed field. -/
lemma computedAnchor_likelihood_tail (u a p c₁ K R κ : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c₁) (hK1 : 1 ≤ K) (hR : 0 ≤ R)
    (hsmall : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c₁ ≤ R ^ 2) (hκ : 1 < κ)
    (x : E) (field : ℝ → E → E) (hfield : Measurable (Function.uncurry field))
    (hexp : Integrable (fun y => Real.exp (c₁ * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c₁ * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    (freshGaussianLaw (ι := ι)) {g | κ * likelihoodErrorScale prior u a p c₁ R x <
      ‖exactEstimateAtAnchor prior u a x (anchorEstimate field u a x g.1) g.2 -
        Channel.posteriorMean prior u x‖} ≤
      (stdGaussian E) (anchorGoodSet prior u R x (anchorEstimate field u a x))ᶜ +
        ENNReal.ofReal κ ^ (-p) :=
  randomAnchor_likelihood_tail prior u a p c₁ K R κ ha hp hc hK1 hR hsmall hcut hκ x
    (anchorEstimate field u a x) (measurable_anchorEstimate_fixed hfield u a x) hexp hK

end
end SqrtDiffusion.Oracle
