import SqrtDiffusion.Predictor.NovemberCausalFullHorizon
import SqrtDiffusion.Predictor.NovemberCausalTapeBounds
import SqrtDiffusion.Algorithm.NovemberGridNominalPredictorBudget

/-! The literal square-mesh predictor's bad tape mass under the nominal retained
product. The deterministic cache already costs only the integrated score MSE,
and every exact reference-point law comes from the actual noiseless channel
flow. The analytic inputs are only the three preceding-success estimates:
likelihood displacement, posterior trace, and localization moments. -/

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Oracle
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γstd" => stdGaussian E

/-- A row's fresh tape. It contains precisely one independent Gaussian per
paid interior node, not a new draw for the cache or terminal mesh point. -/
def predictorTapeLaw (m J : ℕ) : Measure (Fin (fullHorizonPaidCount m J) → E) :=
  Measure.pi (fun _ : Fin (fullHorizonPaidCount m J) => γstd)

instance predictorTapeLaw_probability (m J : ℕ) :
    IsProbabilityMeasure (predictorTapeLaw (ι := ι) m J) := by
  unfold predictorTapeLaw
  infer_instance

/-- Single-site data, with the actual learned cache read at the initial
physical clock and at the incoming state. The caller passes the normalized
learned field here, not a supplied estimate of its error. -/
def learnedTapeData (s h η c : ℝ) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (learned : ℝ × E → E) : FixedPredictorData E E r :=
  fullHorizonData (J := J) s h η c hm hr id (fun z => learned (s,z)) (fun t z => learned (t,z))

/-- The exact deterministic reference for each paid interior node. -/
def learnedTapeReference
    (prior : Measure E) [IsProbabilityMeasure prior] {D s h η c : ℝ}
    (hD : 0 ≤ D) (hMoment : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hh : 0 < h) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (learned : ℝ × E → E) (i : Fin (fullHorizonPaidCount m J)) : E → E :=
  fun z => exactFlow prior hD hMoment (le_add_of_nonneg_right hh.le) z
    ⟨(learnedTapeData (J := J) s h η c hm hr learned).level i.val,
      fullHorizon_paid_time_mem hh hm hr id (fun z => learned (s,z)) (fun t z => learned (t,z)) i⟩

/-- The good tape is an explicitly measurable event, with no correctness
test run by the algorithm. -/
theorem measurableSet_learnedTapeBad
    (prior : Measure E) [IsProbabilityMeasure prior] (learned : ℝ × E → E)
    (hLearned : Measurable learned) {s h η c : ℝ}
    {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) :
    MeasurableSet ((learnedTapeData (J := J) s h η c hm hr learned).badRun
      prior cacheCut locCut scoreCut (fullHorizonPaidCount m J)) := by
  let d := learnedTapeData (J := J) s h η c hm hr learned
  have hc : Measurable d.cache := hLearned.comp (measurable_const.prodMk measurable_id)
  have hq (t : ℝ) : Measurable (d.learned t) :=
    hLearned.comp (measurable_const.prodMk measurable_id)
  have hs := d.measurableSet_cacheStart prior measurable_id hc cacheCut
  let F := fun i : Fin (fullHorizonPaidCount m J) => d.bad prior locCut scoreCut i.val
  change MeasurableSet (Prod.fst ⁻¹' (d.cacheStart prior cacheCut)ᶜ ∪
    (Prod.fst ⁻¹' d.cacheStart prior cacheCut ∩ ⋃ i : Fin (fullHorizonPaidCount m J), tapeFailure F i.val))
  apply (hs.compl.preimage measurable_fst).union
  apply (hs.preimage measurable_fst).inter
  apply MeasurableSet.iUnion
  intro i
  have hi := i.isLt
  unfold tapeFailure
  simp only [dite_eq_left hi]
  exact (d.measurableSet_bad prior measurable_id hc hq locCut scoreCut i.val).preimage
    (measurePreserving_tapeNode (Measure.dirac (0:E)) γstd i).measurable

set_option maxHeartbeats 1600000 in
/-- Exact nominal retained-product estimate at the manuscript cache and
the actual paid Gaussian nodal points. Unlike a per-visit error assumption,
both the cache and nodal costs use their actual deterministic-time MSE. -/
theorem learnedTapeBad_measure_le_actual_MSE
    (prior : Measure E) [IsProbabilityMeasure prior] (learned : ℝ × E → E)
    (hLearned : Measurable learned) {D s h η c : ℝ}
    (hD : 0 ≤ D) (hMoment : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hh : 0 < h) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (retained : Set E) (cacheCut p c₁ K R κ B L c₀ T : ℝ) (hCache : 0 < cacheCut)
    (ha : 0 < c*η*h) (hp : 2 ≤ p) (hc₁ : 0 < c₁) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hsmall : (c*η*h)*p*R^2 ≤ 1/4) (hcut : 8*K/c₁ ≤ R^2) (hκ : 1 < κ)
    (hL : 0 < L) (hcs : 0 < c₀) (hT : 0 ≤ T)
    (scoreCut : ℝ≥0∞) (hc0 : scoreCut ≠ 0) (hcTop : scoreCut ≠ ∞) :
    let M := (Channel.outputLaw prior s).restrict retained
    let d := learnedTapeData (J := J) s h η c hm hr learned
    let ref := learnedTapeReference prior (s := s) (η := η) (c := c) (J := J) hD hMoment hh hm hr learned
    let N := fullHorizonPaidCount m J
    let pre := fun i : Fin N => d.prefixLaw prior M cacheCut (κ*B) scoreCut i
    (∀ i : Fin N, ∀ᵐ x ∂pre i,
      ‖estimateHistoryShift prior (d.level i.val) d.tilt (ref i ∘ Prod.fst)
        (fun x => d.pos i.val x - ref i x.1) (d.anchor i.val) x‖^2 ≤ c₀/L) →
    (∀ i : Fin N, ∀ᵐ x ∂pre i,
      d.tilt * Matrix.trace (Posterior.channelCovarianceMatrix prior (d.level i.val) (ref i x.1)) ≤ T) →
    (∀ i : Fin N, ∀ᵐ x ∂pre i,
      ‖d.anchor i.val x - Channel.posteriorMean prior (d.level i.val) (d.pos i.val x)‖ ≤ R ∧
      Integrable (fun y => Real.exp (c₁*‖Channel.posteriorFluctuation prior (d.level i.val)
        (d.pos i.val x) y‖^2)) (Channel.posterior prior (d.level i.val) (d.pos i.val x)) ∧
      (∫ y, Real.exp (c₁*‖Channel.posteriorFluctuation prior (d.level i.val) (d.pos i.val x) y‖^2)
        ∂Channel.posterior prior (d.level i.val) (d.pos i.val x)) ≤ Real.exp K ∧
      likelihoodErrorScale prior (d.level i.val) d.tilt p c₁ R (d.pos i.val x) ≤ B) →
    (M.prod (predictorTapeLaw m J)) (d.badRun prior cacheCut (κ*B) scoreCut N) ≤
      ((∫⁻ z, learnedErrorSq prior learned s z ∂Channel.outputLaw prior s) /
        ENNReal.ofReal (cacheCut^2)) +
      ∑ i : Fin N, (ENNReal.ofReal κ ^ (-p) + ENNReal.ofReal (Real.exp (-L/(2*c₀))) +
        ENNReal.ofReal (Real.exp (1+c₀/(2*L)+T/2)) *
          ((∫⁻ z, learnedErrorSq prior learned (d.queriedLevel i.val) z
            ∂Channel.outputLaw prior (d.queriedLevel i.val))/scoreCut)) := by
  dsimp only
  intro hshift htrace hLoc
  let M := (Channel.outputLaw prior s).restrict retained
  let d := learnedTapeData (J := J) s h η c hm hr learned
  let N := fullHorizonPaidCount m J
  let ref := learnedTapeReference prior (s := s) (η := η) (c := c) (J := J) hD hMoment hh hm hr learned
  let ζ := fun i : Fin N => ∫⁻ z, learnedErrorSq prior learned (d.queriedLevel i.val) z
      ∂Channel.outputLaw prior (d.queriedLevel i.val)
  have hcacheMeas : Measurable d.cache := hLearned.comp (measurable_const.prodMk measurable_id)
  have hlearnMeas (u : ℝ) : Measurable (d.learned u) :=
    hLearned.comp (measurable_const.prodMk measurable_id)
  have href (i : Fin N) : Measurable (ref i) := measurable_exactFlow_eval prior hD hMoment _ _
  have hrefLaw (i : Fin N) : M.map (ref i) ≤ Channel.outputLaw prior (d.level i.val) := by
    have tM := Measure.map_mono (μ := M) (ν := Channel.outputLaw prior s) Measure.restrict_le_self (href i)
    exact tM.trans_eq (exactFlow_eval_law prior hD hMoment _ _)
  have hRen : M univ ≤ 1 := by
    exact (Measure.restrict_le_self (μ := Channel.outputLaw prior s) (s := retained) univ).trans_eq
      measure_univ
  have hBad := d.badRun_measure_le prior M N measurable_id hcacheMeas hlearnMeas
    p c₁ K R κ B L c₀ T cacheCut ha hp hc₁ hK hR hsmall hcut hκ hL hcs hT
    scoreCut hc0 hcTop ζ ref href hrefLaw hshift htrace hLoc (fun i => le_rfl)
  have hcacheBs : M (d.cacheStart prior cacheCut)ᶜ ≤
      ((∫⁻ z, learnedErrorSq prior learned s z ∂Channel.outputLaw prior s) /
        ENNReal.ofReal (cacheCut^2)) := by
    have hsub : (d.cacheStart prior cacheCut)ᶜ ⊆
        {z | ENNReal.ofReal (cacheCut^2) ≤ learnedErrorSq prior learned s z} := by
      intro x hx
      change ¬ ‖learned (s,x)-Channel.posteriorMean prior s x‖ ≤ cacheCut at hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hCache.le (lt_of_not_ge hx).le 2)
    refine (measure_mono hsub).trans ?_
    refine (Measure.restrict_le_self (μ := Channel.outputLaw prior s) (s := retained) _).trans ?_
    exact meas_ge_le_lintegral_div (μ := Channel.outputLaw prior s)
      (measurable_learnedErrorSq prior learned hLearned s).aemeasurable
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hCache)).ne' ENNReal.ofReal_ne_top
  exact hBad.trans (add_le_add hcacheBs (Finset.sum_le_sum (fun i _ =>
    add_le_add ((mul_le_mul' hRen le_rfl).trans_eq (one_mul _)) le_rfl)))

end SqrtDiffusion.NovemberGridPadding.SinglePath
