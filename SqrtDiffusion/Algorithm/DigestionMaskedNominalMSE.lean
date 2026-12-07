import SqrtDiffusion.Algorithm.DigestionMaskedPredictorBounds
import SqrtDiffusion.Algorithm.NovemberGridActualPredictorTapeBudget

/-! Learned-score MSE at the actually queried points, through earlier
successful masked tapes and the exact nominal channel marginals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Oracle
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1600000 in
/-- Exact nominal retained-product estimate at the manuscript cache and
the actual paid Gaussian nodal points. Unlike a per-visit error assumption,
both the cache and nodal costs use their actual deterministic-time MSE. -/
theorem maskedTapeBad_measure_le_actual_MSE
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
    let pre := fun i : Fin N => MaskedPredictorData.prefixLaw d prior M cacheCut (κ*B) scoreCut i
    (∀ i : Fin N, d.mesh.startup ≤ i.val+1 → ∀ᵐ x ∂pre i,
      ‖estimateHistoryShift prior (MaskedPredictorData.level d i.val) d.tilt (ref i ∘ Prod.fst)
        (fun x => MaskedPredictorData.pos d i.val x - ref i x.1) (MaskedPredictorData.anchor d i.val) x‖^2 ≤ c₀/L) →
    (∀ i : Fin N, d.mesh.startup ≤ i.val+1 → ∀ᵐ x ∂pre i,
      d.tilt * Matrix.trace (Posterior.channelCovarianceMatrix prior (MaskedPredictorData.level d i.val) (ref i x.1)) ≤ T) →
    (∀ i : Fin N, d.mesh.startup ≤ i.val+1 → ∀ᵐ x ∂pre i,
      ‖MaskedPredictorData.anchor d i.val x - Channel.posteriorMean prior (MaskedPredictorData.level d i.val) (MaskedPredictorData.pos d i.val x)‖ ≤ R ∧
      Integrable (fun y => Real.exp (c₁*‖Channel.posteriorFluctuation prior (MaskedPredictorData.level d i.val)
        (MaskedPredictorData.pos d i.val x) y‖^2)) (Channel.posterior prior (MaskedPredictorData.level d i.val) (MaskedPredictorData.pos d i.val x)) ∧
      (∫ y, Real.exp (c₁*‖Channel.posteriorFluctuation prior (MaskedPredictorData.level d i.val) (MaskedPredictorData.pos d i.val x) y‖^2)
        ∂Channel.posterior prior (MaskedPredictorData.level d i.val) (MaskedPredictorData.pos d i.val x)) ≤ Real.exp K ∧
      likelihoodErrorScale prior (MaskedPredictorData.level d i.val) d.tilt p c₁ R (MaskedPredictorData.pos d i.val x) ≤ B) →
    (M.prod (predictorTapeLaw m J)) (MaskedPredictorData.badRun d prior cacheCut (κ*B) scoreCut N) ≤
      ((∫⁻ z, learnedErrorSq prior learned s z ∂Channel.outputLaw prior s) /
        ENNReal.ofReal (cacheCut^2)) +
      ∑ i : Fin N, if d.mesh.startup ≤ i.val+1 then (ENNReal.ofReal κ ^ (-p) + ENNReal.ofReal (Real.exp (-L/(2*c₀))) +
        ENNReal.ofReal (Real.exp (1+c₀/(2*L)+T/2)) *
          ((∫⁻ z, learnedErrorSq prior learned (MaskedPredictorData.queriedLevel d i.val) z
            ∂Channel.outputLaw prior (MaskedPredictorData.queriedLevel d i.val))/scoreCut)) else 0 := by
  dsimp only
  intro hshift htrace hLoc
  let M := (Channel.outputLaw prior s).restrict retained
  let d := learnedTapeData (J := J) s h η c hm hr learned
  let N := fullHorizonPaidCount m J
  let ref := learnedTapeReference prior (s := s) (η := η) (c := c) (J := J) hD hMoment hh hm hr learned
  let ζ := fun i : Fin N => ∫⁻ z, learnedErrorSq prior learned (MaskedPredictorData.queriedLevel d i.val) z
      ∂Channel.outputLaw prior (MaskedPredictorData.queriedLevel d i.val)
  have hcacheMeas : Measurable d.cache := hLearned.comp (measurable_const.prodMk measurable_id)
  have hlearnMeas (u : ℝ) : Measurable (d.learned u) :=
    hLearned.comp (measurable_const.prodMk measurable_id)
  have href (i : Fin N) : Measurable (ref i) := measurable_exactFlow_eval prior hD hMoment _ _
  have hrefLaw (i : Fin N) : M.map (ref i) ≤ Channel.outputLaw prior (MaskedPredictorData.level d i.val) := by
    have tM := Measure.map_mono (μ := M) (ν := Channel.outputLaw prior s) Measure.restrict_le_self (href i)
    exact tM.trans_eq (exactFlow_eval_law prior hD hMoment _ _)
  have hRen : M univ ≤ 1 := by
    exact (Measure.restrict_le_self (μ := Channel.outputLaw prior s) (s := retained) univ).trans_eq
      measure_univ
  have hBad := MaskedPredictorData.badRun_measure_le d prior M N measurable_id hcacheMeas hlearnMeas
    p c₁ K R κ B L c₀ T cacheCut ha hp hc₁ hK hR hsmall hcut hκ hL hcs hT
    scoreCut hc0 hcTop ζ ref href hrefLaw hshift htrace hLoc (fun i _ => le_rfl)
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
  refine hBad.trans (add_le_add hcacheBs (Finset.sum_le_sum (fun i _ => ?_)))
  change (if d.mesh.startup ≤ i.val+1 then _ else 0) ≤
    (if d.mesh.startup ≤ i.val+1 then _ else 0)
  by_cases hi : d.mesh.startup ≤ i.val+1
  · simp only [hi,ite_true]
    exact add_le_add ((mul_le_mul' hRen le_rfl).trans_eq (one_mul _)) le_rfl
  · simp only [hi,ite_false]; exact le_rfl

end SqrtDiffusion.Algorithm.Digestion
