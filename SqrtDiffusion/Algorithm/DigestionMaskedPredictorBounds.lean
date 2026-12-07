import SqrtDiffusion.Algorithm.DigestionMaskedPredictorEvents
import SqrtDiffusion.Predictor.NovemberCausalTapeBounds

/-! First-failure estimate on the actual full independent tape, with the
analytic prefix inequalities exposed as hypotheses. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion.MaskedPredictorData
open SqrtDiffusion.Oracle SqrtDiffusion.Predictor.NovemberCausal

variable {X : Type*} [MeasurableSpace X]
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E
variable {r : ℕ}
variable (d : FixedPredictorData X (EuclideanSpace ℝ ι) r)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual preceding-success law. Earlier score and local tests occur
in the gate, but the current coordinate is not a variable of this measure. -/
def prefixLaw (μ : Measure X) (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞)
    {N : ℕ} (i : Fin N) : Measure (X × (Fin i.val → E)) :=
  (μ.prod (Measure.pi fun _ : Fin i.val => γ)).restrict
    (tapePreceding (d.cacheStart prior cacheCut) (fun j : Fin N => bad d prior locCut scoreCut j.val) i)

instance prefixLaw_isFinite (μ : Measure X) [IsFiniteMeasure μ]
    (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) {N : ℕ} (i : Fin N) :
    IsFiniteMeasure (prefixLaw d prior μ cacheCut locCut scoreCut i) := by
  unfold prefixLaw
  infer_instance

theorem prefixLaw_mass_le (μ : Measure X) [IsFiniteMeasure μ]
    (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) {N : ℕ} (i : Fin N) :
    prefixLaw d prior μ cacheCut locCut scoreCut i univ ≤ μ univ := by
  unfold prefixLaw
  refine (Measure.restrict_le_self _).trans_eq ?_
  have hu : (Measure.pi fun _ : Fin i.val => γ) (univ : Set (Fin i.val → E)) = 1 := measure_univ
  rw [← Set.univ_prod_univ, Measure.prod_prod, hu, mul_one]

theorem prefixLaw_nominal_le (μ : Measure X) [IsFiniteMeasure μ]
    (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) {N : ℕ} (i : Fin N)
    (ref : X → E) (href : Measurable ref)
    (hlaw : μ.map ref ≤ Channel.outputLaw prior (level d i.val)) :
    (prefixLaw d prior μ cacheCut locCut scoreCut i).map (ref ∘ Prod.fst) ≤
      Channel.outputLaw prior (level d i.val) :=
  (tape_nominal_map_le μ γ ref href _).trans hlaw

def badRun (cacheCut locCut : ℝ) (scoreCut : ℝ≥0∞) (N : ℕ) :
    Set (X × (Fin N → E)) :=
  Prod.fst ⁻¹' (d.cacheStart prior cacheCut)ᶜ ∪
    (Prod.fst ⁻¹' d.cacheStart prior cacheCut ∩
      ⋃ i : Fin N, tapeFailure (fun j : Fin N => bad d prior locCut scoreCut j.val) i.val)

set_option maxHeartbeats 1600000 in
/-- Conditional on the physical analytic estimates at each preceding-success
prefix, the two actual bad events sum on the unrestricted independent tape.
In particular no hypothesis on or conditioning by the current error occurs
in the prefix-law premises. -/
theorem badRun_measure_le
    (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ)
    (hz : Measurable d.initial) (hc : Measurable d.cache)
    (hq : ∀ u, Measurable (d.learned u))
    (p c₁ K R κ B L c T cacheCut : ℝ)
    (ha : 0 < d.tilt) (hp : 2 ≤ p) (hc₁ : 0 < c₁)
    (hK : 1 ≤ K) (hR : 0 ≤ R) (hsmall : d.tilt*p*R^2 ≤ 1/4)
    (hcut : 8*K/c₁ ≤ R^2) (hκ : 1 < κ) (hL : 0 < L) (hcs : 0 < c) (hT : 0 ≤ T)
    (scoreCut : ℝ≥0∞) (hc0 : scoreCut ≠ 0) (hcTop : scoreCut ≠ ∞)
    (ζ : Fin N → ℝ≥0∞) (ref : Fin N → X → E) (href : ∀ i, Measurable (ref i))
    (hrefLaw : ∀ i : Fin N, μ.map (ref i) ≤ Channel.outputLaw prior (level d i.val))
    (hshift : ∀ i : Fin N, d.mesh.startup ≤ i.val+1 → ∀ᵐ h ∂prefixLaw d prior μ cacheCut (κ*B) scoreCut i,
      ‖estimateHistoryShift prior (level d i.val) d.tilt (ref i ∘ Prod.fst)
        (fun h => pos d i.val h - ref i h.1) (anchor d i.val) h‖^2 ≤ c/L)
    (htrace : ∀ i : Fin N, d.mesh.startup ≤ i.val+1 → ∀ᵐ h ∂prefixLaw d prior μ cacheCut (κ*B) scoreCut i,
      d.tilt * Matrix.trace (Posterior.channelCovarianceMatrix prior (level d i.val) (ref i h.1)) ≤ T)
    (hLocal : ∀ i : Fin N, d.mesh.startup ≤ i.val+1 → ∀ᵐ h ∂prefixLaw d prior μ cacheCut (κ*B) scoreCut i,
      ‖anchor d i.val h - Channel.posteriorMean prior (level d i.val) (pos d i.val h)‖ ≤ R ∧
      Integrable (fun y => Real.exp (c₁*‖Channel.posteriorFluctuation prior (level d i.val)
        (pos d i.val h) y‖^2)) (Channel.posterior prior (level d i.val) (pos d i.val h)) ∧
      (∫ y, Real.exp (c₁*‖Channel.posteriorFluctuation prior (level d i.val) (pos d i.val h) y‖^2)
        ∂Channel.posterior prior (level d i.val) (pos d i.val h)) ≤ Real.exp K ∧
      likelihoodErrorScale prior (level d i.val) d.tilt p c₁ R (pos d i.val h) ≤ B)
    (hscore : ∀ i : Fin N, d.mesh.startup ≤ i.val+1 → (∫⁻ y, scoreLoss d prior i.val y
      ∂Channel.outputLaw prior (queriedLevel d i.val)) ≤ ζ i) :
    (μ.prod (Measure.pi fun _ : Fin N => γ)) (badRun d prior cacheCut (κ*B) scoreCut N) ≤
      μ (d.cacheStart prior cacheCut)ᶜ +
        ∑ i : Fin N, if d.mesh.startup ≤ i.val+1 then
          μ univ * (ENNReal.ofReal κ ^ (-p) + ENNReal.ofReal (Real.exp (-L/(2*c)))) +
            ENNReal.ofReal (Real.exp (1+c/(2*L)+T/2)) * (ζ i/scoreCut) else 0 := by
  let full := μ.prod (Measure.pi fun _ : Fin N => γ)
  let start := d.cacheStart prior cacheCut
  let bad := fun j : Fin N => MaskedPredictorData.bad d prior (κ*B) scoreCut j.val
  let budget := fun i : Fin N => if d.mesh.startup ≤ i.val+1 then
    μ univ * (ENNReal.ofReal κ ^ (-p) + ENNReal.ofReal (Real.exp (-L/(2*c)))) +
      ENNReal.ofReal (Real.exp (1+c/(2*L)+T/2)) * (ζ i/scoreCut) else 0
  have hstart : MeasurableSet start := d.measurableSet_cacheStart prior hz hc cacheCut
  have hbad : ∀ j, MeasurableSet (bad j) := fun j =>
    measurableSet_bad d prior hz hc hq (κ*B) scoreCut j.val
  have haggregate := measure_tape_failure_le μ γ hstart hbad budget
  have hcache : full (Prod.fst ⁻¹' startᶜ) = μ startᶜ := by
    rw [← Measure.map_apply measurable_fst hstart.compl, Measure.map_fst_prod,
      measure_univ, one_smul]
  change full (Prod.fst ⁻¹' startᶜ ∪
    (Prod.fst ⁻¹' start ∩ ⋃ i : Fin N, tapeFailure bad i.val)) ≤ μ startᶜ + ∑ i, budget i
  refine (measure_union_le _ _).trans (add_le_add hcache.le (haggregate ?_))
  intro i
  by_cases hi : d.mesh.startup ≤ i.val+1
  swap
  · have hempty : bad i = ∅ := by simp [bad,MaskedPredictorData.bad,hi]
    simp only [hempty,measure_empty]
    exact zero_le
  let prev := prefixLaw d prior μ cacheCut (κ*B) scoreCut i
  have hpos := measurable_pos d hz hc hq i.val
  have hanchor := measurable_anchor d hc i.val
  have hm := prefixLaw_mass_le d prior μ cacheCut (κ*B) scoreCut i
  have hloc := causal_query_localization_tail prev prior (level d i.val) d.tilt p c₁ K R κ B
    ha hp hc₁ hK hR hsmall hcut hκ (pos d i.val) (anchor d i.val) hpos hanchor (hLocal i hi)
  let nominal := ref i ∘ (Prod.fst : X × (Fin i.val → E) → X)
  let delta := fun h : X × (Fin i.val → E) => pos d i.val h - nominal h
  have hn : Measurable nominal := (href i).comp measurable_fst
  have hdelta : Measurable delta := hpos.sub hn
  have hnom := prefixLaw_nominal_le d prior μ cacheCut (κ*B) scoreCut i (ref i) (href i) (hrefLaw i)
  have hscore_i := causal_query_score_threshold prev prior (level d i.val) d.tilt L c 1 T
    ha hL hcs zero_le_one hT nominal delta (anchor d i.val) hn hdelta hanchor
    (hshift i hi) (htrace i hi) (by simpa only [ENNReal.ofReal_one, one_smul] using hnom)
    (scoreLoss d prior i.val) (measurable_scoreLoss d prior hq i.val) hc0 hcTop (hscore i hi)
  have hquery : displacedEstimateQuery d.tilt nominal delta (anchor d i.val) = queryPoint d i.val := by
    funext w
    simp [displacedEstimateQuery, queryPoint, delta]
  rw [hquery, one_mul] at hscore_i
  have hs : (prev.prod γ) (badScore d prior scoreCut i.val) ≤
      prev univ * ENNReal.ofReal (Real.exp (-L/(2*c))) +
        ENNReal.ofReal (Real.exp (1+c/(2*L)+T/2)) * (ζ i/scoreCut) :=
    (measure_mono (μ := prev.prod γ)
      (show badScore d prior scoreCut i.val ⊆
        {w | scoreCut ≤ scoreLoss d prior i.val (queryPoint d i.val w)} by
        intro w hw
        change scoreCut ≤ scoreLoss d prior i.val (queryPoint d i.val w)
        change scoreCut < scoreLoss d prior i.val (queryPoint d i.val w) at hw
        exact hw.le)).trans hscore_i
  change (prev.prod γ) (MaskedPredictorData.bad d prior (κ*B) scoreCut i.val) ≤ budget i
  rw [MaskedPredictorData.bad,ite_eq_left hi]
  refine (measure_union_le _ _).trans ((add_le_add hloc hs).trans ?_)
  simp only [budget, hi, ite_true]
  rw [← add_assoc, ← mul_add]
  gcongr

end SqrtDiffusion.Algorithm.Digestion.MaskedPredictorData
