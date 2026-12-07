import SqrtDiffusion.Predictor.NovemberCausalFiniteTape
import SqrtDiffusion.Predictor.NovemberCausalGaussianTransfer

/-! The exact learned-score and localization tests evaluated from the
chronological tape at the November predictor's computed nodes. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Oracle

variable {X : Type*} [MeasurableSpace X]
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E
variable {r : ℕ}

private theorem measurable_scale {Y : Type*} [MeasurableSpace Y]
    (c : ℝ) {f : Y → E} (hf : Measurable f) :
    Measurable (fun y => c • f y) := hf.const_smul c

theorem measurable_causal_position
    (mesh : NodalMesh r) (z cache : X → E)
    (hz : Measurable z) (hc : Measurable cache)
    (oracle : ℕ → X → E → E)
    (ho : ∀ k, Measurable (fun p : X × E => oracle k p.1 p.2))
    (i : ℕ) :
    Measurable (fun x => position mesh (z x) (cache x) (fun k => oracle k x) i) := by
  have hEuler : ∀ t : ℝ, Measurable (fun x => euler (z x) (cache x) t) :=
    fun t => hz.add (measurable_scale (Real.exp t - 1) hc)
  have h : ∀ i k, Measurable (fun x => history mesh (z x) (cache x) (fun k => oracle k x) i k) := by
    intro n
    induction n with
    | zero => intro k; exact hz
    | succ n ih =>
      intro k
      by_cases hk : k = n+1
      · subst k
        simp only [history, Function.update_self]
        split_ifs
        · exact hEuler _
        · refine ((hEuler _).add ((ih n).sub (hEuler _))).add
            (measurable_scale _ (Finset.measurable_fun_sum _ fun j _ => ?_))
          apply measurable_scale
          unfold datum
          split_ifs
          · exact measurable_const
          · exact ((ho _).comp (measurable_id.prodMk (ih _))).sub (measurable_scale _ hc)
      · simp only [history, Function.update_of_ne hk]
        exact ih k
  exact h i i

def causalTapePosition (mesh : NodalMesh r) (s a : ℝ)
    (z cache : X → E) (query : ℝ → E → E) (j : ℕ)
    (h : X × (Fin j → E)) : E :=
  position mesh (z h.1) (cache h.1) (finiteNodalValue mesh s a (cache h.1) query h.2) (j+1)

theorem measurable_causalTapePosition (mesh : NodalMesh r) (s a : ℝ)
    (z cache : X → E) (hz : Measurable z) (hc : Measurable cache)
    (query : ℝ → E → E) (hq : ∀ u, Measurable (query u)) (j : ℕ) :
    Measurable (causalTapePosition mesh s a z cache query j) := by
  refine measurable_causal_position mesh _ _ (hz.comp measurable_fst)
    (hc.comp measurable_fst) _ ?_ _
  intro k
  cases k with
  | zero => exact measurable_const
  | succ k =>
    by_cases hk : k < j
    · simp only [finiteNodalValue, dite_eq_left hk]
      apply measurable_scale
      apply (hq _).comp
      unfold nodeQueryPoint
      have hg : Measurable (fun p : (X × (Fin j → E)) × E => p.1.2 ⟨k,hk⟩) :=
        (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
      have hcache : Measurable (fun p : (X × (Fin j → E)) × E => cache p.1.1) :=
        hc.comp (measurable_fst.comp measurable_fst)
      exact measurable_scale _ ((measurable_snd.add (measurable_scale _ hcache)).add
        (measurable_scale _ hg))
    · simp [finiteNodalValue, hk]

omit [MeasurableSpace X] in
theorem causalTapePosition_eq_actual (mesh : NodalMesh r) (s a : ℝ)
    (z cache : X → E) (query : ℝ → E → E)
    {N : ℕ} (i : Fin N) (p : X × (Fin N → E)) :
    causalTapePosition mesh s a z cache query i.val (tapeNode i p).1 =
      position mesh (z p.1) (cache p.1)
        (finiteNodalValue mesh s a (cache p.1) query p.2) (i.val+1) :=
  (finiteNodalPosition_prefix mesh s a (z p.1) (cache p.1) query i.isLt.le p.2).symm

/-- What is fixed before the independent paid nodal draws begin. The starting
state may already include all cache randomness and the selected step. -/
structure FixedPredictorData (A : Type*) (V : Type) (r : ℕ) where
  mesh : NodalMesh r
  time : ℝ
  tilt : ℝ
  initial : A → V
  cache : A → V
  learned : ℝ → V → V

namespace FixedPredictorData

variable (d : FixedPredictorData X (EuclideanSpace ℝ ι) r)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def elapsed (j : ℕ) : ℝ := d.mesh.time (j+1)
def level (j : ℕ) : ℝ := d.time + d.elapsed j
def queriedLevel (j : ℕ) : ℝ := d.level j + Real.log (queryScale d.tilt)

def pos (j : ℕ) : X × (Fin j → E) → E :=
  causalTapePosition d.mesh d.time d.tilt d.initial d.cache d.learned j

def anchor (j : ℕ) (h : X × (Fin j → E)) : E := Real.exp (d.elapsed j) • d.cache h.1

def queryPoint (j : ℕ) (p : (X × (Fin j → E)) × E) : E :=
  estimateQuery d.tilt (d.pos j p.1) (d.anchor j p.1) p.2

def scoreLoss (j : ℕ) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖d.learned (d.queriedLevel j) y -
    Channel.posteriorMean prior (d.queriedLevel j) y‖ ^ 2)

def localError (j : ℕ) (p : (X × (Fin j → E)) × E) : E :=
  exactEstimateAtAnchor prior (d.level j) d.tilt (d.pos j p.1) (d.anchor j p.1) p.2 -
    Channel.posteriorMean prior (d.level j) (d.pos j p.1)

def cacheStart (ε : ℝ) : Set X :=
  {x | ‖d.cache x - Channel.posteriorMean prior d.time (d.initial x)‖ ≤ ε}

def badLocal (B : ℝ) (j : ℕ) : Set ((X × (Fin j → E)) × E) :=
  {p | B < ‖d.localError prior j p‖}

def badScore (C : ℝ≥0∞) (j : ℕ) : Set ((X × (Fin j → E)) × E) :=
  {p | C < d.scoreLoss prior j (d.queryPoint j p)}

def bad (B : ℝ) (C : ℝ≥0∞) (j : ℕ) : Set ((X × (Fin j → E)) × E) :=
  d.badLocal prior B j ∪ d.badScore prior C j

omit [MeasurableSpace X] in
theorem queryPoint_eq_actual {N : ℕ} (i : Fin N) (p : X × (Fin N → E)) :
    d.queryPoint i.val (tapeNode i p) = nodeQueryPoint (d.elapsed i.val) d.tilt
      (position d.mesh (d.initial p.1) (d.cache p.1)
        (finiteNodalValue d.mesh d.time d.tilt (d.cache p.1) d.learned p.2) (i.val+1))
      (d.cache p.1) (p.2 i) := by
  rw [nodeQueryPoint_eq_estimateQuery]
  unfold queryPoint anchor pos
  rw [causalTapePosition_eq_actual]
  rfl

variable (hz : Measurable d.initial) (hc : Measurable d.cache)
variable (hq : ∀ u, Measurable (d.learned u))

include hz hc hq in
theorem measurable_pos (j : ℕ) : Measurable (d.pos j) :=
  measurable_causalTapePosition d.mesh d.time d.tilt d.initial d.cache hz hc d.learned hq j

include hc in
theorem measurable_anchor (j : ℕ) : Measurable (d.anchor j) :=
  measurable_scale _ (hc.comp measurable_fst)

include hz hc hq in
theorem measurable_queryPoint (j : ℕ) : Measurable (d.queryPoint j) := by
  unfold queryPoint estimateQuery
  have hx : Measurable (fun p : (X × (Fin j → E)) × E => d.pos j p.1) :=
    (d.measurable_pos hz hc hq j).comp measurable_fst
  have hb : Measurable (fun p : (X × (Fin j → E)) × E => d.anchor j p.1) :=
    (d.measurable_anchor hc j).comp measurable_fst
  exact measurable_scale _ ((hx.add (measurable_scale _ hb)).add
    (measurable_scale _ measurable_snd))

omit [MeasurableSpace X] in
include hq in
theorem measurable_scoreLoss (j : ℕ) : Measurable (d.scoreLoss prior j) := by
  have hm : Measurable (fun y => Channel.posteriorMean prior (d.queriedLevel j) y) :=
    (measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  unfold scoreLoss
  exact (((hq _).sub hm).norm.pow_const 2).ennreal_ofReal

include hz hc hq in
theorem measurable_localError (j : ℕ) : Measurable (d.localError prior j) := by
  have hp : Measurable (fun p : (X × (Fin j → E)) × E =>
      Channel.posteriorMean prior (d.queriedLevel j) (d.queryPoint j p)) :=
    (measurable_posteriorMean prior).comp
      (measurable_const.prodMk (d.measurable_queryPoint hz hc hq j))
  have hm : Measurable (fun p : (X × (Fin j → E)) × E =>
      Channel.posteriorMean prior (d.level j) (d.pos j p.1)) :=
    (measurable_posteriorMean prior).comp
      (measurable_const.prodMk ((d.measurable_pos hz hc hq j).comp measurable_fst))
  exact (measurable_scale _ hp).sub hm

include hz hc in
theorem measurableSet_cacheStart (ε : ℝ) : MeasurableSet (d.cacheStart prior ε) := by
  have hm : Measurable (fun x => Channel.posteriorMean prior d.time (d.initial x)) :=
    (measurable_posteriorMean prior).comp (measurable_const.prodMk hz)
  exact measurableSet_le (hc.sub hm).norm measurable_const

include hz hc hq in
theorem measurableSet_bad (B : ℝ) (C : ℝ≥0∞) (j : ℕ) :
    MeasurableSet (d.bad prior B C j) :=
  (measurableSet_lt measurable_const (d.measurable_localError prior hz hc hq j).norm).union
    (measurableSet_lt measurable_const ((d.measurable_scoreLoss prior hq j).comp
      (d.measurable_queryPoint hz hc hq j)))

end FixedPredictorData

end SqrtDiffusion.Predictor.NovemberCausal
