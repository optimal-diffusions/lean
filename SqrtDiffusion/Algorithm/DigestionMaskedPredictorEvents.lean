import SqrtDiffusion.Algorithm.DigestionMaskedPredictorSource

/-! Live stochastic tests on the actual masked predictor prefix. No test or
new random coordinate is read by the executed program before the live block. -/
open MeasureTheory Set
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Oracle
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion

namespace MaskedPredictorData

variable {X : Type*} [MeasurableSpace X] {ι : Type} [Fintype ι] {r : ℕ}
local notation "E" => EuclideanSpace ℝ ι

private theorem measurable_scale {Y : Type*} [MeasurableSpace Y]
    (c : ℝ) {f : Y → E} (hf : Measurable f) :
    Measurable (fun y => c • f y) := hf.const_smul c

variable (d : FixedPredictorData X (EuclideanSpace ℝ ι) r)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def elapsed (j : ℕ) : ℝ := d.mesh.time (j+1)
def level (j : ℕ) : ℝ := d.time + elapsed d j
def queriedLevel (j : ℕ) : ℝ := level d j + Real.log (queryScale d.tilt)

def pos (j : ℕ) : X × (Fin j → E) → E :=
  maskedTapePosition d.mesh d.time d.tilt d.initial d.cache d.learned j

def anchor (j : ℕ) (h : X × (Fin j → E)) : E := Real.exp (elapsed d j) • d.cache h.1

def queryPoint (j : ℕ) (p : (X × (Fin j → E)) × E) : E :=
  estimateQuery d.tilt (pos d j p.1) (anchor d j p.1) p.2

def scoreLoss (j : ℕ) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖d.learned (queriedLevel d j) y -
    Channel.posteriorMean prior (queriedLevel d j) y‖ ^ 2)

def localError (j : ℕ) (p : (X × (Fin j → E)) × E) : E :=
  exactEstimateAtAnchor prior (level d j) d.tilt (pos d j p.1) (anchor d j p.1) p.2 -
    Channel.posteriorMean prior (level d j) (pos d j p.1)

def cacheStart (ε : ℝ) : Set X :=
  {x | ‖d.cache x - Channel.posteriorMean prior d.time (d.initial x)‖ ≤ ε}

def badLocal (B : ℝ) (j : ℕ) : Set ((X × (Fin j → E)) × E) :=
  {p | B < ‖localError d prior j p‖}

def badScore (C : ℝ≥0∞) (j : ℕ) : Set ((X × (Fin j → E)) × E) :=
  {p | C < scoreLoss d prior j (queryPoint d j p)}

def bad (B : ℝ) (C : ℝ≥0∞) (j : ℕ) : Set ((X × (Fin j → E)) × E) :=
  if d.mesh.startup ≤ j+1 then badLocal d prior B j ∪ badScore d prior C j else ∅

omit [MeasurableSpace X] in
theorem queryPoint_eq_actual {N : ℕ} (i : Fin N) (p : X × (Fin N → E)) :
    queryPoint d i.val (tapeNode i p) = nodeQueryPoint (elapsed d i.val) d.tilt
      (position d.mesh (d.initial p.1) (d.cache p.1)
        (maskedFiniteNodal d.mesh d.time d.tilt (d.cache p.1) d.learned p.2) (i.val+1))
      (d.cache p.1) (p.2 i) := by
  rw [nodeQueryPoint_eq_estimateQuery]
  unfold queryPoint anchor pos
  rw [maskedTapePosition_eq_full]
  rfl

variable (hz : Measurable d.initial) (hc : Measurable d.cache)
variable (hq : ∀ u, Measurable (d.learned u))

include hz hc hq in
theorem measurable_pos (j : ℕ) : Measurable (pos d j) :=
  measurable_maskedTapePosition d.mesh d.time d.tilt d.initial d.cache hz hc d.learned hq j

include hc in
theorem measurable_anchor (j : ℕ) : Measurable (anchor d j) :=
  measurable_scale _ (hc.comp measurable_fst)

include hz hc hq in
theorem measurable_queryPoint (j : ℕ) : Measurable (queryPoint d j) := by
  unfold queryPoint estimateQuery
  have hx : Measurable (fun p : (X × (Fin j → E)) × E => pos d j p.1) :=
    (measurable_pos d hz hc hq j).comp measurable_fst
  have hb : Measurable (fun p : (X × (Fin j → E)) × E => anchor d j p.1) :=
    (measurable_anchor d hc j).comp measurable_fst
  exact measurable_scale _ ((hx.add (measurable_scale _ hb)).add
    (measurable_scale _ measurable_snd))

omit [MeasurableSpace X] in
include hq in
theorem measurable_scoreLoss (j : ℕ) : Measurable (scoreLoss d prior j) := by
  have hm : Measurable (fun y => Channel.posteriorMean prior (queriedLevel d j) y) :=
    (measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  unfold scoreLoss
  exact (((hq _).sub hm).norm.pow_const 2).ennreal_ofReal

include hz hc hq in
theorem measurable_localError (j : ℕ) : Measurable (localError d prior j) := by
  have hp : Measurable (fun p : (X × (Fin j → E)) × E =>
      Channel.posteriorMean prior (queriedLevel d j) (queryPoint d j p)) :=
    (measurable_posteriorMean prior).comp
      (measurable_const.prodMk (measurable_queryPoint d hz hc hq j))
  have hm : Measurable (fun p : (X × (Fin j → E)) × E =>
      Channel.posteriorMean prior (level d j) (pos d j p.1)) :=
    (measurable_posteriorMean prior).comp
      (measurable_const.prodMk ((measurable_pos d hz hc hq j).comp measurable_fst))
  exact (measurable_scale _ hp).sub hm

include hz hc in
theorem measurableSet_cacheStart (ε : ℝ) : MeasurableSet (d.cacheStart prior ε) := by
  have hm : Measurable (fun x => Channel.posteriorMean prior d.time (d.initial x)) :=
    (measurable_posteriorMean prior).comp (measurable_const.prodMk hz)
  exact measurableSet_le (hc.sub hm).norm measurable_const

include hz hc hq in
theorem measurableSet_bad (B : ℝ) (C : ℝ≥0∞) (j : ℕ) :
    MeasurableSet (bad d prior B C j) := by
  unfold bad
  split
  · exact (measurableSet_lt measurable_const (measurable_localError d prior hz hc hq j).norm).union
      (measurableSet_lt measurable_const ((measurable_scoreLoss d prior hq j).comp
        (measurable_queryPoint d hz hc hq j)))
  · exact MeasurableSet.empty

omit [MeasurableSpace X] in
theorem nodal_error_le_of_tests_pass {N : ℕ} (i : Fin N)
    (h : X × (Fin N → E)) {e σ : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ d.tilt)
    (hlive : d.mesh.startup ≤ i.val+1)
    (hgood : tapeNode i h ∉ bad d prior e (ENNReal.ofReal (σ^2)) i.val) :
    let oracle := maskedFiniteNodal d.mesh d.time d.tilt (d.cache h.1) d.learned h.2
    let x := position d.mesh (d.initial h.1) (d.cache h.1) oracle (i.val+1)
    ‖oracle (i.val+1) x - Channel.posteriorMean prior (level d i.val) x‖ ≤ e+σ := by
  have hgood' : tapeNode i h ∉ badLocal d prior e i.val ∪
      badScore d prior (ENNReal.ofReal (σ^2)) i.val := by
    simpa only [bad,hlive,ite_true] using hgood
  let p := tapeNode i h
  let q := queryPoint d i.val p
  let u := queriedLevel d i.val
  let g := d.learned u q - Channel.posteriorMean prior u q
  have he : ‖localError d prior i.val p‖ ≤ e :=
    le_of_not_gt (fun hb => hgood' (Or.inl hb))
  have hsq0 : scoreLoss d prior i.val q ≤ ENNReal.ofReal (σ^2) :=
    le_of_not_gt (fun hb => hgood' (Or.inr hb))
  have hsq : ‖g‖^2 ≤ σ^2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg σ)).mp hsq0
  have hs : ‖g‖ ≤ σ := by
    nlinarith [norm_nonneg g, sq_nonneg (‖g‖-σ)]
  have hp := scaled_oracle_error_le ha g
  have hsum := (norm_add_le (localError d prior i.val p)
       ((nodeQueryScale d.tilt)⁻¹ • g)).trans (add_le_add he (hp.trans hs))
  have horacle (x : E) :
      maskedFiniteNodal d.mesh d.time d.tilt (d.cache h.1) d.learned h.2 (i.val+1) x =
        (nodeQueryScale d.tilt)⁻¹ • d.learned (queriedLevel d i.val)
          (nodeQueryPoint (elapsed d i.val) d.tilt x (d.cache h.1) (h.2 i)) := by
    simp [maskedFiniteNodal,not_lt_of_ge hlive,finiteNodalValue,i.isLt]
    rfl
  dsimp only
  rw [horacle, ← queryPoint_eq_actual d i h]
  change ‖(nodeQueryScale d.tilt)⁻¹ • d.learned u q -
    Channel.posteriorMean prior (level d i.val)
      (position d.mesh (d.initial h.1) (d.cache h.1)
        (maskedFiniteNodal d.mesh d.time d.tilt (d.cache h.1) d.learned h.2) (i.val+1))‖ ≤ _
  rw [← maskedTapePosition_eq_full d.mesh d.time d.tilt d.initial d.cache d.learned i h]
  change ‖(nodeQueryScale d.tilt)⁻¹ • d.learned u q -
    Channel.posteriorMean prior (level d i.val) (pos d i.val p.1)‖ ≤ _
  have hsplit :
      (nodeQueryScale d.tilt)⁻¹ • d.learned u q -
        Channel.posteriorMean prior (level d i.val) (pos d i.val p.1) =
      localError d prior i.val p + (nodeQueryScale d.tilt)⁻¹ • g := by
    change _ = ((nodeQueryScale d.tilt)⁻¹ • Channel.posteriorMean prior u q -
      Channel.posteriorMean prior (level d i.val) (pos d i.val p.1)) + _
    rw [show g = d.learned u q - Channel.posteriorMean prior u q from rfl, smul_sub]
    abel
  rwa [hsplit]


end MaskedPredictorData

end SqrtDiffusion.Algorithm.Digestion
