import SqrtDiffusion.Algorithm.Execution.CoarseEulerEdges
import SqrtDiffusion.Algorithm.Execution.ExactCoarsePrecorrectorExecution

/-! # Literal original-address coarse first-row nominal laws

The entire preparation/rejection record and all raw calls remain unchanged.
Only the first executed nodal row is covered; later auxiliary failure is retained. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (p : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ p.hC)
variable (Cstar : ℝ) (a : ExactCoarsePrefixAddress p x hx0 hx1)
variable {H : Type*} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (μ : Measure H) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → Posterior.HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (A : Set H)

def exactCoarseEulerAddressRecord (w : H) : CoarseEulerRecord H p.common.J (Fin data.d) :=
  (w, run (exactVarianceScore prior) (exactCoarsePrecorrectorProgram p x hx0 hx1 Cstar a
    (z w) (g0 w) (g1 w) (gs w)))

omit [MeasurableSpace H] in
theorem exactCoarseEulerAddressRecord_eq :
    exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs =
      coarseEulerRecord p.common.two_le_J (exactCoarsePrefixCell p x hx0 hx1 a).left
        (exactCoarsePrefixCell p x hx0 hx1 a).length Cstar (1/p.common.L2^2)
        (p.tolerance (exactCoarsePrefixCell p x hx0 hx1 a).length) p.common.L2⁻¹ z g0 g1 gs prior := rfl

theorem measurable_exactCoarseEulerAddressRecord (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) :
    Measurable (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs) :=
  measurable_coarseEulerRecord p.common.two_le_J _ _ Cstar _ _ _ z g0 g1 gs prior hz h0 h1 hg

abbrev exactCoarseEulerAddressKeptLaw :=
  (μ.map (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs)).restrict
    (coarseEulerKeep prior (exactCoarsePrefixCell p x hx0 hx1 a).left (1/p.common.L2^2) (16*p.common.d1) z A)

abbrev exactCoarseEulerAddressRetained :=
  exactCoarseEulerRetained p prior (exactCoarsePrefixCell p x hx0 hx1 a).left
    (exactCoarsePrefixCell p x hx0 hx1 a).length Cstar z g0 g1 gs A

theorem exactCoarseEulerAddress_recover (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) :
    (exactCoarseEulerAddressKeptLaw p x hx0 hx1 Cstar a prior μ z g0 g1 gs A).map Prod.fst =
      μ.restrict (exactCoarseEulerAddressRetained p x hx0 hx1 Cstar a prior z g0 g1 gs A) :=
  coarseEuler_record_recover prior p.common.two_le_J _ _ Cstar _ _ _ _ z g0 g1 gs A μ hz h0 h1 hg hA

omit [MeasurableSpace H] in
theorem exactCoarseEulerAddress_row_length (w : H)
    (hr : (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w).2.1.1.isReady = true) :
    (coarseFirstRow (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w)).length = p.common.J^2 :=
  coarseFirstRow_length_ready p.common.two_le_J _ _ Cstar _ _ _ (exactVarianceScore prior) z g0 g1 gs w hr

omit [MeasurableSpace H] in
theorem exactCoarseEulerAddress_raw_slot (w : H)
    (hr : (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w).2.1.1.isReady = true)
    (i j : Fin p.common.J) :
    ((exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w).2.2)[2+2*p.common.J+i.val*p.common.J+j.val]? =
      some (scoreEvent (exactVarianceScore prior) (coarseNodeQuery p.common.two_le_J
        (exactCoarsePrefixCell p x hx0 hx1 a).left (exactCoarsePrefixCell p x hx0 hx1 a).length
        (z w) (Oracle.normalizedField (exactVarianceScore prior) (exactCoarsePrefixCell p x hx0 hx1 a).left (z w)) none i j)) :=
  coarseFirst_raw_slot p.common.two_le_J _ _ Cstar _ _ _ (exactVarianceScore prior) z g0 g1 gs w hr i j

omit [MeasurableSpace H] in
theorem exactCoarseEulerAddress_query_domain (w : H) (e : ScoreEvent (Fin data.d))
    (he : e ∈ (exactCoarseEulerAddressRecord p x hx0 hx1 Cstar a prior z g0 g1 gs w).2.2) :
    e.1.time ∈ Set.Icc p.common.uMin p.common.uMax ∧ e.1.variance ∈ Set.Icc data.delta p.common.T :=
  exactCoarsePrecorrector_query_domain p x hx0 hx1 Cstar a (z w) (g0 w) (g1 w) (gs w) (exactVarianceScore prior) e he

variable (hc : Parameters.FullReservationCalibration c) (hprior : MemLp id 2 prior)
variable (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A)
variable (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior (exactCoarsePrefixCell p x hx0 hx1 a).left)
include hc hprior hz h0 h1 hg hA hdom

theorem exactCoarseEulerAddress_image_le (i j : Fin p.common.J) :
    (exactCoarseEulerAddressKeptLaw p x hx0 hx1 Cstar a prior μ z g0 g1 gs A).map
      (fun r => (coarseFirstRawEvent i j r).1.point) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior
        (coarseNode p.common.two_le_J (exactCoarsePrefixCell p x hx0 hx1 a).left
          (exactCoarsePrefixCell p x hx0 hx1 a).length i j) := by
  obtain ⟨_, _, hlo, hhi, _⟩ := exactCoarsePrefixCell_geometry p x hx0 hx1 a
  exact exactCoarseEuler_image_le p prior μ _ _ Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom i j

variable (hd : Channel.intrinsicDimension data.d data.delta prior.support ≤ data.dstar)
include hd

theorem exactCoarseEulerAddress_moment_le (i j : Fin p.common.J) :
    exactCoarseEulerAddressKeptLaw p x hx0 hx1 Cstar a prior μ z g0 g1 gs A
      {r | NominalScoreBad prior (16*p.common.d1) (coarseFirstRawEvent i j r)} ≤
      min (μ (exactCoarseEulerAddressRetained p x hx0 hx1 Cstar a prior z g0 g1 gs A))
        (ENNReal.ofReal (Real.exp (1-p.common.L1))) := by
  obtain ⟨_, _, hlo, hhi, hu⟩ := exactCoarsePrefixCell_geometry p x hx0 hx1 a
  exact exactCoarseEuler_moment_le p prior μ _ _ Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd i j

theorem exactCoarseEulerAddress_countExpectation_le :
    (∫⁻ r, (coarseFirstRowBadCount prior (16*p.common.d1) r : ℝ≥0∞)
      ∂exactCoarseEulerAddressKeptLaw p x hx0 hx1 Cstar a prior μ z g0 g1 gs A) ≤
      ((p.common.J^2 : ℕ) : ℝ≥0∞)*min
        (μ (exactCoarseEulerAddressRetained p x hx0 hx1 Cstar a prior z g0 g1 gs A))
        (ENNReal.ofReal (Real.exp (1-p.common.L1))) := by
  obtain ⟨_, _, hlo, hhi, hu⟩ := exactCoarsePrefixCell_geometry p x hx0 hx1 a
  exact exactCoarseEuler_countExpectation_le p prior μ _ _ Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd

theorem exactCoarseEulerAddress_observedRow_event_le :
    exactCoarseEulerAddressKeptLaw p x hx0 hx1 Cstar a prior μ z g0 g1 gs A
      {r | ∃ e ∈ coarseFirstRow r, NominalScoreBad prior (16*p.common.d1) e} ≤
      min (μ (exactCoarseEulerAddressRetained p x hx0 hx1 Cstar a prior z g0 g1 gs A))
        (((p.common.J^2 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (1-p.common.L1))) := by
  obtain ⟨_, _, hlo, hhi, hu⟩ := exactCoarsePrefixCell_geometry p x hx0 hx1 a
  exact exactCoarseEuler_observedRow_event_le p prior μ _ _ Cstar z g0 g1 gs A hc hprior hz h0 h1 hg hA hlo hhi hdom hu hd

end SqrtDiffusion.Algorithm.Execution
