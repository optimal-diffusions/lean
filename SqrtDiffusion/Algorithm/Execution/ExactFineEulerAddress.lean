import SqrtDiffusion.Algorithm.Execution.FineEulerEdges

/-! # Actual fine-address first-row nominal law

This is the literal source fine program, including shortened strips and all
later Picard rows. Only the first executed row is the nominal event below. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
open scoped ENNReal
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (p : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ p.hC)
variable (a : ExactFinePredictorAddress p x hx0 hx1)

abbrev exactFineEulerCell := (exactGrid p x hx0 hx1).intervalView a.val

theorem exactFineEulerCell_geometry :
    p.common.uMin ≤ (exactFineEulerCell p x hx0 hx1 a).left ∧
      0 < (exactFineEulerCell p x hx0 hx1 a).length ∧
      (exactFineEulerCell p x hx0 hx1 a).length ≤ p.hF ∧
      (exactFineEulerCell p x hx0 hx1 a).left + (exactFineEulerCell p x hx0 hx1 a).length ≤ p.common.uMax := by
  have hb := (exactGrid p x hx0 hx1).intervalView_bounds p.hF_pos (by decide : 1 ≤ 3) a.val
  refine ⟨hb.1, ?_, a.property, ?_⟩
  · dsimp [exactFineEulerCell, InitialCell.length]
    linarith [hb.2.1]
  · have he : (exactFineEulerCell p x hx0 hx1 a).left + (exactFineEulerCell p x hx0 hx1 a).length =
        (exactFineEulerCell p x hx0 hx1 a).right := by
      dsimp [InitialCell.length]; ring
    rw [he]
    exact hb.2.2

variable {H : Type*} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (μ : Measure H) (z : H → EuclideanSpace ℝ (Fin data.d)) (A : Set H)

def exactFineEulerAddressRecord (w : H) : FineEulerRecord H p.common.J (Fin data.d) :=
  (w, run (exactVarianceScore prior) (exactFinePredictorProgram p x hx0 hx1 a (z w)))

omit [MeasurableSpace H] in
theorem exactFineEulerAddressRecord_eq :
    exactFineEulerAddressRecord p x hx0 hx1 a prior z =
      fineEulerRecord prior p.common.two_le_J (exactFineEulerCell p x hx0 hx1 a).left
        (exactFineEulerCell p x hx0 hx1 a).length p.common.J z := rfl

theorem measurable_exactFineEulerAddressRecord (hz : Measurable z) :
    Measurable (exactFineEulerAddressRecord p x hx0 hx1 a prior z) :=
  measurable_fineEulerRecord prior p.common.two_le_J _ _ p.common.J z hz

abbrev exactFineEulerAddressKeptLaw :=
  (μ.map (exactFineEulerAddressRecord p x hx0 hx1 a prior z)).restrict
    (fineEulerRecordKeep prior (exactFineEulerCell p x hx0 hx1 a).left (16 * p.common.d1) z A)

abbrev exactFineEulerAddressRetained :=
  fineEulerRetained prior (exactFineEulerCell p x hx0 hx1 a).left (16 * p.common.d1) z A

theorem exactFineEulerAddress_recover (hz : Measurable z) (hA : MeasurableSet A) :
    (exactFineEulerAddressKeptLaw p x hx0 hx1 a prior μ z A).map Prod.fst =
      μ.restrict (exactFineEulerAddressRetained p x hx0 hx1 a prior z A) :=
  fineEuler_record_recover prior p.common.two_le_J μ _ _ _ p.common.J z A hz hA

omit [MeasurableSpace H] in
theorem exactFineEulerAddress_row_length (w : H) :
    (fineFirstRow (exactFineEulerAddressRecord p x hx0 hx1 a prior z w)).length = p.common.J - 1 := by
  have hK : p.common.J - 1 + 1 = p.common.J := Nat.sub_add_cancel (by have := p.common.two_le_J; omega)
  have he := fineFirstRow_length_succ prior p.common.two_le_J
    (exactFineEulerCell p x hx0 hx1 a).left (exactFineEulerCell p x hx0 hx1 a).length
    (p.common.J - 1) z w
  rw [hK] at he
  exact he

omit [MeasurableSpace H] in
theorem exactFineEulerAddress_raw_slot (w : H) (j : Fin (p.common.J - 1)) :
    ((exactFineEulerAddressRecord p x hx0 hx1 a prior z w).2.2)[1 + j.val]? =
      some (scoreEvent (exactVarianceScore prior)
        (finePicardQuery p.common.two_le_J (exactFineEulerCell p x hx0 hx1 a).left
          (exactFineEulerCell p x hx0 hx1 a).length (z w)
          (Oracle.normalizedField (exactVarianceScore prior) (exactFineEulerCell p x hx0 hx1 a).left (z w))
          (exactVarianceScore prior) 0 j)) := by
  have hK : p.common.J - 1 + 1 = p.common.J := Nat.sub_add_cancel (by have := p.common.two_le_J; omega)
  have he := fineEulerRecord_raw_firstRow prior p.common.two_le_J
    (exactFineEulerCell p x hx0 hx1 a).left (exactFineEulerCell p x hx0 hx1 a).length
    (p.common.J - 1) z w j
  rw [hK] at he
  exact he

omit [MeasurableSpace H] in
theorem exactFineEulerAddress_query_domain (w : H)
    (q : Oracle.ScoreEvaluation (ι := Fin data.d))
    (hq : q ∈ (exactFineEulerAddressRecord p x hx0 hx1 a prior z w).2.2.map Prod.fst) :
    q.time ∈ Set.Icc p.common.uMin p.common.uMax ∧
      q.variance ∈ Set.Icc data.delta p.common.T :=
  exactFinePredictor_query_domain p x hx0 hx1 a (z w) (exactVarianceScore prior) q hq

variable (hc : Parameters.FullReservationCalibration c) (hprior : MemLp id 2 prior)
variable (hz : Measurable z) (hA : MeasurableSet A)
variable (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior (exactFineEulerCell p x hx0 hx1 a).left)
include hc hprior hz hA hdom

theorem exactFineEulerAddress_image_le (j : Fin (p.common.J - 1)) :
    (exactFineEulerAddressKeptLaw p x hx0 hx1 a prior μ z A).map
      (fun r => (fineFirstRawEvent j r).1.point) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior
        (fineNode p.common.two_le_J (exactFineEulerCell p x hx0 hx1 a).left
          (exactFineEulerCell p x hx0 hx1 a).length j) := by
  obtain ⟨_, hh, hhi, _⟩ := exactFineEulerCell_geometry p x hx0 hx1 a
  exact exactFineEuler_image_le p prior μ _ _ z A hc hprior hz hA hh hhi hdom j

variable (hd : Channel.intrinsicDimension data.d data.delta prior.support ≤ data.dstar)
include hd

theorem exactFineEulerAddress_moment_le (j : Fin (p.common.J - 1)) :
    exactFineEulerAddressKeptLaw p x hx0 hx1 a prior μ z A
      {r | NominalScoreBad prior (16 * p.common.d1) (fineFirstRawEvent j r)} ≤
      min (μ (exactFineEulerAddressRetained p x hx0 hx1 a prior z A))
        (ENNReal.ofReal (Real.exp (1 - p.common.L1))) := by
  obtain ⟨_, hh, hhi, hu⟩ := exactFineEulerCell_geometry p x hx0 hx1 a
  exact exactFineEuler_moment_le p prior μ _ _ z A hc hprior hz hA hh hhi hu hd hdom j

theorem exactFineEulerAddress_countExpectation_le :
    (∫⁻ r, (fineFirstRowBadCount prior (16 * p.common.d1) r : ℝ≥0∞)
      ∂exactFineEulerAddressKeptLaw p x hx0 hx1 a prior μ z A) ≤
      ((p.common.J - 1 : ℕ) : ℝ≥0∞) *
        min (μ (exactFineEulerAddressRetained p x hx0 hx1 a prior z A))
          (ENNReal.ofReal (Real.exp (1 - p.common.L1))) := by
  obtain ⟨_, hh, hhi, hu⟩ := exactFineEulerCell_geometry p x hx0 hx1 a
  exact exactFineEuler_countExpectation_le p prior μ _ _ z A hc hprior hz hA hh hhi hu hd hdom

theorem exactFineEulerAddress_observedRow_event_le :
    exactFineEulerAddressKeptLaw p x hx0 hx1 a prior μ z A
      {r | ∃ e ∈ fineFirstRow r, NominalScoreBad prior (16 * p.common.d1) e} ≤
      min (μ (exactFineEulerAddressRetained p x hx0 hx1 a prior z A))
        (((p.common.J - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (1 - p.common.L1))) := by
  obtain ⟨_, hh, hhi, hu⟩ := exactFineEulerCell_geometry p x hx0 hx1 a
  exact exactFineEuler_observedRow_event_le p prior μ _ _ z A hc hprior hz hA hh hhi hu hd hdom

end SqrtDiffusion.Algorithm.Execution
