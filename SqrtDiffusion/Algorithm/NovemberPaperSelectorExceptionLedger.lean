import SqrtDiffusion.Algorithm.NovemberGridRawSelectorEvent

/-! The single all-round selector exception is charged by the same
nonnegative history ledger as the Hellinger comparison. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem analyticPanel_selector_exception_real_le_history
    {ι A W : Type} [Fintype ι] [MeasurableSpace A] [MeasurableSpace W]
    {N J q : ℕ} (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {D η a b exc : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hη : 0 ≤ η) (hab : a ≤ b) (hN : 0 < N)
    (ν : Measure W) [IsProbabilityMeasure ν]
    (Dr : State N (EuclideanSpace ℝ ι) × ((Fin q → EuclideanSpace ℝ ι) × W) → Draw J A)
    (pad : Draw J A) (hDr : Measurable Dr)
    (bad : Site N → Set (EuclideanSpace ℝ ι × (Fin q → EuclideanSpace ℝ ι)))
    (hBad : ∀ s, MeasurableSet (bad s))
    (B extra : Site N → ℝ≥0∞)
    (hLocal : ∀ (s : Site N), s.val < N →
      ((Channel.outputLaw prior (uniformClock a b s)).prod (GaussianSelector.probeLaw q)) (bad s) ≤ B s)
    (hSum : (∑ s : Site N, if s.val < N then B s+extra s else 0) ≤ ENNReal.ofReal exc)
    (hExc : 0 ≤ exc) :
    let P := analyticPanelGridLaw prior hD hm hη hab N
    let T := Measure.infinitePi (fun _ : ℕ => (GaussianSelector.probeLaw (ι := ι) q).prod ν)
    (P.prod T).real (anyRawSelectorFail Dr pad N (fun s => (Prod.map id Prod.fst) ⁻¹' bad s)) ≤ exc := by
  intro P T
  have h := analyticPanel_commonSelectorException_le prior hD hm hη hab hN ν Dr pad hDr N bad hBad
  have hCompare : (∑ s : Fin N, ((Channel.outputLaw prior (uniformClock a b s.castSucc)).prod
      (GaussianSelector.probeLaw q)) (bad s.castSucc)) ≤
      (∑ s : Site N, if s.val < N then B s+extra s else 0) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ite_false, add_zero]
    apply Finset.sum_le_sum
    intro i _
    rw [ite_eq_left i.isLt]
    exact (hLocal i.castSucc i.isLt).trans (le_add_of_nonneg_right bot_le)
  have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (hCompare.trans hSum))
  rw [ENNReal.toReal_ofReal hExc] at hp
  exact hp

end SqrtDiffusion.NovemberGridPadding.SinglePath
