import SqrtDiffusion.Algorithm.NovemberGridActualPredictorTapeBudget
import SqrtDiffusion.Algorithm.NovemberGridPaidClockArithmetic

/-! Apply one marginal MSE bound to the exact cache and shifted fields in
the actual paid-tape error theorem. No MSE is assumed under the law of an
adaptive query or on the complement of a near-equilibrium set. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal

namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J : ℕ} {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

omit [Fintype ι] in
theorem learnedTapeData_scoreClocks_mem
    {a b η c : ℝ} (hab : a < b) (hN : 0 < N)
    (s : Site N) (j : Level J) (hAllowed : Allowed N J s.val j.val)
    (hη : 0 ≤ η) (hc : 0 ≤ c) {m Jp r : ℕ}
    (hm : 0 < m) (hJp : 0 < Jp) (hr : 2*r^2 ≤ m) (hmargin : c*η*(m : ℝ) ≤ 1)
    (learned : ℝ × V → V) :
    let clock := uniformClock a b s
    let h := step ((b-a)/(N:ℝ)) j.val
    let data := learnedTapeData (J := Jp) clock h η c hm hr learned
    clock ∈ Icc a b ∧ ∀ i : Fin (fullHorizonPaidCount m Jp), data.queriedLevel i.val ∈ Icc a b :=
  selectedDyadicPaidScoreClocks_mem hab hN hAllowed.2.2 hη hc hm hJp hmargin

theorem learnedTapeData_scoreMSE_le
    (prior : Measure V) [IsProbabilityMeasure prior] (learned : ℝ × V → V)
    {a b η c : ℝ} (hab : a < b) (hN : 0 < N)
    (s : Site N) (j : Level J) (hAllowed : Allowed N J s.val j.val)
    (hη : 0 ≤ η) (hc : 0 ≤ c) {m Jp r : ℕ}
    (hm : 0 < m) (hJp : 0 < Jp) (hr : 2*r^2 ≤ m) (hmargin : c*η*(m : ℝ) ≤ 1)
    (err : ℝ≥0∞) (hMSE : ∀ u ∈ Icc a b,
      (∫⁻ z, learnedErrorSq prior learned u z ∂Channel.outputLaw prior u) ≤ err) :
    let clock := uniformClock a b s
    let h := step ((b-a)/(N:ℝ)) j.val
    let data := learnedTapeData (J := Jp) clock h η c hm hr learned
    let mse := fun u => ∫⁻ z, learnedErrorSq prior learned u z ∂Channel.outputLaw prior u
    mse clock ≤ err ∧ ∀ i : Fin (fullHorizonPaidCount m Jp), mse (data.queriedLevel i.val) ≤ err := by
  dsimp only
  obtain ⟨hs,hi⟩ := learnedTapeData_scoreClocks_mem hab hN s j hAllowed hη hc hm hJp hr hmargin learned
  exact ⟨hMSE _ hs, fun i => hMSE _ (hi i)⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath
