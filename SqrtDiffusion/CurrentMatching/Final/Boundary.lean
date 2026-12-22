import SqrtDiffusion.CurrentMatching.Final.AnalysisInputs
import SqrtDiffusion.CurrentUpper.SourceHistoryKL
import SqrtDiffusion.Predictor.NovemberCausalPhysical

/-! Focused boundary receipts on the actual source instruction tree, causal
predictor cells, cap readout and zero-score-error history supplier. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.Predictor.NovemberCausal
variable {d N J q i : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- Forced fine selection retains exactly the paid cache call and does not
inspect the covariance bank, even when that bank is empty. -/
theorem forced_fine_selector (hi : i<N) (hf a sigma s : ℝ) (z : X)
    (hFine : capacity J i hi=0) (g g' : Fin q → X) :
    fixedPaidSelectorAt (J:=J) hi hf a sigma s z g=
      fixedPaidSelectorAt (J:=J) hi hf a sigma s z g' ∧
      ExactCalls 1 (fixedPaidSelectorAt (J:=J) hi hf a sigma s z g) := by
  constructor
  · simp only [fixedPaidSelectorAt,hFine,ite_true]
  · simpa only [hFine,ite_true] using fixedPaidSelectorAt_exactCalls (J:=J) hi hf a sigma s z g

theorem forced_fine_selector_run (hi : i<N) (hf a sigma s : ℝ) (z : X)
    (hFine : capacity J i hi=0) (g : Fin q → X) (score : ℝ → X → X) :
    (run score (fixedPaidSelectorAt (J:=J) hi hf a sigma s z g)).1=
      (0,SqrtDiffusion.Oracle.normalizedField score s z) ∧
      (run score (fixedPaidSelectorAt (J:=J) hi hf a sigma s z g)).2.length=1 := by
  refine ⟨?_,(forced_fine_selector hi hf a sigma s z hFine g g).2.run_length score⟩
  rw [fixedPaidSelectorAt_run]
  simp only [fixedSelectAt,hFine,ite_true]

theorem predictor_cell_seam {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : X) (oracle : ℕ → X → X) (j : ℕ)
    (hZero : m.time 0=0) (hStep : m.time (j+1)≠m.time j) :
    causalPoint m w z cache oracle j (m.time (j+1))=
      causalPoint m w z cache oracle (j+1) (m.time (j+1)) := by
  rw [causalPoint_right m w z cache oracle j hStep,
    causalPoint_left m w z cache oracle (j+1) hZero]

theorem source_cap_endpoint_tie (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (hm : 0<c.m) (hr : 2*c.r^2≤c.m) (score : ℝ → X → X)
    (w : c.NativeTape d N J q)
    (hTerminal : (SqrtDiffusion.Simulation.FiniteSeedIteration.run
      ((sourceProgramConfig c).rightAddressedStep hab hN hm hr score)
      (c.cap N J) (startTag w.1) w.2).1=terminal N) :
    (run score ((sourceNativeSampler c d N J q hab hN hm hr).program w)).1=
      Real.exp (-c.b) • (SqrtDiffusion.Simulation.FiniteSeedIteration.run
        ((sourceProgramConfig c).rightAddressedStep hab hN hm hr score)
        (c.cap N J) (startTag w.1) w.2).2 :=
  sourceNativeSampler_cap_tie c hab hN hm hr score w hTerminal

theorem zero_error_raw_history {S : SourceProbabilityCalibration}
    {prior : Measure X} [IsProbabilityMeasure prior] (P : SourceSiteProblem S d prior)
    (F : SourceKernelFamily P) (n : ℕ) (hZero : P.esc=0) :
    klDiv (P.scoreRawExactLaw n) (P.rawAuxiliaryLaw F n)=0 := by
  apply le_antisymm
  · have H := P.raw_history_KL F n
    simpa only [hZero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,zero_div,ENNReal.ofReal_zero] using H
  · exact zero_le

end SqrtDiffusion.CurrentMatching.Final
