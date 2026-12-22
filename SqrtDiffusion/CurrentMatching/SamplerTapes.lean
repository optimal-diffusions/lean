import SqrtDiffusion.CurrentMatching.NativeFamily
import SqrtDiffusion.Published20261204.UncutCCDRChain
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Standard-Borel proofs for the actual primary and uncapped auxiliary
random tapes, without replacing or encoding any random input. -/
noncomputable section
open MeasureTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.CCDR
namespace SqrtDiffusion.CurrentMatching
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000

theorem rawVisitSeed_standardBorel (d q : ℕ) : StandardBorelSpace (RawVisitSeed d q) := by
  infer_instance

theorem correctorSeed_standardBorel (d m : ℕ) : StandardBorelSpace (OneCoin.Seed d m) := by
  infer_instance

theorem addressedRowSeed_standardBorel (c : ProgramConfig) (d N J q : ℕ) :
    StandardBorelSpace (AddressedRowSeed c d N J q) := by
  infer_instance

theorem nativeTape_standardBorel (c : ProgramConfig) (d N J q : ℕ) :
    StandardBorelSpace (c.NativeTape d N J q) := by
  infer_instance

theorem factorTape_standardBorel (d : ℕ) : StandardBorelSpace (FactorTape d) := by
  infer_instance

theorem countSeed_standardBorel (A : Type*) [MeasurableSpace A] [StandardBorelSpace A] :
    StandardBorelSpace (CountSeed A) := by
  infer_instance

theorem uncutAttemptTape_standardBorel (d : ℕ) : StandardBorelSpace (UncutAttemptTape d) := by
  infer_instance

theorem uncutRowTape_standardBorel (d : ℕ) : StandardBorelSpace (UncutRowTape d) := by
  infer_instance

theorem trueUncutTape_standardBorel (d k : ℕ) : StandardBorelSpace (TrueUncutTape d k) := by
  infer_instance

end SqrtDiffusion.CurrentMatching
