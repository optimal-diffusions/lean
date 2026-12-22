import SqrtDiffusion.CurrentMatching.AuxiliaryFamily
import SqrtDiffusion.CurrentMatching.SamplerTapes
import SqrtDiffusion.Published20261204.AppendixLLiteralUniform
import DiffusionLower.Model.PositiveQueries

/-! The concrete upper samplers expose genuine standard-Borel tapes and
measurable selectors on every arbitrary finite raw-reply prefix. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open SqrtDiffusion.Digestion SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
open SqrtDiffusion.Published20261204
namespace SqrtDiffusion.CurrentMatching
open DiffusionLower.Companion
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000

structure Operational {d : ℕ} (A : CountedSampler d) : Prop where
  standardBorel : @StandardBorelSpace A.Tape A.tapeMeasurable
  family : letI := A.tapeMeasurable
    ProgramMeasurability.FamilyMeasurable A.program 0

theorem nativeCountedSamplerRight_operational {d N J q : ℕ} (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) :
    Operational (c.nativeCountedSamplerRight d N J q hab hN hm hr) :=
  ⟨nativeTape_standardBorel c d N J q,nativeProgramRight_family c hab hN hm hr⟩

theorem trueUncutCountedSampler_operational (d k : ℕ) (uInit : ℝ) (clock : ℕ → ℝ × ℝ) :
    Operational (trueUncutCountedSampler d k uInit clock) :=
  ⟨trueUncutTape_standardBorel d k,trueUncutCountedSampler_family d k uInit clock⟩

theorem appendixLLiteralNumericMain_operational (p : Parameters) (d : ℕ) :
    Operational (appendixLLiteralNumericMain p d) := by
  classical
  unfold appendixLLiteralNumericMain
  dsimp only
  split_ifs with h
  · exact nativeCountedSamplerRight_operational _ h.1 h.2.1 h.2.2.1 h.2.2.2
  · exact ⟨inferInstance,ProgramMeasurability.done 0 measurable_const⟩

namespace PositiveProgram
open DiffusionLower ScoreProgramBridge
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem nextQuery_pos (p : Program d) : 0 < (nextQuery p).1 := by
  cases p with
  | done x => norm_num [nextQuery]
  | call q next => exact Real.exp_pos _

/-- Every typed score instruction has positive physical variance; the
compiler's inactive default (1,0) is positive as well. No dummy substitution
or change to any active query is needed. -/
def algorithm (p : Ω → Program d) (hp : PrefixMeasurable p) :
    DiffusionLower.Algorithm Ω (PositiveQuery d) (Euc d) (Euc d) where
  query n w r := ⟨nextQuery (resume (p w) n r),nextQuery_pos _⟩
  stop n w r := finished (resume (p w) n r)
  out n w r := returned (resume (p w) n r)
  measurable_query n := (hp.query n).subtype_mk
  measurable_stop := hp.stop
  measurable_out := hp.out

theorem halts (p : Ω → Program d) (hp : PrefixMeasurable p)
    (score : Field d) (w : Ω) :
    (algorithm p hp).Halts (fun q => score q.val.1 q.val.2) w := by
  change (ScoreProgramBridge.algorithm p hp).Halts score.onQueries w
  exact ScoreProgramBridge.halts p hp score w

theorem result_eq (p : Ω → Program d) (hp : PrefixMeasurable p)
    (score : Field d) (w : Ω) :
    (algorithm p hp).result (fun q => score q.val.1 q.val.2) w = (ScoreProgram.run score (p w)).1 := by
  change (ScoreProgramBridge.algorithm p hp).result score.onQueries w = _
  exact ScoreProgramBridge.result_eq p hp score w

theorem queryCount_eq (p : Ω → Program d) (hp : PrefixMeasurable p)
    (score : Field d) (w : Ω) :
    (algorithm p hp).queryCount (fun q => score q.val.1 q.val.2) w =
      ((ScoreProgram.run score (p w)).2.length : ℝ≥0∞) := by
  change (ScoreProgramBridge.algorithm p hp).queryCount score.onQueries w = _
  exact ScoreProgramBridge.queryCount_eq p hp score w

end PositiveProgram
end SqrtDiffusion.CurrentMatching
