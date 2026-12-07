import SqrtDiffusion.Algorithm.Execution.DispatchFreshKernel
import SqrtDiffusion.Algorithm.Execution.DispatchMeasureComposition

/-! # Literal fresh Gaussian bind equations for the independently constructed kernel -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory ProbabilityTheory Execution ScoreProgram ShiftedGrid
variable {c : Parameters.Constants} {data : Parameters.ProblemData}
variable (schedule : Parameters.ExactSchedule c data) (shift : ℝ)
variable (hx0 : 0 ≤ shift) (hx1 : shift ≤ schedule.hC)
variable (Cstar : ℝ)
variable (score : ℝ → ExactControllerValue data → ExactControllerValue data)
variable (hscore : Measurable (Function.uncurry score))
local notation "g" => exactGrid schedule shift hx0 hx1
local notation "P" => ExactPotentialAddress schedule shift hx0 hx1
local notation "C" => ExactCoarsePrefixAddress schedule shift hx0 hx1
local notation "M" => ExactControllerMemory schedule shift hx0 hx1
local notation "R" => DispatchFullRecord schedule shift hx0 hx1
local notation "T" => List (ScoreEvent (Fin data.d))
local notation "CP" => CoarsePreparedResult schedule.common.J (Fin data.d)
local notation "Seed" => CoarseSeed schedule.common.J (Fin data.d)
local notation "A" => schedule.common.localAllowance

include hscore in
theorem measurable_dispatchLocalSeedRun_fixed (a : C) (d : M) :
    Measurable (dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score a d) := by
  simpa only [Function.comp_def, id_eq] using
    (measurable_dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score hscore a).comp
      ((measurable_const (a := d)).prodMk measurable_id)

include hscore in
theorem freshCoarseLocalKernel_apply (a : C) (d : M) :
    freshCoarseLocalKernel schedule shift hx0 hx1 Cstar score a d =
      (coarseSeedLaw schedule.common.J).map
        (fun seed => (d, dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score a d seed)) := by
  have hm := measurable_fst.prodMk (measurable_dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score hscore a)
  unfold freshCoarseLocalKernel
  rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

theorem freshCoarseContinuation_apply (a : C) (vs : List P) (next : Kernel M R) [IsMarkovKernel next]
    (d : M) (out : CP × T) :
    freshCoarseContinuation schedule shift hx0 hx1 a vs next (d,out) =
      if out.1.2.2.1 = true then Measure.dirac (dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs d out)
      else (next ((d.reserve ((g).coarseInclusion a) A).reject a)).map
        (dispatchPrependRecord schedule shift hx0 hx1 a out) := by
  classical
  unfold freshCoarseContinuation
  rw [Kernel.piecewise_apply]
  simp only [Set.mem_ofPred_eq]
  split_ifs with h
  · exact Kernel.deterministic_apply _ _
  · rw [Kernel.map_apply _ (measurable_dispatchPrependRecord a measurable_fst.snd measurable_snd),
      Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_prod,
      Measure.map_map (measurable_dispatchPrependRecord a measurable_fst.snd measurable_snd)
        measurable_prodMk_left]
    rfl

include hscore in
/-- The next fresh kernel is evaluated only after the actual local test returned false. -/
theorem freshCoarseStepKernel_apply (a : C) (vs : List P) (next : Kernel M R) [IsMarkovKernel next]
    (d : M) :
    freshCoarseStepKernel schedule shift hx0 hx1 Cstar score a vs next d =
      (coarseSeedLaw schedule.common.J).bind (fun seed =>
        let out := dispatchLocalSeedRun schedule shift hx0 hx1 Cstar score a d seed
        if out.1.2.2.1 = true then Measure.dirac (dispatchCoarseReadyRecord schedule shift hx0 hx1 a vs d out)
        else (next ((d.reserve ((g).coarseInclusion a) A).reject a)).map
          (dispatchPrependRecord schedule shift hx0 hx1 a out)) := by
  rw [freshCoarseStepKernel, Kernel.comp_apply, freshCoarseLocalKernel_apply schedule shift hx0 hx1 Cstar score hscore]
  rw [dispatch_bind_map _ _
    ((measurable_const (a := d)).prodMk (measurable_dispatchLocalSeedRun_fixed schedule shift hx0 hx1 Cstar score hscore a d))
    _ (Kernel.measurable _)]
  congr 1
  funext seed
  exact freshCoarseContinuation_apply schedule shift hx0 hx1 a vs next d _

end SqrtDiffusion.Algorithm
