import DiffusionLower.Companion.CachedStateSimulation
import SqrtDiffusion.Algorithm.Execution.DispatchMeasureComposition

/-!
# The original metadata-preserving round from a fresh private seed row

The seed law is fixed before the prior and score. Both unused probability
factors are integrated out explicitly. These are local identities for every
record, with no reachable-state or desired global-law premise.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace DiffusionLower.Companion.SeededSourceKernel

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.DirectApprox
open SeededAdaptiveProgram CachedStateSimulation
attribute [local irreducible] SqrtDiffusion.Algorithm.V3ClaimAWire.corrProg

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
local notation "S" => T.S data sched

def rowLaw : Measure (Row T data sched) :=
  (V3Sampler.seedLaw S).prod (cν T data sched)

instance : IsProbabilityMeasure (rowLaw T data sched) := by
  unfold rowLaw
  infer_instance

variable (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) (hscore : Measurable (Function.uncurry score)) (N : ℕ)

include hscore in
theorem measurable_sourceCorrector :
    Measurable (fun p : Rec S × CΩ T data sched =>
      (run score (corrProg T data sched score p.1.cur (p.1.z, p.1.sd) p.2)).1) := by
  have hg : Measurable (fun p : Rec S × CΩ T data sched => ((p.1.z, p.1.sd), p.2)) :=
    (((measurable_recz S).comp measurable_fst).prodMk
      ((measurable_recsd S).comp measurable_fst)).prodMk measurable_snd
  have h : Measurable (fun p : (Rec S × CΩ T data sched) × Item =>
      (run score (corrProg T data sched score p.2 (p.1.1.z, p.1.1.sd) p.1.2)).1) := by
    apply measurable_from_prod_countable_left
    intro c
    exact (measurable_corrProg_out (T := T) (data := data) (sched := sched) score hscore c).comp hg

  exact h.comp (measurable_id.prodMk ((measurable_cur S).comp measurable_fst))

include hprior hscore in
theorem measurable_sourceStep :
    Measurable (Function.uncurry (sourceStep T data sched prior score N)) := by
  have hready : Measurable (fun p : Rec S × Row T data sched =>
      readyG S prior score N (readyKey S p.1) (p.1.z, p.2.1)) :=
    (measurable_readyFun S prior hprior score hscore N).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hcorr : Measurable (fun p : Rec S × Row T data sched =>
      corrRec S p.1 (run score (corrProg T data sched score p.1.cur
        (p.1.z, p.1.sd) p.2.2)).1) :=
    (measurable_corrRec S).comp (measurable_fst.prodMk
      ((measurable_sourceCorrector T data sched score hscore).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have h : Measurable (fun p : (Rec S × Row T data sched) × ℕ =>
      match p.2 with
      | 1 => readyG S prior score N (readyKey S p.1.1) (p.1.1.z, p.1.2.1)
      | 2 => corrRec S p.1.1 (run score (corrProg T data sched score p.1.1.cur
          (p.1.1.z, p.1.1.sd) p.1.2.2)).1
      | 3 => haltImpl S p.1.1
      | _ => p.1.1) := by
    apply measurable_from_prod_countable_left
    intro ph
    match ph with
    | 0 => exact measurable_fst
    | 1 => exact hready
    | 2 => exact hcorr
    | 3 => exact (measurable_haltImpl S).comp measurable_fst
    | _ + 4 => exact measurable_fst
  exact h.comp (measurable_id.prodMk ((measurable_phase S).comp measurable_fst))

include hprior hscore in
theorem sourceStep_law
    (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax) (r : Rec S) :
    (rowLaw T data sched).map (sourceStep T data sched prior score N r) =
      stepKernel S prior score N tf (corrKc T data sched score) false r := by
  let _ : ScoreMeasurable (T.S data sched) score := ⟨hscore⟩
  rw [stepKernel, kernelOfCountable_apply]
  match hp : r.phase with
  | 0 =>
    have he : sourceStep T data sched prior score N r = fun _ => r := by
      funext row
      simp only [sourceStep, hp]
    rw [he]
    simp only [Measure.map_const, measure_univ, one_smul, stepFam, Kernel.id_apply]
  | 1 =>
    have he : sourceStep T data sched prior score N r =
        fun row => readyG S prior score N (readyKey S r) (r.z, row.1) := by
      funext row
      simp only [sourceStep, hp]
    rw [he]
    simp only [stepFam, readyKernel]
    rw [drawThen_apply _ _ (measurable_readyFun S prior hprior score hscore N), Kernel.const_apply]
    have hm : Measurable (fun sd => readyG S prior score N (readyKey S r) (r.z, sd)) :=
      (measurable_readyFun S prior hprior score hscore N).comp
        (measurable_prodMk_left (x := r))
    change (rowLaw T data sched).map ((fun sd => readyG S prior score N
      (readyKey S r) (r.z, sd)) ∘ Prod.fst) = _
    rw [← Measure.map_map hm measurable_fst]
    simp [rowLaw]
  | 2 =>
    have he : sourceStep T data sched prior score N r = fun row =>
        corrRec S r (run score (corrProg T data sched score r.cur (r.z, r.sd) row.2)).1 := by
      funext row
      simp only [sourceStep, hp]
    rw [he]
    simp only [stepFam, Bool.false_eq_true, ite_false, corrImpl]
    rw [kernelOfCountable_apply, drawThen_apply _ _ (measurable_corrRec S)]
    have hm : Measurable (fun ω => (run score (corrProg T data sched score r.cur (r.z, r.sd) ω)).1) :=
      (measurable_sourceCorrector T data sched score hscore).comp (measurable_prodMk_left (x := r))
    have hc : Measurable (corrRec S r) := (measurable_corrRec S).comp (measurable_prodMk_left (x := r))
    change (rowLaw T data sched).map ((fun ω => corrRec S r
      (run score (corrProg T data sched score r.cur (r.z, r.sd) ω)).1) ∘ Prod.snd) = _
    have hcm : Measurable (fun ω => corrRec S r
        (run score (corrProg T data sched score r.cur (r.z, r.sd) ω)).1) := hc.comp hm
    rw [← Measure.map_map hcm measurable_snd]
    simp only [rowLaw, Measure.map_snd_prod, measure_univ, one_smul]
    change (cν T data sched).map ((corrRec S r) ∘
      (fun ω => (run score (corrProg T data sched score r.cur (r.z, r.sd) ω)).1)) = _
    rw [← Measure.map_map hc hm]
    have hk := congrArg (fun K => K (r.z, r.sd))
      (corrCP_kernel (T := T) (data := data) (sched := sched) score hscore r.cur)
    rw [CorrectorProgs.kernel_apply] at hk
    change (cν T data sched).map (fun ω =>
      (run score (corrProg T data sched score r.cur (r.z, r.sd) ω)).1) = _ at hk
    rw [hk]
    rfl
  | 3 =>
    have he : sourceStep T data sched prior score N r = fun _ => haltImpl S r := by
      funext row
      simp only [sourceStep, hp]
    rw [he]
    simp only [Measure.map_const, measure_univ, one_smul, stepFam, Bool.false_eq_true,
      ite_false, haltImplK, Kernel.deterministic_apply]
  | _ + 4 =>
    have he : sourceStep T data sched prior score N r = fun _ => r := by
      funext row
      simp only [sourceStep, hp]
    rw [he]
    simp only [Measure.map_const, measure_univ, one_smul, stepFam, Kernel.id_apply]

end DiffusionLower.Companion.SeededSourceKernel
