import SqrtDiffusion.CurrentMatching.PredictorFamily
import DiffusionLower.Companion.ProgramOneCoinMeasurability
import SqrtDiffusion.Simulation.PhysicalTimeNestedProgram
import SqrtDiffusion.Simulation.PhysicalTimeNestedMeasurable

/-! Raw-prefix measurability of the physical damped one-coin corrector.
Both its full stored record and its rejection fallback are preserved. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.OneCoin
namespace SqrtDiffusion.CurrentMatching
open DiffusionLower.Companion OneCoinRecords
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ (Fin d)
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

private def physicalRecordAdvance (eta alpha t u : ℝ) (gt gu : E) (q : StepSeed d)
    (inner : Record d) (value : E) : Record d :=
  let w := PhysicalTime.weightScale eta alpha t u * ⟪value,q.2⟫
  (gt+PhysicalTime.damping alpha (t-u) • (inner.1-gu)+
    Real.sqrt (PhysicalTime.variance eta alpha (t-u)) • q.2,
    1+w*inner.2.1,w::inner.2.2.1,inner.2.2.2.1+1,inner.2.2.2.2++[(u,inner.1)])

private theorem physicalRecordAdvance_measurable (eta alpha : ℝ)
    {t u : Ω → ℝ} {gt gu : Ω → E} {q : Ω → StepSeed d}
    {rec : Ω → Record d} {value : Ω → E} (ht : Measurable t) (hu : Measurable u)
    (hgt : Measurable gt) (hgu : Measurable gu) (hq : Measurable q)
    (hr : Measurable rec) (hv : Measurable value) :
    Measurable (fun w => physicalRecordAdvance eta alpha (t w) (u w) (gt w) (gu w) (q w) (rec w) (value w)) := by
  have hs : Measurable (fun w => PhysicalTime.weightScale eta alpha (t w) (u w)) := by
    unfold PhysicalTime.weightScale
    exact ((measurable_const.mul ((ht.mul (ht.sub hu)).sqrt)).mul
      ((PhysicalTime.measurable_damping alpha).comp (ht.sub hu))).div
      (((PhysicalTime.measurable_variance eta alpha).comp (ht.sub hu)).sqrt)
  have hw := hs.mul (hv.inner hq.snd)
  exact ((hgt.add (((PhysicalTime.measurable_damping alpha).comp (ht.sub hu)).smul
    (hr.fst.sub hgu))).add ((((PhysicalTime.measurable_variance eta alpha).comp
      (ht.sub hu)).sqrt).smul hq.snd)).prodMk
      ((measurable_const.add (hw.mul hr.snd.fst)).prodMk
        ((measurable_finiteList_cons hw hr.snd.snd.fst).prodMk
          ((hr.snd.snd.snd.fst.add_const 1).prodMk
            (list_snoc hr.snd.snd.snd.snd (hu.prodMk hr.fst)))))

/-- The actual physical skeleton has measurable observations for arbitrary
reply prefixes, jointly in the external label, guide, and skeleton seed. -/
theorem physicalSkeleton_family (m : ℕ)
    (drift : Ω → ℝ → E → ScoreProgram (Fin d) E)
    (hd : ProgramMeasurability.FamilyMeasurable
      (fun p : Ω × (ℝ × E) => drift p.1 p.2.1 p.2.2) 0)
    (eta alpha : ℝ) (gamma : Ω → ℝ → E)
    (hg : Measurable (fun p : Ω × ℝ => gamma p.1 p.2))
    {leaf : Ω → E} {t : Ω → ℝ} {q : Ω → Fin m → StepSeed d}
    (hl : Measurable leaf) (ht : Measurable t) (hq : Measurable q) :
    ProgramMeasurability.FamilyMeasurable (fun a =>
      PhysicalTime.skeletonOracle d (drift a) eta alpha (gamma a) (leaf a) (t a) (List.ofFn (q a)))
      (zeroRecord d) := by
  induction m generalizing t with
  | zero =>
    exact ProgramMeasurability.done _
      (((hg.comp (measurable_id.prodMk ht)).add
        ((((PhysicalTime.measurable_variance eta alpha).comp ht).sqrt).smul hl)).prodMk
          (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const))))
  | succ m ih =>
    let u : Ω → ℝ := fun a => t a*(1-(gaussianCoin ((q a) 0).1)^2)
    have hu : Measurable u := ht.mul (measurable_const.sub
      ((measurable_gaussianCoin.comp ((measurable_pi_apply 0).comp hq).fst).pow_const 2))
    have htail : Measurable (fun a (i : Fin m) => q a i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hq
    have hp := ih hu htail
    have hdr := hd.precomp (measurable_fst.prodMk
      ((hu.comp measurable_fst).prodMk (measurable_snd.fst : Measurable (fun p : Ω × Record d => p.2.1))))
    have hm : Measurable (fun p : (Ω × Record d) × E =>
        physicalRecordAdvance eta alpha (t p.1.1) (u p.1.1) (gamma p.1.1 (t p.1.1))
          (gamma p.1.1 (u p.1.1)) (q p.1.1 0) p.1.2 p.2) :=
      physicalRecordAdvance_measurable eta alpha (ht.comp measurable_fst.fst)
        (hu.comp measurable_fst.fst)
        ((hg.comp (measurable_id.prodMk ht)).comp measurable_fst.fst)
        ((hg.comp (measurable_id.prodMk hu)).comp measurable_fst.fst)
        (((measurable_pi_apply 0).comp hq).comp measurable_fst.fst) measurable_fst.snd measurable_snd
    simpa only [List.ofFn_succ,PhysicalTime.skeletonOracle,u,physicalRecordAdvance,
      PhysicalTime.referenceDraw,PhysicalTime.referenceMean,Function.comp_def] using
      ProgramMeasurability.bind _ _ (zeroRecord d) (zeroRecord d) hp
        (ProgramMeasurability.map _ _ 0 (zeroRecord d) hdr hm)

/-- Both the single acceptance coin and its independent fallback preserve
joint arbitrary-reply measurability of the literal physical corrector. -/
theorem physicalExecute_family (m : ℕ)
    (drift : Ω → ℝ → E → ScoreProgram (Fin d) E)
    (hd : ProgramMeasurability.FamilyMeasurable
      (fun p : Ω × (ℝ × E) => drift p.1 p.2.1 p.2.2) 0)
    (eta alpha : ℝ) (gamma : Ω → ℝ → E)
    (hg : Measurable (fun p : Ω × ℝ => gamma p.1 p.2))
    {t : Ω → ℝ} {q : Ω → Seed d m} (ht : Measurable t) (hq : Measurable q) :
    ProgramMeasurability.FamilyMeasurable (fun a =>
      PhysicalTime.executeOracle d m (drift a) eta alpha (t a) (gamma a) (q a)) (zeroExecution d) := by
  have hy : Measurable (fun a => gamma a (t a)+
      Real.sqrt (PhysicalTime.variance eta alpha (t a)) • (q a).2.2.2) :=
    (hg.comp (measurable_id.prodMk ht)).add
      ((((PhysicalTime.measurable_variance eta alpha).comp ht).sqrt).smul hq.snd.snd.snd)
  have hp := physicalSkeleton_family m drift hd eta alpha gamma hg hq.snd.fst ht hq.fst
  have hm := execution_update (hq.snd.snd.fst.comp measurable_fst)
    (hy.comp measurable_fst) (measurable_snd : Measurable (Prod.snd : Ω × Record d → Record d))
  have hyes := ProgramMeasurability.map _ _ (zeroRecord d) (zeroExecution d) hp hm
  have hno : ProgramMeasurability.FamilyMeasurable (d:=d) (fun a => ScoreProgram.done
      (false,gamma a (t a)+Real.sqrt (PhysicalTime.variance eta alpha (t a)) • (q a).2.2.2,1,[],0,[]))
      (zeroExecution d) :=
    ProgramMeasurability.done _ (measurable_const.prodMk (hy.prodMk
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))))
  have hguard := (measurableSet_valid m t (fun a => (q a).1) ht hq.fst).inter
    (measurableSet_gaussianCoinValid.preimage hq.snd.snd.fst)
  simpa only [PhysicalTime.executeOracle,executionUpdate,Function.comp_def,
    Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq] using
    ProgramMeasurability.ite (zeroExecution d) hguard hyes hno

end SqrtDiffusion.CurrentMatching
