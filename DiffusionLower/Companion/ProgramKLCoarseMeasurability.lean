import DiffusionLower.Companion.ProgramKLStageMeasurability
import DiffusionLower.Companion.ProgramGridMeasurability

/-! # Literal forward-KL prefix, finite loop, and complete coarse family

All source branches retain their actual returned records. The loop stores the
rejected round too. No field, law, test accuracy or successful guard premise
is used. Exact contract: independent sec6_upper PASS, root release.
-/
noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory
open scoped Classical
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution
namespace DiffusionLower.Companion.ProgramMeasurability
open CovarianceRecords PredictorRecords KLResultRecords
universe u
variable {d : ℕ} {P : DirApproxParams} {Ω : Type u} [MeasurableSpace Ω]

theorem klPrefixAfterStart (P : DirApproxParams) (s h : ℝ)
    {z cache : Ω → Euc d} {sd : Ω → DirApproxV3KLSeeds P (Fin d)}
    {c0 : Ω → DirApproxV3CovRecord P.Jcov (Fin d)}
    (hz : Measurable z) (hc : Measurable cache) (hsd : Measurable sd) (h0 : Measurable c0) :
    FamilyMeasurable (fun w => dirApproxV3KLPrefixAfterStart P s h (z w) (sd w) (cache w) (c0 w))
      (zeroPrefixResult d P) := by
  have hp := klEulerBlock P s h hz hc hsd
  have hm : Measurable (fun w : Ω × (Bool × List (DirApproxV3KLEulerRecord P (Fin d))) =>
      if w.2.1 then
        if dirApproxV3KLAccept P h (z w.1) (cache w.1) (c0 w.1) w.2.2 then
          DirApproxV3KLPrefixResult.ready (cache w.1) (c0 w.1) w.2.2
        else .klRejected (cache w.1) (c0 w.1) w.2.2
      else .eulerRejected (cache w.1) (c0 w.1) w.2.2) :=
    Measurable.ite (measurable_snd.fst (measurableSet_singleton true))
      (Measurable.ite ((klAccept P h (hz.comp measurable_fst) (hc.comp measurable_fst)
        (h0.comp measurable_fst) measurable_snd.snd) (measurableSet_singleton true))
        (prefix_ready (hc.comp measurable_fst) (h0.comp measurable_fst) measurable_snd.snd)
        (prefix_kl (hc.comp measurable_fst) (h0.comp measurable_fst) measurable_snd.snd))
      (prefix_euler (hc.comp measurable_fst) (h0.comp measurable_fst) measurable_snd.snd)
  exact map _ _ (false, []) (zeroPrefixResult d P) hp hm

theorem klPrefix (P : DirApproxParams) (s h : ℝ)
    {z : Ω → Euc d} {sd : Ω → DirApproxV3KLSeeds P (Fin d)}
    (hz : Measurable z) (hsd : Measurable sd) :
    FamilyMeasurable (fun w => dirApproxV3KLPrefixProgram P s h (z w) (sd w))
      (zeroPrefixResult d P) := by
  let A := Ω × Euc d
  let B := A × DirApproxV3CovRecord P.Jcov (Fin d)
  have hzA : Measurable (fun w : A => z w.1) := hz.comp measurable_fst
  have hsdA : Measurable (fun w : A => sd w.1) := hsd.comp measurable_fst
  have hcA : Measurable (Prod.snd : A → Euc d) := measurable_snd
  have hcov := covarianceAntithetic (time := fun _ : A => s) (a := fun _ => P.a)
    measurable_const measurable_const hzA hcA (klDirs hsdA 0)
  have hyes := klPrefixAfterStart P s h (hzA.comp measurable_fst)
    (hcA.comp measurable_fst) (hsdA.comp measurable_fst) (measurable_snd : Measurable (Prod.snd : B → _))
  have hno := done (d := d) (zeroPrefixResult d P)
    (prefix_start (hcA.comp measurable_fst) (measurable_snd : Measurable (Prod.snd : B → _)))
  have hguard : MeasurableSet {w : B | approxAccepts w.2.run.statistic P.κmom P.L = true} :=
    (accepts (covariance_statistic (covRecord_run measurable_snd))
      measurable_const measurable_const) (measurableSet_singleton true)
  have hnext := ite (zeroPrefixResult d P) hguard hyes hno
  simpa only [dirApproxV3KLPrefixProgram, Function.comp_def, Set.mem_ofPred_eq] using
    bind _ _ 0 (zeroPrefixResult d P) (cache (s := fun _ : Ω => s) measurable_const hz)
    (bind _ _ (zeroCovRecord d P.Jcov) (zeroPrefixResult d P) hcov hnext)

def zeroLoopResult (d : ℕ) (P : DirApproxParams) : DirApproxV3LoopResult P (Fin d) := (false, none, [])

theorem klLoopJoint (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
    {z cache : Ω → Euc d} {sd : Ω → DirApproxV3KLSeeds P (Fin d)}
    (hz : Measurable z) (hc : Measurable cache) (hsd : Measurable sd) (n k0 : ℕ) :
    FamilyMeasurable (fun w : Ω × CoarseStored P.J (Fin d) =>
      dirApproxV3KLLoopProgram P hJ s h (z w.1) (cache w.1) (sd w.1) n k0 w.2)
      (zeroLoopResult d P) := by
  induction n generalizing k0 with
  | zero => exact done _ (measurable_const.prodMk (measurable_snd.prodMk measurable_const))
  | succ n ih =>
    let A := Ω × CoarseStored P.J (Fin d)
    let B := A × CoarseArray P.J (Fin d)
    let C := B × (Bool × List (DirApproxV3AuxRecord P.Jcov P.J (Fin d)))
    have hzA : Measurable (fun w : A => z w.1) := hz.comp measurable_fst
    have hcA : Measurable (fun w : A => cache w.1) := hc.comp measurable_fst
    have hrounds : Measurable (fun w : A => (sd w.1).rounds k0) :=
      ((measurable_pi_apply k0).comp (klSeeds_rounds hsd)).comp measurable_fst
    have hp := roundData hJ s h P.a hzA hcA measurable_snd hrounds
    have haux := klAuxBlock P hJ s h (hzA.comp measurable_fst) (hcA.comp measurable_fst)
      (measurable_snd : Measurable (Prod.snd : B → _))
      (((measurable_pi_apply k0).comp (klSeeds_auxGauss hsd)).comp measurable_fst.fst)
    have ht := (ih (k0 + 1)).precomp
      (measurable_fst.fst.fst.prodMk (measurable_someCoarse
        (measurable_fst.snd : Measurable (fun w : C => w.1.2))))
    have hcons : Measurable (fun w : C × DirApproxV3LoopResult P (Fin d) =>
        (w.2.1, w.2.2.1, (w.1.1.2, w.1.2) :: w.2.2.2)) :=
      measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
        (measurable_finiteList_cons (measurable_fst.fst.snd.prodMk measurable_fst.snd)
          measurable_snd.snd.snd))
    have hyes := map _ _ (zeroLoopResult d P) (zeroLoopResult d P) ht hcons
    have hno : FamilyMeasurable (d := d) (fun w : C => ScoreProgram.done
        (false, some w.1.2, [(w.1.2, w.2)])) (zeroLoopResult d P) :=
      done _ (measurable_const.prodMk ((measurable_someCoarse measurable_fst.snd).prodMk
        (measurable_finiteList_cons (measurable_fst.snd.prodMk measurable_snd) measurable_const)))
    have hnext := ite (zeroLoopResult d P)
      (measurable_snd.fst (measurableSet_singleton true)) hyes hno
    simpa only [dirApproxV3KLLoopProgram, Function.comp_def, Set.mem_preimage, Set.mem_singleton_iff] using
      bind _ _ (0 : CoarseArray P.J (Fin d)) (zeroLoopResult d P) hp
      (bind _ _ (false, []) (zeroLoopResult d P) haux hnext)

theorem klLoop (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
    {z cache : Ω → Euc d} {sd : Ω → DirApproxV3KLSeeds P (Fin d)}
    {previous : Ω → CoarseStored P.J (Fin d)}
    (hz : Measurable z) (hc : Measurable cache) (hsd : Measurable sd) (hp : Measurable previous)
    (n k0 : ℕ) :
    FamilyMeasurable (fun w => dirApproxV3KLLoopProgram P hJ s h (z w) (cache w) (sd w) n k0 (previous w))
      (zeroLoopResult d P) :=
  (klLoopJoint P hJ s h hz hc hsd n k0).precomp (measurable_id.prodMk hp)

/-- The complete actual coarse program, retaining every rejected-stage payload,
stored update, auxiliary record and optional residual record. -/
theorem klCoarse (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
    {z : Ω → Euc d} {sd : Ω → DirApproxV3KLSeeds P (Fin d)}
    (hz : Measurable z) (hsd : Measurable sd) :
    FamilyMeasurable (fun w => dirApproxV3KLCoarseProgram P hJ hNv s h (z w) (sd w))
      (zeroCoarseResult d P) := by
  let A := Ω × DirApproxV3KLPrefixResult P (Fin d)
  let B := A × DirApproxV3LoopResult P (Fin d)
  have hzA : Measurable (fun w : A => z w.1) := hz.comp measurable_fst
  have hcA : Measurable (fun w : A => w.2.cache) := prefix_cache measurable_snd
  have hsdA : Measurable (fun w : A => sd w.1) := hsd.comp measurable_fst
  have hloop := klLoop P hJ s h (previous := fun _ : A => none) hzA hcA hsdA measurable_const P.K 0
  have hres := residual hJ hNv s h P.a (hzA.comp measurable_fst) (hcA.comp measurable_fst)
    (measurable_snd.snd.fst : Measurable (fun w : B => w.2.2.1))
    ((klSeeds_residual hsdA).comp measurable_fst)
  have hm : Measurable (fun w : B × ApproxResidualRecord P.J P.Nval (Fin d) =>
      (⟨w.1.1.2, w.1.2.2.2, w.1.2.2.1, true, some w.2,
        approxAccepts w.2.statistic P.κres P.ε⟩ : DirApproxV3KLCoarseResult P (Fin d))) :=
    coarse_mk measurable_fst.fst.snd measurable_fst.snd.snd.snd measurable_fst.snd.snd.fst
      measurable_const (residual_some measurable_snd)
      (accepts (residual_statistic measurable_snd) measurable_const measurable_const)
  have hyes := map _ _ (zeroResidualRecord d P.J P.Nval) (zeroCoarseResult d P) hres hm
  have hno : FamilyMeasurable (d := d) (fun w : B => ScoreProgram.done
      (⟨w.1.2, w.2.2.2, w.2.2.1, false, none, false⟩ : DirApproxV3KLCoarseResult P (Fin d)))
      (zeroCoarseResult d P) :=
    done _ (coarse_mk measurable_fst.snd measurable_snd.snd.snd measurable_snd.snd.fst
      measurable_const measurable_const measurable_const)
  have hnext := ite (zeroCoarseResult d P)
    (measurable_snd.fst (measurableSet_singleton true)) hyes hno
  have hready := bind _ _ (zeroLoopResult d P) (zeroCoarseResult d P) hloop hnext
  have hfailed : FamilyMeasurable (d := d) (fun w : A => ScoreProgram.done
      (⟨w.2, [], none, false, none, false⟩ : DirApproxV3KLCoarseResult P (Fin d)))
      (zeroCoarseResult d P) :=
    done _ (coarse_mk measurable_snd measurable_const measurable_const
      measurable_const measurable_const measurable_const)
  have hcontinuation := ite (zeroCoarseResult d P)
    ((prefix_isReady (measurable_snd : Measurable (Prod.snd : A → _)))
      (measurableSet_singleton true)) hready hfailed
  have hall := bind _ _ (zeroPrefixResult d P) (zeroCoarseResult d P) (klPrefix P s h hz hsd) hcontinuation
  convert hall using 1
  funext w
  unfold dirApproxV3KLCoarseProgram
  congr 1
  funext pr
  cases pr <;>
    simp only [DirApproxV3KLPrefixResult.isReady, DirApproxV3KLPrefixResult.cache,
      Set.mem_preimage, Set.mem_singleton_iff, Bool.false_eq_true,
      ite_false, ite_true, Function.comp_def]

end DiffusionLower.Companion.ProgramMeasurability
