import DiffusionLower.Companion.OneCoinRecordMeasurability
import DiffusionLower.Companion.ProgramMeasurability

/-! # Raw-prefix families for the literal one-coin interpreter

The joint drift premise is itself raw-prefix measurability, not measurability
under any fixed score. The concrete corrector discharges it separately.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace Classical
namespace DiffusionLower.Companion.ProgramMeasurability
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.OneCoin OneCoinRecords
universe u
variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem oneCoinSkeleton (m : ℕ)
    (drift : Ω → ℝ → E d → ScoreProgram (Fin d) (E d))
    (hd : FamilyMeasurable (fun p : Ω × (ℝ × E d) => drift p.1 p.2.1 p.2.2) 0)
    (eta : ℝ) {x leaf : Ω → E d} {t : Ω → ℝ} {q : Ω → Fin m → StepSeed d}
    (hx : Measurable x) (hl : Measurable leaf) (ht : Measurable t) (hq : Measurable q) :
    FamilyMeasurable (fun a => skeletonOracle d (drift a) eta (x a) (leaf a) (t a) (List.ofFn (q a)))
      (zeroRecord d) := by
  induction m generalizing t with
  | zero =>
    exact done _ ((hx.add (((ht.const_mul (2 * eta)).sqrt).smul hl)).prodMk
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const))))
  | succ m ih =>
    let u : Ω → ℝ := fun a => t a * (1 - (gaussianCoin ((q a) 0).1)^2)
    have hu : Measurable u := ht.mul (measurable_const.sub
      ((measurable_gaussianCoin.comp ((measurable_pi_apply 0).comp hq).fst).pow_const 2))
    have htail : Measurable (fun a (i : Fin m) => q a i.succ) :=
      Measurable.of_eval fun (i : Fin m) => (measurable_pi_apply i.succ).comp hq
    have hp := ih hu htail
    have hdr := hd.precomp (measurable_fst.prodMk
      ((hu.comp measurable_fst).prodMk (measurable_snd.fst : Measurable (fun p : Ω × Record d => p.2.1))))
    have hm : Measurable (fun p : (Ω × Record d) × E d =>
        skeletonUpdate eta (t p.1.1) (u p.1.1) (q p.1.1 0) p.1.2 p.2) :=
      skeleton_update measurable_const (ht.comp measurable_fst.fst) (hu.comp measurable_fst.fst)
        (((measurable_pi_apply 0).comp hq).comp measurable_fst.fst) measurable_fst.snd measurable_snd
    simpa only [List.ofFn_succ, skeletonOracle, u, skeletonUpdate, Function.comp_def] using
      bind _ _ (zeroRecord d) (zeroRecord d) hp
        (map _ _ 0 (zeroRecord d) hdr hm)

theorem oneCoinExecute (m : ℕ)
    (drift : Ω → ℝ → E d → ScoreProgram (Fin d) (E d))
    (hd : FamilyMeasurable (fun p : Ω × (ℝ × E d) => drift p.1 p.2.1 p.2.2) 0)
    (eta : ℝ) {t : Ω → ℝ} {x : Ω → E d} {q : Ω → Seed d m}
    (ht : Measurable t) (hx : Measurable x) (hq : Measurable q) :
    FamilyMeasurable (fun a => executeOracle d m (drift a) eta (t a) (x a) (q a))
      (zeroExecution d) := by
  have hy : Measurable (fun a => x a + Real.sqrt (2 * eta * t a) • (q a).2.2.2) :=
    hx.add ((ht.const_mul (2 * eta)).sqrt.smul hq.snd.snd.snd)
  have hp := oneCoinSkeleton m drift hd eta hx hq.snd.fst ht hq.fst
  have hm := execution_update (hq.snd.snd.fst.comp measurable_fst)
    (hy.comp measurable_fst) (measurable_snd : Measurable (Prod.snd : Ω × Record d → Record d))
  have hyes := map _ _ (zeroRecord d) (zeroExecution d) hp hm
  have hno : FamilyMeasurable (d := d) (fun a => ScoreProgram.done
      (false, x a + Real.sqrt (2 * eta * t a) • (q a).2.2.2, 1, [], 0, [])) (zeroExecution d) :=
    done _ (measurable_const.prodMk (hy.prodMk
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))))
  have hguard := (measurableSet_valid m t (fun a => (q a).1) ht hq.fst).inter
    (measurableSet_gaussianCoinValid.preimage hq.snd.snd.fst)
  simpa only [executeOracle, executionUpdate, Function.comp_def, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq] using ite (zeroExecution d) hguard hyes hno

/-- Stronger joint endpoint form permits actual endpoint feedback at each
subdivision without any fixed-score execution shortcut. -/
theorem oneCoinSubdivisionJoint (M k : ℕ)
    (drift : Ω → ℝ → E d → ScoreProgram (Fin d) (E d))
    (hd : FamilyMeasurable (fun p : Ω × (ℝ × E d) => drift p.1 p.2.1 p.2.2) 0)
    (eta delta : ℝ) {a : Ω → ℝ} {q : Ω → Fin k → Seed d M}
    (ha : Measurable a) (hq : Measurable q) :
    FamilyMeasurable (fun p : Ω × E d =>
      executeSubdivisionOracle d M k (drift p.1) eta delta (a p.1) p.2 (q p.1))
      (zeroSubdivision d) := by
  induction k generalizing a with
  | zero => exact done _ (measurable_snd.prodMk measurable_const)
  | succ k ih =>
    have hshift : FamilyMeasurable (fun p : (Ω × E d) × (ℝ × E d) =>
        drift p.1.1 (a p.1.1 + p.2.1) p.2.2) 0 :=
      hd.precomp (measurable_fst.fst.prodMk
        (((ha.comp measurable_fst.fst).add measurable_snd.fst).prodMk measurable_snd.snd))
    have hhead := oneCoinExecute M (fun p : Ω × E d => fun u y => drift p.1 (a p.1 + u) y)
      hshift eta (measurable_const : Measurable (fun _ : Ω × E d => delta)) measurable_snd
      (((measurable_pi_apply 0).comp hq).comp measurable_fst)
    have htail := ih (ha.add_const delta)
      (Measurable.of_eval fun (i : Fin k) => (measurable_pi_apply i.succ).comp hq)
    have htail' := htail.precomp
      (measurable_fst.fst.prodMk (measurable_snd.snd.fst :
        Measurable (fun p : (Ω × E d) × (Bool × Record d) => p.2.2.1)))
    have hm := subdivision_cons (measurable_fst.snd :
      Measurable (fun p : ((Ω × E d) × (Bool × Record d)) × SubdivisionResult d => p.1.2)) measurable_snd
    simpa only [executeSubdivisionOracle, List.ofFn_succ, executeSubdivisionListOracle, Function.comp_def] using
      bind _ _ (zeroExecution d) (zeroSubdivision d) hhead
        (map _ _ (zeroSubdivision d) (zeroSubdivision d) htail' hm)

theorem oneCoinSubdivision (M k : ℕ)
    (drift : Ω → ℝ → E d → ScoreProgram (Fin d) (E d))
    (hd : FamilyMeasurable (fun p : Ω × (ℝ × E d) => drift p.1 p.2.1 p.2.2) 0)
    (eta delta : ℝ) {a : Ω → ℝ} {x : Ω → E d} {q : Ω → Fin k → Seed d M}
    (ha : Measurable a) (hx : Measurable x) (hq : Measurable q) :
    FamilyMeasurable (fun p => executeSubdivisionOracle d M k (drift p) eta delta (a p) (x p) (q p))
      (zeroSubdivision d) :=
  (oneCoinSubdivisionJoint M k drift hd eta delta ha hq).precomp (measurable_id.prodMk hx)

end DiffusionLower.Companion.ProgramMeasurability
