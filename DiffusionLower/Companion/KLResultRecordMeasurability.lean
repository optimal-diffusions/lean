import DiffusionLower.Companion.CovarianceRecordMeasurability
import DiffusionLower.Companion.PredictorRecordMeasurability
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgStep
import SqrtDiffusion.Algorithm.Execution.CoarseDataMeasurable

/-!
# Natural full-data spaces for the literal forward-KL coarse result

Four distinct prefix tags and every payload are retained by a sum bijection.
The complete coarse result retains all six fields by a product bijection.
Contract: sec6_upper independent PASS, coordinator root release.
-/
noncomputable section
open MeasureTheory
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution

namespace DiffusionLower.Companion.KLResultRecords
open CovarianceRecords PredictorRecords

abbrev PrefixStartData (d : ℕ) (P : DirApproxParams) := Euc d × DirApproxV3CovRecord P.Jcov (Fin d)
abbrev PrefixLaterData (d : ℕ) (P : DirApproxParams) :=
  Euc d × DirApproxV3CovRecord P.Jcov (Fin d) × List (DirApproxV3KLEulerRecord P (Fin d))
abbrev PrefixData (d : ℕ) (P : DirApproxParams) :=
  PrefixStartData d P ⊕ (PrefixLaterData d P ⊕ (PrefixLaterData d P ⊕ PrefixLaterData d P))

def prefixDataEquiv (d : ℕ) (P : DirApproxParams) :
    DirApproxV3KLPrefixResult P (Fin d) ≃ PrefixData d P where
  toFun
    | .startRejected c r => .inl (c, r)
    | .eulerRejected c r rs => .inr (.inl (c, r, rs))
    | .klRejected c r rs => .inr (.inr (.inl (c, r, rs)))
    | .ready c r rs => .inr (.inr (.inr (c, r, rs)))
  invFun
    | .inl (c, r) => .startRejected c r
    | .inr (.inl (c, r, rs)) => .eulerRejected c r rs
    | .inr (.inr (.inl (c, r, rs))) => .klRejected c r rs
    | .inr (.inr (.inr (c, r, rs))) => .ready c r rs
  left_inv r := by cases r <;> rfl
  right_inv r := by rcases r with r | r | r | r <;> rfl

instance prefixResultSpace (d : ℕ) (P : DirApproxParams) :
    MeasurableSpace (DirApproxV3KLPrefixResult P (Fin d)) :=
  MeasurableSpace.comap (prefixDataEquiv d P) inferInstance

def prefixMeasurableEquiv (d : ℕ) (P : DirApproxParams) :
    DirApproxV3KLPrefixResult P (Fin d) ≃ᵐ PrefixData d P where
  toEquiv := prefixDataEquiv d P
  measurable_toFun := measurable_comap_iff.mp measurable_id
  measurable_invFun := by
    apply measurable_comap_iff.mpr
    simpa only [Equiv.self_comp_symm] using (measurable_id : Measurable (id : PrefixData d P → _))

instance residualOptionSpace (d J Nv : ℕ) :
    MeasurableSpace (Option (ApproxResidualRecord J Nv (Fin d))) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0,0} (ApproxResidualRecord J Nv (Fin d))) inferInstance

abbrev CoarseData (d : ℕ) (P : DirApproxParams) :=
  DirApproxV3KLPrefixResult P (Fin d) × List (DirApproxV3RoundRecord P (Fin d)) ×
    CoarseStored P.J (Fin d) × Bool × Option (ApproxResidualRecord P.J P.Nval (Fin d)) × Bool

def coarseDataEquiv (d : ℕ) (P : DirApproxParams) :
    DirApproxV3KLCoarseResult P (Fin d) ≃ CoarseData d P where
  toFun r := (r.prefixResult, r.rounds, r.stored, r.loopPassed, r.residual, r.accepted)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv _ := rfl

instance coarseResultSpace (d : ℕ) (P : DirApproxParams) :
    MeasurableSpace (DirApproxV3KLCoarseResult P (Fin d)) :=
  MeasurableSpace.comap (coarseDataEquiv d P) inferInstance

def coarseMeasurableEquiv (d : ℕ) (P : DirApproxParams) :
    DirApproxV3KLCoarseResult P (Fin d) ≃ᵐ CoarseData d P where
  toEquiv := coarseDataEquiv d P
  measurable_toFun := measurable_comap_iff.mp measurable_id
  measurable_invFun := measurable_comap_iff.mpr measurable_id

def zeroPrefixResult (d : ℕ) (P : DirApproxParams) : DirApproxV3KLPrefixResult P (Fin d) :=
  .startRejected 0 (zeroCovRecord d P.Jcov)
def zeroCoarseResult (d : ℕ) (P : DirApproxParams) : DirApproxV3KLCoarseResult P (Fin d) :=
  ⟨zeroPrefixResult d P, [], none, false, none, false⟩

universe u
variable {d : ℕ} {P : DirApproxParams} {Ω : Type u} [MeasurableSpace Ω]

theorem prefix_start {cache : Ω → Euc d} {c0 : Ω → DirApproxV3CovRecord P.Jcov (Fin d)}
    (hc : Measurable cache) (h0 : Measurable c0) :
    Measurable (fun w => DirApproxV3KLPrefixResult.startRejected (P := P) (cache w) (c0 w)) :=
  measurable_comap_iff.mpr (measurable_inl.comp (hc.prodMk h0))

theorem prefix_euler {cache : Ω → Euc d} {c0 : Ω → DirApproxV3CovRecord P.Jcov (Fin d)}
    {cs : Ω → List (DirApproxV3KLEulerRecord P (Fin d))}
    (hc : Measurable cache) (h0 : Measurable c0) (hs : Measurable cs) :
    Measurable (fun w => DirApproxV3KLPrefixResult.eulerRejected (cache w) (c0 w) (cs w)) :=
  measurable_comap_iff.mpr (measurable_inr.comp (measurable_inl.comp (hc.prodMk (h0.prodMk hs))))

theorem prefix_kl {cache : Ω → Euc d} {c0 : Ω → DirApproxV3CovRecord P.Jcov (Fin d)}
    {cs : Ω → List (DirApproxV3KLEulerRecord P (Fin d))}
    (hc : Measurable cache) (h0 : Measurable c0) (hs : Measurable cs) :
    Measurable (fun w => DirApproxV3KLPrefixResult.klRejected (cache w) (c0 w) (cs w)) :=
  measurable_comap_iff.mpr (measurable_inr.comp (measurable_inr.comp
    (measurable_inl.comp (hc.prodMk (h0.prodMk hs)))))

theorem prefix_ready {cache : Ω → Euc d} {c0 : Ω → DirApproxV3CovRecord P.Jcov (Fin d)}
    {cs : Ω → List (DirApproxV3KLEulerRecord P (Fin d))}
    (hc : Measurable cache) (h0 : Measurable c0) (hs : Measurable cs) :
    Measurable (fun w => DirApproxV3KLPrefixResult.ready (cache w) (c0 w) (cs w)) :=
  measurable_comap_iff.mpr (measurable_inr.comp (measurable_inr.comp
    (measurable_inr.comp (hc.prodMk (h0.prodMk hs)))))

theorem prefix_cache {r : Ω → DirApproxV3KLPrefixResult P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).cache) := by
  have h : Measurable (fun p : PrefixData d P => p.elim Prod.fst
      (fun q => q.elim Prod.fst (fun t => t.elim Prod.fst Prod.fst))) :=
    measurable_fst.sumElim (measurable_fst.sumElim (measurable_fst.sumElim measurable_fst))
  convert h.comp ((prefixMeasurableEquiv d P).measurable.comp hr) using 1
  funext w
  dsimp only [Function.comp_def]
  cases r w <;> rfl

theorem prefix_isReady {r : Ω → DirApproxV3KLPrefixResult P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).isReady) := by
  have h : Measurable (fun p : PrefixData d P => p.elim (fun _ => false)
      (fun q => q.elim (fun _ => false) (fun t => t.elim (fun _ => false) (fun _ => true)))) :=
    measurable_const.sumElim (measurable_const.sumElim (measurable_const.sumElim measurable_const))
  convert h.comp ((prefixMeasurableEquiv d P).measurable.comp hr) using 1
  funext w
  dsimp only [Function.comp_def]
  cases r w <;> rfl

theorem residual_some {J Nv : ℕ} {r : Ω → ApproxResidualRecord J Nv (Fin d)} (hr : Measurable r) :
    Measurable (fun w => some (r w)) := measurable_comap_iff.mpr (measurable_inl.comp hr)

theorem coarse_data {r : Ω → DirApproxV3KLCoarseResult P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => coarseDataEquiv d P (r w)) := measurable_comap_iff.mp hr
@[fun_prop] theorem coarse_prefix {r : Ω → DirApproxV3KLCoarseResult P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).prefixResult) := (coarse_data hr).fst
@[fun_prop] theorem coarse_rounds {r : Ω → DirApproxV3KLCoarseResult P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).rounds) := (coarse_data hr).snd.fst
@[fun_prop] theorem coarse_stored {r : Ω → DirApproxV3KLCoarseResult P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).stored) := (coarse_data hr).snd.snd.fst
@[fun_prop] theorem coarse_loopPassed {r : Ω → DirApproxV3KLCoarseResult P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).loopPassed) := (coarse_data hr).snd.snd.snd.fst
@[fun_prop] theorem coarse_residual {r : Ω → DirApproxV3KLCoarseResult P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).residual) := (coarse_data hr).snd.snd.snd.snd.fst
@[fun_prop] theorem coarse_accepted {r : Ω → DirApproxV3KLCoarseResult P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).accepted) := (coarse_data hr).snd.snd.snd.snd.snd

theorem coarse_mk {pr : Ω → DirApproxV3KLPrefixResult P (Fin d)}
    {rounds : Ω → List (DirApproxV3RoundRecord P (Fin d))} {stored : Ω → CoarseStored P.J (Fin d)}
    {passed accepted : Ω → Bool} {res : Ω → Option (ApproxResidualRecord P.J P.Nval (Fin d))}
    (hp : Measurable pr) (hr : Measurable rounds) (hst : Measurable stored)
    (hb : Measurable passed) (hres : Measurable res) (ha : Measurable accepted) :
    Measurable (fun w => (⟨pr w, rounds w, stored w, passed w, res w, accepted w⟩ :
      DirApproxV3KLCoarseResult P (Fin d))) :=
  measurable_comap_iff.mpr (hp.prodMk (hr.prodMk (hst.prodMk (hb.prodMk (hres.prodMk ha)))))

end DiffusionLower.Companion.KLResultRecords
