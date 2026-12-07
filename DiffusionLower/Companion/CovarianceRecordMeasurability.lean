import DiffusionLower.Model.Basic
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgCov
import SqrtDiffusion.Algorithm.Execution.FiniteListMeasurable

/-!
# Natural full-data spaces for the actual covariance records

The eight covariance-run fields and five enclosing-record fields are retained
bijectively. In particular, the complete ordered evaluation list is not erased.
The spaces are the product pullbacks through these actual bijections, using
the existing coordinate-preserving query-list space.

Exact statement review: sec6_upper, PASS; coordinator release: root,
2026-10-18. Existing `MomentDataMeasurable` supplies the same full-data pattern.
-/

noncomputable section
open MeasureTheory
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution

namespace DiffusionLower.Companion.CovarianceRecords

abbrev CovarianceData (d J : ℕ) :=
  Euc d × (Fin J → Euc d) × (Fin J → Euc d) × (Fin J → Euc d) ×
    (Fin J → Euc d) × (Fin J → Euc d) × ℝ × List (Oracle.ScoreEvaluation (ι := Fin d))

def covarianceDataEquiv (d J : ℕ) : Tests.CovarianceRun (ι := Fin d) J ≃ CovarianceData d J where
  toFun r := (r.anchor, r.plusPoints, r.minusPoints, r.plusEstimates, r.minusEstimates,
    r.probes, r.statistic, r.evaluations)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
    p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv _ := rfl

instance covarianceRunSpace (d J : ℕ) : MeasurableSpace (Tests.CovarianceRun (ι := Fin d) J) :=
  MeasurableSpace.comap (covarianceDataEquiv d J) inferInstance

def covarianceMeasurableEquiv (d J : ℕ) : Tests.CovarianceRun (ι := Fin d) J ≃ᵐ CovarianceData d J where
  toEquiv := covarianceDataEquiv d J
  measurable_toFun := measurable_comap_iff.mp measurable_id
  measurable_invFun := measurable_comap_iff.mpr measurable_id

abbrev CovRecordData (d J : ℕ) :=
  ℝ × Euc d × Euc d × (Fin J → Euc d × Euc d) × Tests.CovarianceRun (ι := Fin d) J

def covRecordDataEquiv (d J : ℕ) : DirApproxV3CovRecord J (Fin d) ≃ CovRecordData d J where
  toFun r := (r.time, r.point, r.center, r.seeds, r.run)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv _ := rfl

instance covRecordSpace (d J : ℕ) : MeasurableSpace (DirApproxV3CovRecord J (Fin d)) :=
  MeasurableSpace.comap (covRecordDataEquiv d J) inferInstance

def covRecordMeasurableEquiv (d J : ℕ) : DirApproxV3CovRecord J (Fin d) ≃ᵐ CovRecordData d J where
  toEquiv := covRecordDataEquiv d J
  measurable_toFun := measurable_comap_iff.mp measurable_id
  measurable_invFun := measurable_comap_iff.mpr measurable_id

/-- Explicit observation fallbacks, never substituted for a completed record. -/
def zeroCovarianceRun (d J : ℕ) : Tests.CovarianceRun (ι := Fin d) J :=
  ⟨0, 0, 0, 0, 0, 0, 0, []⟩

def zeroCovRecord (d J : ℕ) : DirApproxV3CovRecord J (Fin d) :=
  ⟨0, 0, 0, 0, zeroCovarianceRun d J⟩

universe u
variable {d J : ℕ} {Ω : Type u} [MeasurableSpace Ω]

theorem covariance_data {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun a => covarianceDataEquiv d J (r a)) := measurable_comap_iff.mp hr

@[fun_prop] theorem covariance_anchor {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun a => (r a).anchor) := (covariance_data hr).fst
@[fun_prop] theorem covariance_plusPoints {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun a => (r a).plusPoints) := (covariance_data hr).snd.fst
@[fun_prop] theorem covariance_minusPoints {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun a => (r a).minusPoints) := (covariance_data hr).snd.snd.fst
@[fun_prop] theorem covariance_plusEstimates {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun a => (r a).plusEstimates) := (covariance_data hr).snd.snd.snd.fst
@[fun_prop] theorem covariance_minusEstimates {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun a => (r a).minusEstimates) := (covariance_data hr).snd.snd.snd.snd.fst
@[fun_prop] theorem covariance_probes {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun a => (r a).probes) := (covariance_data hr).snd.snd.snd.snd.snd.fst
@[fun_prop] theorem covariance_statistic {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun a => (r a).statistic) := (covariance_data hr).snd.snd.snd.snd.snd.snd.fst
@[fun_prop] theorem covariance_evaluations {r : Ω → Tests.CovarianceRun (ι := Fin d) J} (hr : Measurable r) :
    Measurable (fun a => (r a).evaluations) := (covariance_data hr).snd.snd.snd.snd.snd.snd.snd

@[fun_prop] theorem covariance_mk {anchor : Ω → Euc d}
    {plusPoints minusPoints plusEstimates minusEstimates probes : Ω → Fin J → Euc d}
    {statistic : Ω → ℝ} {evaluations : Ω → List (Oracle.ScoreEvaluation (ι := Fin d))}
    (ha : Measurable anchor) (hpp : Measurable plusPoints) (hmp : Measurable minusPoints)
    (hpe : Measurable plusEstimates) (hme : Measurable minusEstimates) (hp : Measurable probes)
    (hs : Measurable statistic) (he : Measurable evaluations) :
    Measurable (fun a => (⟨anchor a, plusPoints a, minusPoints a, plusEstimates a,
      minusEstimates a, probes a, statistic a, evaluations a⟩ : Tests.CovarianceRun (ι := Fin d) J)) :=
  measurable_comap_iff.mpr (ha.prodMk (hpp.prodMk (hmp.prodMk
    (hpe.prodMk (hme.prodMk (hp.prodMk (hs.prodMk he)))))))

theorem covRecord_data {r : Ω → DirApproxV3CovRecord J (Fin d)} (hr : Measurable r) :
    Measurable (fun a => covRecordDataEquiv d J (r a)) := measurable_comap_iff.mp hr

@[fun_prop] theorem covRecord_time {r : Ω → DirApproxV3CovRecord J (Fin d)} (hr : Measurable r) :
    Measurable (fun a => (r a).time) := (covRecord_data hr).fst
@[fun_prop] theorem covRecord_point {r : Ω → DirApproxV3CovRecord J (Fin d)} (hr : Measurable r) :
    Measurable (fun a => (r a).point) := (covRecord_data hr).snd.fst
@[fun_prop] theorem covRecord_center {r : Ω → DirApproxV3CovRecord J (Fin d)} (hr : Measurable r) :
    Measurable (fun a => (r a).center) := (covRecord_data hr).snd.snd.fst
@[fun_prop] theorem covRecord_seeds {r : Ω → DirApproxV3CovRecord J (Fin d)} (hr : Measurable r) :
    Measurable (fun a => (r a).seeds) := (covRecord_data hr).snd.snd.snd.fst
@[fun_prop] theorem covRecord_run {r : Ω → DirApproxV3CovRecord J (Fin d)} (hr : Measurable r) :
    Measurable (fun a => (r a).run) := (covRecord_data hr).snd.snd.snd.snd

@[fun_prop] theorem covRecord_mk {time : Ω → ℝ} {point center : Ω → Euc d}
    {seeds : Ω → Fin J → Euc d × Euc d} {r : Ω → Tests.CovarianceRun (ι := Fin d) J}
    (ht : Measurable time) (hp : Measurable point) (hc : Measurable center)
    (hs : Measurable seeds) (hr : Measurable r) :
    Measurable (fun a => (⟨time a, point a, center a, seeds a, r a⟩ : DirApproxV3CovRecord J (Fin d))) :=
  measurable_comap_iff.mpr (ht.prodMk (hp.prodMk (hc.prodMk (hs.prodMk hr))))

end DiffusionLower.Companion.CovarianceRecords
