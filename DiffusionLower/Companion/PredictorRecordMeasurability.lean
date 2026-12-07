import DiffusionLower.Model.Basic
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgPrefix
import SqrtDiffusion.Algorithm.Execution.ApproxResidualProgram

/-!
# Natural full-data spaces for predictor seeds and residual records

All four original KL seed arrays and all three original residual fields are
retained bijectively. Exact contract: sec6_upper PASS, root release. These
spaces only expose the original finite/countable product coordinates.
-/

noncomputable section
open MeasureTheory
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution

namespace DiffusionLower.Companion.PredictorRecords

abbrev KLSeedsData (d : ℕ) (P : DirApproxParams) :=
  (Fin P.Jcov → Fin (P.J + 2) → Euc d) ×
    (ℕ → Fin P.J → Fin P.J → Euc d) ×
    (ℕ → Posterior.HullIndex P.J → Fin P.Jcov → Euc d) ×
    (Fin P.J → Fin (P.Nval + 1) → Euc d)

def klSeedsDataEquiv (d : ℕ) (P : DirApproxParams) :
    DirApproxV3KLSeeds P (Fin d) ≃ KLSeedsData d P where
  toFun r := (r.gauss, r.rounds, r.auxGauss, r.residual)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv _ := rfl

instance klSeedsSpace (d : ℕ) (P : DirApproxParams) :
    MeasurableSpace (DirApproxV3KLSeeds P (Fin d)) :=
  MeasurableSpace.comap (klSeedsDataEquiv d P) inferInstance

def klSeedsMeasurableEquiv (d : ℕ) (P : DirApproxParams) :
    DirApproxV3KLSeeds P (Fin d) ≃ᵐ KLSeedsData d P where
  toEquiv := klSeedsDataEquiv d P
  measurable_toFun := measurable_comap_iff.mp measurable_id
  measurable_invFun := measurable_comap_iff.mpr measurable_id

abbrev ResidualData (d J Nv : ℕ) :=
  (Fin J → Fin (Nv + 1) → Euc d) × (Fin J → Fin (Nv + 1) → Euc d) × ℝ

def residualDataEquiv (d J Nv : ℕ) :
    ApproxResidualRecord J Nv (Fin d) ≃ ResidualData d J Nv where
  toFun r := (r.mhat, r.dZ, r.statistic)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv r := by cases r; rfl
  right_inv _ := rfl

instance residualRecordSpace (d J Nv : ℕ) :
    MeasurableSpace (ApproxResidualRecord J Nv (Fin d)) :=
  MeasurableSpace.comap (residualDataEquiv d J Nv) inferInstance

def residualMeasurableEquiv (d J Nv : ℕ) :
    ApproxResidualRecord J Nv (Fin d) ≃ᵐ ResidualData d J Nv where
  toEquiv := residualDataEquiv d J Nv
  measurable_toFun := measurable_comap_iff.mp measurable_id
  measurable_invFun := measurable_comap_iff.mpr measurable_id

def zeroKLSeeds (d : ℕ) (P : DirApproxParams) : DirApproxV3KLSeeds P (Fin d) :=
  ⟨0, 0, 0, 0⟩

def zeroResidualRecord (d J Nv : ℕ) : ApproxResidualRecord J Nv (Fin d) :=
  ⟨0, 0, 0⟩

universe u
variable {d J Nv : ℕ} {P : DirApproxParams} {Ω : Type u} [MeasurableSpace Ω]

theorem klSeeds_data {r : Ω → DirApproxV3KLSeeds P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => klSeedsDataEquiv d P (r w)) := measurable_comap_iff.mp hr

@[fun_prop] theorem klSeeds_gauss {r : Ω → DirApproxV3KLSeeds P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).gauss) := (klSeeds_data hr).fst
@[fun_prop] theorem klSeeds_rounds {r : Ω → DirApproxV3KLSeeds P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).rounds) := (klSeeds_data hr).snd.fst
@[fun_prop] theorem klSeeds_auxGauss {r : Ω → DirApproxV3KLSeeds P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).auxGauss) := (klSeeds_data hr).snd.snd.fst
@[fun_prop] theorem klSeeds_residual {r : Ω → DirApproxV3KLSeeds P (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).residual) := (klSeeds_data hr).snd.snd.snd

@[fun_prop] theorem klSeeds_mk
    {gauss : Ω → Fin P.Jcov → Fin (P.J + 2) → Euc d}
    {rounds : Ω → ℕ → Fin P.J → Fin P.J → Euc d}
    {aux : Ω → ℕ → Posterior.HullIndex P.J → Fin P.Jcov → Euc d}
    {residual : Ω → Fin P.J → Fin (P.Nval + 1) → Euc d}
    (hg : Measurable gauss) (hr : Measurable rounds) (ha : Measurable aux)
    (hv : Measurable residual) :
    Measurable (fun w => (⟨gauss w, rounds w, aux w, residual w⟩ : DirApproxV3KLSeeds P (Fin d))) :=
  measurable_comap_iff.mpr (hg.prodMk (hr.prodMk (ha.prodMk hv)))

theorem residual_data {r : Ω → ApproxResidualRecord J Nv (Fin d)} (hr : Measurable r) :
    Measurable (fun w => residualDataEquiv d J Nv (r w)) := measurable_comap_iff.mp hr

@[fun_prop] theorem residual_mhat {r : Ω → ApproxResidualRecord J Nv (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).mhat) := (residual_data hr).fst
@[fun_prop] theorem residual_dZ {r : Ω → ApproxResidualRecord J Nv (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).dZ) := (residual_data hr).snd.fst
@[fun_prop] theorem residual_statistic {r : Ω → ApproxResidualRecord J Nv (Fin d)} (hr : Measurable r) :
    Measurable (fun w => (r w).statistic) := (residual_data hr).snd.snd

@[fun_prop] theorem residual_mk {mhat dZ : Ω → Fin J → Fin (Nv + 1) → Euc d}
    {statistic : Ω → ℝ} (hm : Measurable mhat) (hd : Measurable dZ) (hs : Measurable statistic) :
    Measurable (fun w => (⟨mhat w, dZ w, statistic w⟩ : ApproxResidualRecord J Nv (Fin d))) :=
  measurable_comap_iff.mpr (hm.prodMk (hd.prodMk hs))

end DiffusionLower.Companion.PredictorRecords
