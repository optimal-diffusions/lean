import SqrtDiffusion.Algorithm.DirectApprox.DirApproxSchedExists
import SqrtDiffusion.Parameters.DirApproxCompTests

/-! # Non-vacuity of the completeness hypotheses

`DirApproxCompBounds A`, `DirApproxCompExtra c` and `1 ≤ κ_mix` are compatible with the calibration
`DirApproxCalibration` (the existing `exists_calibration` of `DirApproxSchedExists`, applied to a base constant set
whose `C_{𝔏₁}` already exceeds `32 √C(2)`; all calibration conditions are lower bounds on `C_{𝔏₁}`, `C_{𝔏₂}`, ...).
`exists_comp_data` produces a `DirApproxSchedData` with all three (`d* = 1`: the coarse range is empty there, as for
`S0`; this only witnesses consistency of the hypotheses, not a non-empty coarse interval).
-/
open SqrtDiffusion.Parameters SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox.SchedExists
open SqrtDiffusion.Algorithm.Execution

namespace SqrtDiffusion.Algorithm.DirectApprox.CompExists
noncomputable section

/-- The base constants with `C_{𝔏₁}` above `32 √C(2)`. -/
def cBase : Constants :=
  { c00 with
    CL1 := max c00.CL1 (32 * Real.sqrt (Posterior.interpolationRemainderConstant 2))
    one_le_CL1 := c00.one_le_CL1.trans (le_max_left _ _) }

def cpolyN : ℕ := ⌈directCoarseResidualPrefactor⌉₊ + 2

theorem prefactor_le_cpoly : directCoarseResidualPrefactor ≤ 2 ^ (cpolyN - 1) := by
  have h1 : directCoarseResidualPrefactor ≤ (⌈directCoarseResidualPrefactor⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈directCoarseResidualPrefactor⌉₊ + 1 : ℕ) < 2 ^ (⌈directCoarseResidualPrefactor⌉₊ + 1) :=
    Nat.lt_two_pow_self
  have e : cpolyN - 1 = ⌈directCoarseResidualPrefactor⌉₊ + 1 := by unfold cpolyN; omega
  rw [e]
  have h3 : ((⌈directCoarseResidualPrefactor⌉₊ + 1 : ℕ) : ℝ) < ((2 ^ (⌈directCoarseResidualPrefactor⌉₊ + 1) : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h3
  have : (⌈directCoarseResidualPrefactor⌉₊ : ℝ) ≤ ((⌈directCoarseResidualPrefactor⌉₊ : ℝ) + 1) := by linarith
  linarith

def A1 : RetainedAnalysis :=
  { A0 X0 with
    Cres := 352
    Cpoly := cpolyN
    one_le_Cres := by norm_num
    two_le_Cpoly := by unfold cpolyN; omega }

theorem bounds1 : DirApproxAnalysisBounds A1 X0 where
  Kl_ge := bounds0.Kl_ge
  Kest_le := bounds0.Kest_le
  ml_ge := bounds0.ml_ge
  COmega_ge := bounds0.COmega_ge
  θ_le := bounds0.θ_le
  θ_le_fine := bounds0.θ_le_fine

theorem compBounds1 : DirApproxCompBounds A1 where
  CL_ge := by show (1 : ℝ) ≤ 11; norm_num
  Kest_ge := by show (1 : ℝ) ≤ 1; norm_num
  Cres_ge := by show 2 * (176 : ℝ) ≤ 352; norm_num
  Cpoly_ge := prefactor_le_cpoly

theorem compExtra_c3 : DirApproxCompExtra (c3 cBase A1 X0) := by
  have h1 : (preC cBase A1 X0).CL1 ≤ (c3 cBase A1 X0).CL1 :=
    (calibrateRetained_ge (preC cBase A1 X0) A1).2.2.trans (c3_CL1_ge_c1 cBase A1 X0)
  have h2 : cBase.CL1 ≤ (preC cBase A1 X0).CL1 := le_max_left _ _
  have h3 : 32 * Real.sqrt (Posterior.interpolationRemainderConstant 2) ≤ cBase.CL1 := le_max_right _ _
  unfold DirApproxCompExtra
  linarith

def sched1 : ReferenceSchedule (c3 cBase A1 X0) data0 where
  n0 := 1
  sqrt_dstar_le := by simp [data0]
  n0_le_dstar := by simp [data0]

/-- An inhabitant of `DirApproxSchedData` satisfying the completeness hypotheses. -/
def S1 : DirApproxSchedData where
  c := c3 cBase A1 X0
  data := data0
  sched := sched1
  A := A1
  X := X0
  cal := exists_calibration cBase A1 X0
  bounds := bounds1

theorem exists_comp_data :
    ∃ S : DirApproxSchedData, DirApproxCompBounds S.A ∧ DirApproxCompExtra S.c ∧ 1 ≤ S.X.κmix :=
  ⟨S1, compBounds1, compExtra_c3, le_rfl⟩

end
end SqrtDiffusion.Algorithm.DirectApprox.CompExists
