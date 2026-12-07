import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Concrete, separate direct and retained-reference schedules

These are numerical definitions from `main_upper_v2.tex` (1135–1150,
2089–2125). Range fields are input conditions, never analytic certificates.
Universal simultaneous compatibility and the prior/intrinsic-dimension
premises of the sampler remain separate obligations. Exact fine steps have
no startup; the positive dyadic startup is a coarse-only operation.
-/

noncomputable section

namespace SqrtDiffusion.Parameters

structure ProblemData where
  d : ℕ
  delta : ℝ
  xi : ℝ
  dstar : ℝ
  two_le_d : 2 ≤ d
  delta_pos : 0 < delta
  delta_le_one : delta ≤ 1
  xi_pos : 0 < xi
  xi_lt_quarter : xi < 1 / 4
  one_le_dstar : 1 ≤ dstar
  dstar_le_d : dstar ≤ d

/-- Named absolute choices. These elementary ranges do not assert compatibility. -/
structure Constants where
  CL1 : ℝ
  C0 : ℝ
  CT : ℝ
  Cclip : ℝ
  ca : ℝ
  CL2 : ℕ
  CW : ℕ
  Cloc : ℕ
  one_le_CL1 : 1 ≤ CL1
  one_le_C0 : 1 ≤ C0
  one_le_CT : 1 ≤ CT
  Cclip_pos : 0 < Cclip
  ca_pos : 0 < ca
  ca_lt_tenth : ca < 1 / 10
  one_le_CL2 : 1 ≤ CL2
  one_le_CW : 1 ≤ CW
  one_le_Cloc : 1 ≤ Cloc

/-- The constants are explicit data, never chosen from a starting point or time. -/
structure Common where
  constants : Constants
  problem : ProblemData

namespace Common

def L0 (p : Common) : ℝ := Real.log (p.problem.d / (Real.sqrt p.problem.delta * p.problem.xi))
def L1 (p : Common) : ℝ := p.constants.CL1 * p.L0
def L2 (p : Common) : ℝ := p.L1 ^ p.constants.CL2
def d1 (p : Common) : ℝ := p.problem.dstar + p.L1
def d2 (p : Common) : ℝ := p.L2 * p.d1
def J (p : Common) : ℕ := ⌈p.constants.C0 * p.L1⌉₊
def W (p : Common) : ℕ := ⌈p.d2 * p.L1 ^ p.constants.CW⌉₊
def T (p : Common) : ℝ := p.constants.CT * p.problem.d * p.W / p.problem.xi ^ 2
def uMin (p : Common) : ℝ := -(1 / 2) * Real.log p.T
def uMax (p : Common) : ℝ := -(1 / 2) * Real.log p.problem.delta
def localAllowance (p : Common) : ℝ := p.L1 ^ p.constants.Cloc
def anchorRadius (p : Common) : ℝ := Real.sqrt p.d2

theorem L0_pos (p : Common) : 0 < p.L0 := by
  apply Real.log_pos
  have hd : (2 : ℝ) ≤ p.problem.d := by exact_mod_cast p.problem.two_le_d
  have hs : 0 < Real.sqrt p.problem.delta := Real.sqrt_pos.2 p.problem.delta_pos
  have hs1 : Real.sqrt p.problem.delta ≤ 1 := by
    simpa using Real.sqrt_le_sqrt p.problem.delta_le_one
  apply (one_lt_div (mul_pos hs p.problem.xi_pos)).2
  have hm := mul_le_mul_of_nonneg_right hs1 p.problem.xi_pos.le
  linarith [p.problem.xi_lt_quarter]

theorem L1_pos (p : Common) : 0 < p.L1 :=
  mul_pos (lt_of_lt_of_le zero_lt_one p.constants.one_le_CL1) p.L0_pos

theorem L2_pos (p : Common) : 0 < p.L2 := pow_pos p.L1_pos _
theorem d1_pos (p : Common) : 0 < p.d1 := by
  have := p.L1_pos
  have := p.problem.one_le_dstar
  unfold d1
  linarith

theorem d2_pos (p : Common) : 0 < p.d2 := mul_pos p.L2_pos p.d1_pos

theorem J_pos (p : Common) : 0 < p.J :=
  Nat.ceil_pos.2 (mul_pos (lt_of_lt_of_le zero_lt_one p.constants.one_le_C0) p.L1_pos)

theorem J_bounds (p : Common) :
    p.constants.C0 * p.L1 ≤ (p.J : ℝ) ∧ (p.J : ℝ) < p.constants.C0 * p.L1 + 1 := by
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by
    have := p.L1_pos
    have := p.constants.one_le_C0
    positivity)⟩

theorem W_pos (p : Common) : 0 < p.W :=
  Nat.ceil_pos.2 (mul_pos p.d2_pos (pow_pos p.L1_pos _))

theorem W_bounds (p : Common) :
    p.d2 * p.L1 ^ p.constants.CW ≤ (p.W : ℝ) ∧
      (p.W : ℝ) < p.d2 * p.L1 ^ p.constants.CW + 1 := by
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by
    have := p.d2_pos
    have := p.L1_pos
    positivity)⟩

theorem T_pos (p : Common) : 0 < p.T := by
  have hd : (0 : ℝ) < p.problem.d := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) p.problem.two_le_d)
  exact div_pos (mul_pos (mul_pos (by linarith [p.constants.one_le_CT]) hd)
    (by exact_mod_cast p.W_pos)) (sq_pos_of_pos p.problem.xi_pos)

theorem one_lt_T (p : Common) : 1 < p.T := by
  have hd : (2 : ℝ) ≤ p.problem.d := by exact_mod_cast p.problem.two_le_d
  have hw : (1 : ℝ) ≤ p.W := by exact_mod_cast p.W_pos
  have hx0 := p.problem.xi_pos
  have hx1 : p.problem.xi < 1 := by linarith [p.problem.xi_lt_quarter]
  have hx2 : p.problem.xi ^ 2 < 1 := by nlinarith
  have hcd : (2 : ℝ) ≤ p.constants.CT * p.problem.d := by
    nlinarith [p.constants.one_le_CT]
  have hnum : (2 : ℝ) ≤ p.constants.CT * p.problem.d * p.W := by nlinarith
  exact (one_lt_div (sq_pos_of_pos hx0)).2 (by linarith)

theorem uMin_lt_uMax (p : Common) : p.uMin < p.uMax := by
  have hlog := Real.strictMonoOn_log p.problem.delta_pos p.T_pos
    (lt_of_le_of_lt p.problem.delta_le_one p.one_lt_T)
  unfold uMin uMax
  linarith

theorem localAllowance_pos (p : Common) : 0 < p.localAllowance := pow_pos p.L1_pos _
theorem anchorRadius_pos (p : Common) : 0 < p.anchorRadius := Real.sqrt_pos.2 p.d2_pos

end Common

/-- Local covariance tolerance, shared algebra only; the two fine scales stay distinct. -/
def localTolerance (L2 hF h : ℝ) : ℝ := 1 / (L2 ^ 4 * max h hF)

theorem localTolerance_pos {L2 hF h : ℝ} (hL : 0 < L2) (hf : 0 < hF) :
    0 < localTolerance L2 hF h := by
  unfold localTolerance
  have hm : 0 < max h hF := lt_of_lt_of_le hf (le_max_right _ _)
  positivity

theorem step_mul_localTolerance_le {L2 hF h : ℝ} (hL : 0 < L2) (hf : 0 < hF)
    (_hh : 0 < h) : h * localTolerance L2 hF h ≤ 1 / L2 ^ 4 := by
  have hm : 0 < max h hF := lt_of_lt_of_le hf (le_max_right _ _)
  have hpow : 0 < L2 ^ 4 := pow_pos hL _
  unfold localTolerance
  rw [mul_one_div]
  apply (div_le_div_iff₀ (mul_pos hpow hm) hpow).2
  nlinarith [le_max_left h hF]

theorem step_mul_localTolerance_eq {L2 hF h : ℝ} (hL : 0 < L2) (hh : 0 < h)
    (hf : hF ≤ h) : h * localTolerance L2 hF h = 1 / L2 ^ 4 := by
  simp only [localTolerance, max_eq_left hf]
  field_simp


/-- Direct exact-score schedule. Its fine steps have no startup. -/
structure ExactSchedule (constants : Constants) (problem : ProblemData) where

namespace ExactSchedule

variable {c : Constants} {data : ProblemData}

/-- The fixed absolute choices and the independent problem data, in that order. -/
def common (_p : ExactSchedule c data) : Common := ⟨c, data⟩

def hC (p : ExactSchedule c data) : ℝ := 1 / (p.common.L2 ^ 2 * Real.sqrt p.common.d2)
def hF (p : ExactSchedule c data) : ℝ := p.hC ^ 2
def eta (p : ExactSchedule c data) : ℝ := p.hC
def barH (p : ExactSchedule c data) (h : ℝ) : ℝ := max h p.hF
def tolerance (p : ExactSchedule c data) (h : ℝ) : ℝ := localTolerance p.common.L2 p.hF h
def epsilon (p : ExactSchedule c data) (h : ℝ) : ℝ := Real.sqrt (p.eta * p.tolerance h)
def clipRadius (p : ExactSchedule c data) (h : ℝ) : ℝ := p.common.constants.Cclip * p.epsilon h
/-- Used only for a coarse step `h > hF`; fine steps do not call it. -/
def coarseStartup (p : ExactSchedule c data) (h : ℝ) : ℝ := h / (2 : ℝ) ^ p.common.J
/-- Fine direct interpolation covers the whole interval without startup. -/
def fineStartup (_p : ExactSchedule c data) : ℝ := 0
/-- A direct fine step interpolates once on the whole interval. -/
def fineInterpolationIntervals (_p : ExactSchedule c data) : ℕ := 1

theorem hC_pos (p : ExactSchedule c data) : 0 < p.hC :=
  one_div_pos.2 (mul_pos (pow_pos p.common.L2_pos _) (Real.sqrt_pos.2 p.common.d2_pos))
theorem hF_pos (p : ExactSchedule c data) : 0 < p.hF := sq_pos_of_pos p.hC_pos
theorem eta_pos (p : ExactSchedule c data) : 0 < p.eta := p.hC_pos
theorem eta_eq_hC (p : ExactSchedule c data) : p.eta = p.hC := rfl
theorem hF_eq_hC_sq (p : ExactSchedule c data) : p.hF = p.hC ^ 2 := rfl
theorem barH_pos (p : ExactSchedule c data) (h : ℝ) : 0 < p.barH h :=
  lt_of_lt_of_le p.hF_pos (le_max_right _ _)
theorem tolerance_pos (p : ExactSchedule c data) (h : ℝ) : 0 < p.tolerance h :=
  localTolerance_pos p.common.L2_pos p.hF_pos

theorem epsilon_pos (p : ExactSchedule c data) (h : ℝ) : 0 < p.epsilon h :=
  Real.sqrt_pos.2 (mul_pos p.eta_pos (p.tolerance_pos h))
theorem epsilon_sq (p : ExactSchedule c data) (h : ℝ) :
    p.epsilon h ^ 2 = p.eta * p.tolerance h :=
  Real.sq_sqrt (mul_pos p.eta_pos (p.tolerance_pos h)).le

theorem clipRadius_pos (p : ExactSchedule c data) (h : ℝ) : 0 < p.clipRadius h :=
  mul_pos p.common.constants.Cclip_pos (p.epsilon_pos h)

theorem coarseStartup_pos (p : ExactSchedule c data) {h : ℝ} (hh : p.hF < h) :
    0 < p.coarseStartup h :=
  div_pos (lt_trans p.hF_pos hh) (by positivity)

theorem fineStartup_eq_zero (p : ExactSchedule c data) : p.fineStartup = 0 := rfl

theorem fineInterpolationIntervals_eq_one (p : ExactSchedule c data) :
    p.fineInterpolationIntervals = 1 := rfl

theorem step_mul_tolerance_le (p : ExactSchedule c data) {h : ℝ} (hh : 0 < h) :
    h * p.tolerance h ≤ 1 / p.common.L2 ^ 4 :=
  step_mul_localTolerance_le p.common.L2_pos p.hF_pos hh

theorem step_mul_tolerance_eq (p : ExactSchedule c data) {h : ℝ} (hh : 0 < h) (hf : p.hF ≤ h) :
    h * p.tolerance h = 1 / p.common.L2 ^ 4 :=
  step_mul_localTolerance_eq p.common.L2_pos hh hf

theorem fine_tolerance (p : ExactSchedule c data) {h : ℝ} (hh : h ≤ p.hF) :
    p.tolerance h = 1 / (p.common.L2 ^ 4 * p.hF) := by
  simp only [tolerance, localTolerance, max_eq_right hh]

end ExactSchedule

/-- Retained approximate/reference schedule, with its independent complexity parameter. -/
structure ReferenceSchedule (constants : Constants) (problem : ProblemData) where
  n0 : ℝ
  sqrt_dstar_le : Real.sqrt problem.dstar ≤ n0
  n0_le_dstar : n0 ≤ problem.dstar

namespace ReferenceSchedule

variable {c : Constants} {data : ProblemData}

/-- The reference schedule shares only the numerical input bundle, not its scales. -/
def common (_p : ReferenceSchedule c data) : Common := ⟨c, data⟩

def hC (p : ReferenceSchedule c data) : ℝ := 1 / ((p.n0 + p.common.L1) * p.common.L2 ^ 7)
def hF (p : ReferenceSchedule c data) : ℝ := 1 / (p.common.L2 ^ 4 * p.common.d2)
def eta (p : ReferenceSchedule c data) : ℝ := (p.n0 + p.common.L1) / p.common.d2
def barH (p : ReferenceSchedule c data) (h : ℝ) : ℝ := max h p.hF
def tolerance (p : ReferenceSchedule c data) (h : ℝ) : ℝ := localTolerance p.common.L2 p.hF h
def precision (p : ReferenceSchedule c data) (h : ℝ) : ℝ := p.common.constants.ca * p.eta * p.barH h
def epsilon (p : ReferenceSchedule c data) (h : ℝ) : ℝ :=
  (1 / p.common.L2 ^ 2) * Real.sqrt (p.eta / p.barH h)
def clipRadius (p : ReferenceSchedule c data) (h : ℝ) : ℝ :=
  p.common.constants.Cclip *
    (p.epsilon h + Real.sqrt (p.eta * h * p.common.L1) * p.tolerance h)
/-- The startup length `τ₀ = h 2^{-J}` of the geometric interpolation mesh, with `J = ⌈C₀𝔏₁⌉`
(`Common.J`), as in `eq:base-parameters` of `app:parameters`.  This is the same scalar as the mesh's
own `directCoarseStartup J h` (`Predictor/Mesh`). -/
def startup (p : ReferenceSchedule c data) (h : ℝ) : ℝ := h / 2 ^ p.common.J

theorem n0_pos (p : ReferenceSchedule c data) : 0 < p.n0 :=
  lt_of_lt_of_le (Real.sqrt_pos.2 (by linarith [data.one_le_dstar])) p.sqrt_dstar_le

theorem hC_pos (p : ReferenceSchedule c data) : 0 < p.hC :=
  one_div_pos.2 (mul_pos (add_pos p.n0_pos p.common.L1_pos) (pow_pos p.common.L2_pos _))
theorem hF_pos (p : ReferenceSchedule c data) : 0 < p.hF :=
  one_div_pos.2 (mul_pos (pow_pos p.common.L2_pos _) p.common.d2_pos)
theorem eta_pos (p : ReferenceSchedule c data) : 0 < p.eta :=
  div_pos (add_pos p.n0_pos p.common.L1_pos) p.common.d2_pos
theorem barH_pos (p : ReferenceSchedule c data) (h : ℝ) : 0 < p.barH h :=
  lt_of_lt_of_le p.hF_pos (le_max_right _ _)
theorem tolerance_pos (p : ReferenceSchedule c data) (h : ℝ) : 0 < p.tolerance h :=
  localTolerance_pos p.common.L2_pos p.hF_pos

theorem precision_pos (p : ReferenceSchedule c data) (h : ℝ) : 0 < p.precision h :=
  mul_pos (mul_pos p.common.constants.ca_pos p.eta_pos) (p.barH_pos h)

theorem epsilon_pos (p : ReferenceSchedule c data) (h : ℝ) : 0 < p.epsilon h :=
  mul_pos (one_div_pos.2 (pow_pos p.common.L2_pos _))
    (Real.sqrt_pos.2 (div_pos p.eta_pos (p.barH_pos h)))

theorem epsilon_sq (p : ReferenceSchedule c data) (h : ℝ) :
    p.epsilon h ^ 2 = p.eta * p.tolerance h := by
  rw [epsilon, mul_pow, Real.sq_sqrt (div_pos p.eta_pos (p.barH_pos h)).le]
  unfold tolerance localTolerance barH
  field_simp

theorem clipRadius_pos (p : ReferenceSchedule c data) (h : ℝ) : 0 < p.clipRadius h := by
  unfold clipRadius
  apply mul_pos p.common.constants.Cclip_pos
  exact add_pos_of_pos_of_nonneg (p.epsilon_pos h)
    (mul_nonneg (Real.sqrt_nonneg _) (p.tolerance_pos h).le)

theorem startup_pos (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h) : 0 < p.startup h :=
  div_pos hh (pow_pos (by norm_num) _)

theorem step_mul_tolerance_le (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h) :
    h * p.tolerance h ≤ 1 / p.common.L2 ^ 4 :=
  step_mul_localTolerance_le p.common.L2_pos p.hF_pos hh

theorem step_mul_tolerance_eq (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h) (hf : p.hF ≤ h) :
    h * p.tolerance h = 1 / p.common.L2 ^ 4 :=
  step_mul_localTolerance_eq p.common.L2_pos hh hf

theorem fine_tolerance (p : ReferenceSchedule c data) {h : ℝ} (hh : h ≤ p.hF) :
    p.tolerance h = p.common.d2 := by
  unfold tolerance localTolerance
  rw [max_eq_right hh]
  unfold hF
  field_simp [ne_of_gt p.common.L2_pos, ne_of_gt p.common.d2_pos]

end ReferenceSchedule
end SqrtDiffusion.Parameters
