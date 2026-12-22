import SqrtDiffusion.Algorithm.Execution.CorrectorClock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The literal finite DDPM clock stays strictly below its singular endpoint. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Algorithm.Execution

def ddpmTerminalVariance (a : ℝ) : ℝ:=Real.exp (-2*a)
def ddpmClock (a u : ℝ) : ℝ:=ddpmTerminalVariance a-Real.exp (-2*u)
def ddpmScaling (b : ℝ) : ℝ:=2*Real.exp (-2*b)

theorem ddpmScaling_pos (b : ℝ) : 0<ddpmScaling b := by unfold ddpmScaling; positivity

theorem ddpmClock_initial (a : ℝ) : ddpmClock a a=0 := by simp [ddpmClock,ddpmTerminalVariance]

theorem ddpmClock_strictMono (a : ℝ) : StrictMono (ddpmClock a) := by
  intro u v huv
  unfold ddpmClock
  have H : Real.exp (-2*v)<Real.exp (-2*u):=Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem ddpmClock_nonneg {a u : ℝ} (hau : a≤u) : 0≤ddpmClock a u := by
  simpa only [ddpmClock_initial] using (ddpmClock_strictMono a).monotone hau

theorem ddpmClock_lt_terminal (a u : ℝ) : ddpmClock a u<ddpmTerminalVariance a := by
  unfold ddpmClock
  linarith [Real.exp_pos (-2*u)]

theorem hasDerivAt_ddpmClock (a u : ℝ) : HasDerivAt (ddpmClock a) (2*Real.exp (-2*u)) u := by
  convert (hasDerivAt_const u (ddpmTerminalVariance a)).sub
    (((hasDerivAt_id u).const_mul (-2)).exp) using 1
  · funext v
    rfl
  · simp only [id_eq]
    ring

theorem reflected_clock_identity (a b u : ℝ) :
    ddpmScaling b*(correctorClock 1 (b-a)-correctorClock 1 (b-u))=ddpmClock a u := by
  have h1 : Real.exp (-2*b)*Real.exp (2*(b-a))=Real.exp (-2*a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-2*b)*Real.exp (2*(b-u))=Real.exp (-2*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold ddpmScaling correctorClock ddpmClock ddpmTerminalVariance
  norm_num only [mul_one,one_mul]
  calc
    _ = Real.exp (-2*b)*Real.exp (2*(b-a))-Real.exp (-2*b)*Real.exp (2*(b-u)) := by ring
    _ = _ := by rw [h1,h2]

theorem ddpmClock_final_factor (a b : ℝ) :
    ddpmClock a b=ddpmScaling b*correctorClock 1 (b-a) := by
  simpa only [sub_self,correctorClock_zero,sub_zero] using (reflected_clock_identity a b b).symm

theorem inv_sqrt_ddpmScaling (b : ℝ) : (Real.sqrt (ddpmScaling b))⁻¹=Real.exp b/Real.sqrt 2 := by
  have he : Real.exp (-2*b)=(Real.exp (-b))^2 := by
    rw [show -2*b=(-b)+(-b) by ring,Real.exp_add,pow_two]
  rw [ddpmScaling,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),he,
    Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg]
  field_simp

end SqrtDiffusion.CurrentMatching.DDPM
