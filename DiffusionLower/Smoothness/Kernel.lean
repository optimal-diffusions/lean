import DiffusionLower.Model.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Joint smoothness of the Gaussian kernel

Milestone M7 of `docs/lower/ROADMAP.md`: the strengthening remark that the
fields supplied by the constructions are jointly `C^∞` on
`(0,∞) × ℝ^d`.  `ass:score` itself needs only joint measurability, so nothing
in the lower bounds depends on this file.

Everything below is smoothness in the pair `(t,x)`, on the open half space
where the noise variance is positive.
-/

open MeasureTheory
open scoped ContDiff

namespace DiffusionLower

variable {d : ℕ}

/-- The open half space of positive noise variances. -/
def positiveTime (d : ℕ) : Set (ℝ × Euc d) := {q | 0 < q.1}

theorem isOpen_positiveTime (d : ℕ) : IsOpen (positiveTime d) :=
  isOpen_lt continuous_const continuous_fst

theorem mem_positiveTime {q : ℝ × Euc d} : q ∈ positiveTime d ↔ 0 < q.1 := Iff.rfl

/-- The Gaussian kernel is jointly smooth at every positive noise variance. -/
theorem contDiffAt_gaussianKernel {q : ℝ × Euc d} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => gaussianKernel d p.1 p.2) q := by
  have hne : (2 * Real.pi * q.1) ≠ 0 := by positivity
  have hlin : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => 2 * Real.pi * p.1) q := by fun_prop
  have hlog : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc d => Real.log (2 * Real.pi * p.1)) q := hlin.log hne
  have hfactor : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc d => Real.exp (Real.log (2 * Real.pi * p.1) * (-(d : ℝ) / 2))) q :=
    (hlog.mul contDiffAt_const).exp
  have hnorm : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => ‖p.2‖ ^ 2) q :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => 2 * p.1) q := by fun_prop
  have hdiv : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc d => -‖p.2‖ ^ 2 / (2 * p.1)) q :=
    hnorm.neg.div hden (by linarith : (0 : ℝ) < 2 * q.1).ne'
  have hexp : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc d => Real.exp (-‖p.2‖ ^ 2 / (2 * p.1))) q := hdiv.exp
  refine (hfactor.mul hexp).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime d).mem_nhds hq] with p hp
  have hp' : (0 : ℝ) < p.1 := hp
  rw [gaussianKernel, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi * p.1)]

theorem contDiffOn_gaussianKernel (d : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc d => gaussianKernel d p.1 p.2) (positiveTime d) :=
  fun _q hq => (contDiffAt_gaussianKernel hq).contDiffWithinAt

/-- The kernel translated by a fixed atom is jointly smooth as well. -/
theorem contDiffAt_gaussianKernel_sub {q : ℝ × Euc d} (hq : 0 < q.1) (a : Euc d) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => gaussianKernel d p.1 (p.2 - a)) q := by
  have hshift : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => ((p.1, p.2 - a) : ℝ × Euc d)) q :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
  have hcomp := (contDiffAt_gaussianKernel (q := (q.1, q.2 - a)) hq).comp q hshift
  exact hcomp

end DiffusionLower
