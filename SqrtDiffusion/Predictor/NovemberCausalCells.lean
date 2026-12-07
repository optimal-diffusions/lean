import SqrtDiffusion.Predictor.NovemberCausalRecurrence
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-!
# November causal predictor: exact cell realization

The nodal algorithm and the physical within-cell trajectory use the same
stored residuals. The cardinal weights and their antiderivatives are given
by a `CellWeights` witness; the square-node Lagrange specialization is a
separate proof.
-/

open scoped BigOperators
noncomputable section

namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure CellWeights {r : ℕ} (m : NodalMesh r) where
  weight : Fin (r + 1) → ℝ → ℝ
  antiderivative : Fin (r + 1) → ℝ → ℝ
  zero_eq : ∀ j, antiderivative j 0 = 0
  one_eq : ∀ j, antiderivative j 1 = m.primitive j
  deriv : ∀ j θ, HasDerivAt (antiderivative j) (weight j θ) θ

def cellPosition {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) (t : ℝ) : E :=
  let h := m.time (i+1) - m.time i
  euler z cache t + (position m z cache oracle i - euler z cache (m.time i)) +
    h • ∑ j, w.antiderivative j ((t-m.time i)/h) •
      datum m cache oracle (history m z cache oracle i) (m.stencil i j)

def cellVelocity {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (cache : E) (oracle : ℕ → E → E) (z : E) (i : ℕ) (t : ℝ) : E :=
  let h := m.time (i+1) - m.time i
  Real.exp t • cache + ∑ j, w.weight j ((t-m.time i)/h) •
    datum m cache oracle (history m z cache oracle i) (m.stencil i j)

theorem cellPosition_left {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) :
    cellPosition m w z cache oracle i (m.time i) = position m z cache oracle i := by
  simp [cellPosition, w.zero_eq, add_sub_cancel]

theorem cellPosition_right {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) (hi : m.startup ≤ i)
    (hh : m.time (i+1) ≠ m.time i) :
    cellPosition m w z cache oracle i (m.time (i+1)) =
      position m z cache oracle (i+1) := by
  have hsub : m.time (i+1) - m.time i ≠ 0 := sub_ne_zero.mpr hh
  simp [cellPosition, position, history, not_lt.mpr hi, hsub, w.one_eq]

theorem hasDerivAt_euler (z cache : E) (t : ℝ) :
    HasDerivAt (euler z cache) (Real.exp t • cache) t := by
  unfold euler
  exact (((Real.hasDerivAt_exp t).sub_const 1).smul_const cache).const_add z

/-- Exact physical derivative on a non-startup cell. A glued trajectory will
inherit this on its open cells, rather than assuming differentiability at the
finite junction set. -/
theorem hasDerivAt_cellPosition {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) (t : ℝ)
    (hh : m.time (i+1) ≠ m.time i) :
    HasDerivAt (cellPosition m w z cache oracle i)
      (cellVelocity m w cache oracle z i t) t := by
  let h := m.time (i+1) - m.time i
  let f := fun j : Fin (r + 1) =>
    datum m cache oracle (history m z cache oracle i) (m.stencil i j)
  have hne : h ≠ 0 := sub_ne_zero.mpr hh
  have hθ : HasDerivAt (fun x : ℝ => (x-m.time i)/h) (1/h) t :=
    ((hasDerivAt_id t).sub_const (m.time i)).div_const h
  have hsum :
      HasDerivAt (fun x : ℝ => ∑ j, w.antiderivative j ((x-m.time i)/h) • f j)
        (∑ j, (w.weight j ((t-m.time i)/h) * (1/h)) • f j) t := by
    have hterm (j : Fin (r + 1)) : HasDerivAt
        (fun x : ℝ => w.antiderivative j ((x-m.time i)/h) • f j)
        ((w.weight j ((t-m.time i)/h) * (1/h)) • f j) t :=
      ((w.deriv j _).comp t hθ).smul_const (f j)
    have heq :
        (∑ j : Fin (r + 1), fun x : ℝ => w.antiderivative j ((x-m.time i)/h) • f j) =
          (fun x : ℝ => ∑ j, w.antiderivative j ((x-m.time i)/h) • f j) := by
      funext x
      rw [Finset.sum_apply]
    rw [← heq]
    exact HasDerivAt.sum (u := Finset.univ) fun j _ => hterm j
  have hs :
      h • (∑ j, (w.weight j ((t-m.time i)/h) * (1/h)) • f j) =
        ∑ j, w.weight j ((t-m.time i)/h) • f j := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    field_simp
  have hpos := ((hasDerivAt_euler z cache t).add_const
      (position m z cache oracle i - euler z cache (m.time i))).add
      (hsum.const_smul h)
  rw [hs] at hpos
  exact hpos

end SqrtDiffusion.Predictor.NovemberCausal
