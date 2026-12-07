import SqrtDiffusion.Predictor.NovemberCausalCorrectorBridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Finite chronological gluing of predictor cells. The resulting physical path
has the integral representation needed by the prefix stability estimate.
The velocity convention at grid knots uses the earlier cell and does not
assert differentiability at a junction.
-/

open MeasureTheory Set
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Glue cell functions from left to right. Position and velocity may use
the same finite selector; existence of a derivative at seams is unnecessary. -/
def glue (clock : ℕ → ℝ) (cell : ℕ → ℝ → E) (initial : E) :
    ℕ → ℝ → E
  | 0 => fun _ => initial
  | i+1 => fun t => if t ≤ clock i then glue clock cell initial i t else cell i t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_right_endpoint (clock : ℕ → ℝ) (cell : ℕ → ℝ → E) (initial : E)
    (knots : ℕ → E) (hInit : initial = knots 0)
    (hclock : ∀ i, clock i < clock (i+1))
    (hright : ∀ i, cell i (clock (i+1)) = knots (i+1)) (N : ℕ) :
    glue clock cell initial N (clock N) = knots N := by
  cases N with
  | zero => exact hInit
  | succ i => simp [glue, not_le.mpr (hclock i), hright]

/-- Derive the exact integral representation for every completed prefix.
The proof uses the finite-cell derivative rather than assuming a global
differentiability statement. -/
theorem glued_prefix_fundamental [CompleteSpace E]
    (clock : ℕ → ℝ) (cell velocity : ℕ → ℝ → E) (initial : E) (knots : ℕ → E)
    (hzero : clock 0 = 0) (hInit : initial = knots 0)
    (hclock : ∀ i, clock i < clock (i+1))
    (hleft : ∀ i, cell i (clock i) = knots i)
    (hright : ∀ i, cell i (clock (i+1)) = knots (i+1))
    (hc : ∀ i, Continuous (velocity i))
    (hd : ∀ i t, HasDerivAt (cell i) (velocity i t) t)
    (N : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (htN : t ≤ clock N) :
    IntervalIntegrable (glue clock velocity 0 N) volume 0 t ∧
      (∫ u in 0..t, glue clock velocity 0 N u) = glue clock cell initial N t-initial := by
  induction N generalizing t with
  | zero =>
    have ht : t = 0 := le_antisymm (htN.trans_eq hzero) ht0
    subst t
    simp [glue]
  | succ i ih =>
    have hstrict : StrictMono clock := strictMono_nat_of_lt_succ hclock
    have hi0 : 0 ≤ clock i := hzero ▸ hstrict.monotone (Nat.zero_le i)
    let nextV := glue clock velocity 0 (i+1)
    let prevV := glue clock velocity 0 i
    have hEqLeft {s : ℝ} (hs0 : 0 ≤ s) (hsi : s ≤ clock i) :
        EqOn nextV prevV (uIoc 0 s) := by
      intro u hu
      rw [uIoc_of_le hs0] at hu
      simp [nextV, prevV, glue, hu.2.trans hsi]
    by_cases ht : t ≤ clock i
    · have h := ih t ht0 ht
      refine ⟨(intervalIntegrable_congr (hEqLeft ht0 ht)).2 h.1, ?_⟩
      rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (hEqLeft ht0 ht)), h.2]
      simp [glue, ht]
    · have hti : clock i ≤ t := le_of_not_ge ht
      have h := ih (clock i) hi0 le_rfl
      have hor : EqOn nextV (velocity i) (uIoc (clock i) t) := by
        intro u hu
        rw [uIoc_of_le hti] at hu
        simp [nextV, glue, not_le.mpr hu.1]
      have hlint : IntervalIntegrable nextV volume 0 (clock i) :=
        (intervalIntegrable_congr (hEqLeft hi0 le_rfl)).2 h.1
      have hrint : IntervalIntegrable nextV volume (clock i) t :=
        (intervalIntegrable_congr hor).2 ((hc i).intervalIntegrable _ _)
      refine ⟨hlint.trans hrint, ?_⟩
      have hl :
          (∫ u in 0..clock i, nextV u) = knots i-initial := by
        rw [intervalIntegral.integral_congr_ae
          (Filter.Eventually.of_forall (hEqLeft hi0 le_rfl)), h.2,
          glue_right_endpoint clock cell initial knots hInit hclock hright i]
      have hr :
          (∫ u in clock i..t, nextV u) = cell i t-knots i := by
        rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hor),
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd i u)
            ((hc i).intervalIntegrable _ _), hleft]
      rw [← intervalIntegral.integral_add_adjacent_intervals hlint hrint, hl, hr]
      simp only [glue, ht, ite_false]
      abel

end SqrtDiffusion.Predictor.NovemberCausal
