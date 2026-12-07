import SqrtDiffusion.Algorithm.DigestionScoreProgram
import SqrtDiffusion.Predictor.NovemberCausalPhysical

/-! Literal half-open cells of the revised predictor. The old left gluer
can still prove integrals and weak laws; it is not the raw velocity readout. -/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
namespace SqrtDiffusion.Algorithm.Digestion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rightGlue (clock : ℕ → ℝ) (cell : ℕ → ℝ → E) (init : E) : ℕ → ℝ → E
  | 0 => fun _ => init
  | i+1 => fun t => if t < clock i then rightGlue clock cell init i t else cell i t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem rightGlue_eq_glue_of_not_knots (clock : ℕ → ℝ)
    (cell : ℕ → ℝ → E) (init : E) (n : ℕ) (t : ℝ)
    (h : ∀ i < n, t ≠ clock i) :
    rightGlue clock cell init n t = glue clock cell init n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd := h n (Nat.lt_succ_self _)
    by_cases ht : t < clock n
    · simp only [rightGlue,glue,ht,ht.le,ite_true]
      exact ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n)))
    · have ht' : ¬ t ≤ clock n := fun hle => hd (le_antisymm hle (le_of_not_gt ht))
      simp only [rightGlue,glue,ht,ht',ite_false]

/-- Positions and hence all affine reference means agree everywhere. This
is not a velocity identity at knots. -/
theorem rightGlue_causalPoint_eq {r : ℕ}
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (O : ℕ → E → E)
    (hzero : m.time 0 = 0) (hclock : ∀ i, m.time i < m.time (i+1)) (n : ℕ) :
    rightGlue m.time (causalPoint m w z cache O) z n =
      glue m.time (causalPoint m w z cache O) z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    rcases lt_trichotomy t (m.time n) with h | h | h
    · simp [rightGlue,glue,h,h.le,ih]
    · subst t
      simp only [rightGlue,glue,lt_irrefl,ite_false,le_rfl,ite_true]
      rw [causalPoint_left m w z cache O n hzero]
      exact (glue_right_endpoint m.time (causalPoint m w z cache O) z
        (position m z cache O) rfl hclock
        (fun i => causalPoint_right m w z cache O i (ne_of_gt (hclock i))) n).symm
    · simp [rightGlue,glue,not_lt_of_ge h.le,not_le_of_gt h]

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

def computedGuideForceRight {r : ℕ}
    (m : NodalMesh r) (w : CellWeights m) (z cache : V) (O : ℕ → V → V)
    (n : ℕ) (η t : ℝ) : V :=
  forcing η t cache
    (rightGlue m.time (causalVelocity m w z cache O) 0 n (lag η t) -
      Real.exp (lag η t) • cache)

theorem rightForce_eq_left_of_not_knots {r : ℕ}
    (m : NodalMesh r) (w : CellWeights m) (z cache : V) (O : ℕ → V → V)
    (n : ℕ) (η t : ℝ) (h : ∀ i < n, lag η t ≠ m.time i) :
    computedGuideForceRight m w z cache O n η t = computedGuideForce m w z cache O n η t := by
  unfold computedGuideForceRight computedGuideForce
  rw [rightGlue_eq_glue_of_not_knots m.time (causalVelocity m w z cache O) 0 n (lag η t) h]

/-- No exceptional-clock argument or division by 1−η is needed at η=1. -/
theorem rightForce_eq_left_unit {r : ℕ}
    (m : NodalMesh r) (w : CellWeights m) (z cache : V) (O : ℕ → V → V)
    (n : ℕ) (t : ℝ) :
    computedGuideForceRight m w z cache O n 1 t = computedGuideForce m w z cache O n 1 t := by
  simp [computedGuideForceRight,computedGuideForce,forcing]

end SqrtDiffusion.Algorithm.Digestion
