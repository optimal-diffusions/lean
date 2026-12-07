import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Ordered Chebyshev–Lobatto nodes

The zero-based form of the nodes in `sec:predictor-construction` of the
agreed manuscript. The proof argument `hJ` makes the nondegenerate node count
explicit before dividing by `J - 1`. No retained reference mesh is defined here.
-/

noncomputable section

namespace SqrtDiffusion.Predictor

/-- The ordered, zero-based Chebyshev–Lobatto node on a real panel. -/
def lobattoNode (J : ℕ) (_hJ : 2 ≤ J) (a b : ℝ) (j : Fin J) : ℝ :=
  a + (b - a) / 2 * (1 - Real.cos ((j : ℝ) * Real.pi / (J - 1 : ℕ)))

variable {J : ℕ} (hJ : 2 ≤ J) (a b : ℝ)

include hJ in
theorem lobatto_denominator_pos : (0 : ℝ) < (J - 1 : ℕ) := by
  exact_mod_cast (show 0 < J - 1 by omega)

include hJ in
theorem lobatto_angle_mem (j : Fin J) :
    (j : ℝ) * Real.pi / (J - 1 : ℕ) ∈ Set.Icc (0 : ℝ) Real.pi := by
  have hd := lobatto_denominator_pos hJ
  have hj : (j : ℝ) ≤ (J - 1 : ℕ) := by
    exact_mod_cast (show j.val ≤ J - 1 by omega)
  constructor
  · positivity
  · apply (div_le_iff₀ hd).2
    nlinarith [Real.pi_pos]

@[simp]
theorem lobattoNode_first :
    lobattoNode J hJ a b ⟨0, by omega⟩ = a := by
  simp [lobattoNode]

@[simp]
theorem lobattoNode_last :
    lobattoNode J hJ a b ⟨J - 1, by omega⟩ = b := by
  have hd := ne_of_gt (lobatto_denominator_pos hJ)
  have hang : ((J - 1 : ℕ) : ℝ) * Real.pi / (J - 1 : ℕ) = Real.pi := by
    field_simp
  change a + (b - a) / 2 *
    (1 - Real.cos (((J - 1 : ℕ) : ℝ) * Real.pi / (J - 1 : ℕ))) = b
  rw [hang, Real.cos_pi]
  ring

theorem lobattoNode_mem (hab : a ≤ b) (j : Fin J) :
    lobattoNode J hJ a b j ∈ Set.Icc a b := by
  have hlo := Real.neg_one_le_cos ((j : ℝ) * Real.pi / (J - 1 : ℕ))
  have hhi := Real.cos_le_one ((j : ℝ) * Real.pi / (J - 1 : ℕ))
  unfold lobattoNode
  constructor <;> nlinarith

theorem lobattoNode_strictMono (hab : a < b) :
    StrictMono (lobattoNode J hJ a b) := by
  intro i j hij
  have hi := lobatto_angle_mem hJ i
  have hj := lobatto_angle_mem hJ j
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have hang : (i : ℝ) * Real.pi / (J - 1 : ℕ) <
      (j : ℝ) * Real.pi / (J - 1 : ℕ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij' Real.pi_pos)
      (lobatto_denominator_pos hJ)
  have hcos := Real.strictAntiOn_cos hi hj hang
  unfold lobattoNode
  nlinarith

theorem lobattoNode_injective (hab : a < b) :
    Function.Injective (lobattoNode J hJ a b) :=
  (lobattoNode_strictMono hJ a b hab).injective

theorem lobattoNode_card (hab : a < b) :
    (Finset.univ.image (lobattoNode J hJ a b)).card = J := by
  rw [Finset.card_image_of_injective _ (lobattoNode_injective hJ a b hab)]
  simp

/-- At the smallest permitted count there are just the two panel endpoints. -/
theorem lobattoNode_two (j : Fin 2) :
    lobattoNode 2 (by omega) a b j = if j = 0 then a else b := by
  fin_cases j <;> simp [lobattoNode, Real.cos_pi]
  ring

end SqrtDiffusion.Predictor
