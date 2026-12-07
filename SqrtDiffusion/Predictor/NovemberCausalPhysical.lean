import SqrtDiffusion.Predictor.NovemberCausalGlue
import SqrtDiffusion.Predictor.NovemberCausalSquareAdapter

/-!
Source instance of finite gluing: the predictor uses the manuscript's
physical elapsed-time grid, concrete square-node Lagrange primitives,
and the same recorded data as the paid recurrence.
-/
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem causalPoint_left {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ) (hzero : m.time 0 = 0) :
    causalPoint m w z cache oracle i (m.time i) = position m z cache oracle i := by
  by_cases hi : i < m.startup
  · simp only [causalPoint, hi, ite_true]
    by_cases hz : i = 0
    · subst i
      simp [hzero, euler]
    · exact (position_eq_euler_of_pos_le_startup m z cache oracle
        (Nat.pos_of_ne_zero hz) hi.le).symm
  · simp only [causalPoint, hi, ite_false]
    exact cellPosition_left m w z cache oracle i

theorem causalPoint_right {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ)
    (hh : m.time (i+1) ≠ m.time i) :
    causalPoint m w z cache oracle i (m.time (i+1)) = position m z cache oracle (i+1) := by
  by_cases hi : i < m.startup
  · simp only [causalPoint, hi, ite_true]
    exact (position_eq_euler_of_pos_le_startup m z cache oracle (by omega) (by omega)).symm
  · simp only [causalPoint, hi, ite_false]
    exact cellPosition_right m w z cache oracle i (by omega) hh

theorem continuous_causalVelocity {r : ℕ} (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E) (i : ℕ)
    (hweight : ∀ j, Continuous (w.weight j)) :
    Continuous (causalVelocity m w z cache oracle i) := by
  unfold causalVelocity
  by_cases hi : i < m.startup
  · simp only [hi, ite_true]
    exact Real.continuous_exp.smul continuous_const
  · simp only [hi, ite_false, cellVelocity]
    apply (Real.continuous_exp.smul continuous_const).add
    apply continuous_finsetSum Finset.univ
    intro j _
    exact ((hweight j).comp ((continuous_id.sub continuous_const).div_const _)).smul
      continuous_const

theorem elapsedTime_lt_succ {H : ℝ} (hH : 0 < H) {m : ℕ}
    (hm : 0 < m) (J i : ℕ) : elapsedTime H m J i < elapsedTime H m J (i+1) := by
  apply sub_pos.mp
  rw [elapsedTime_step J i hm]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hUnit : 0 < timeUnit H m J := div_pos hH (mul_pos hmR (by positivity))
  exact mul_pos hUnit (by unfold blockScale; positivity)

/-- The exact source predictor path is the integral of its piecewise physical
velocity, with no fictitious derivative at seams. The theorem holds for each
finite prefix strictly before or at its last point. -/
theorem physical_prefix_fundamental [CompleteSpace E] {H : ℝ} (hH : 0 < H)
    {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache : E) (oracle : ℕ → E → E) (N : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (htN : t ≤ elapsedTime H m J N) :
    let mesh := squareMesh H m J r hm hr
    let weights := squareWeights H m J r hm hr
    let pos := glue mesh.time (causalPoint mesh weights z cache oracle) z N
    let vel := glue mesh.time (causalVelocity mesh weights z cache oracle) 0 N
    IntervalIntegrable vel volume 0 t ∧ (∫ u in 0..t, vel u) = pos t-z := by
  let mesh := squareMesh H m J r hm hr
  let w := squareWeights H m J r hm hr
  have hzero : mesh.time 0 = 0 := elapsedTime_zero H m J
  have hclock (i : ℕ) : mesh.time i < mesh.time (i+1) :=
    elapsedTime_lt_succ hH hm J i
  exact glued_prefix_fundamental
    mesh.time (causalPoint mesh w z cache oracle) (causalVelocity mesh w z cache oracle)
    z (position mesh z cache oracle) hzero rfl hclock
    (fun i => causalPoint_left mesh w z cache oracle i hzero)
    (fun i => causalPoint_right mesh w z cache oracle i (ne_of_gt (hclock i)))
    (fun i => continuous_causalVelocity mesh w z cache oracle i
      (fun j => continuous_iff_continuousAt.mpr fun θ =>
        ((squareBasis j).hasDerivAt θ).continuousAt))
    (fun i u => hasDerivAt_causalPoint mesh w z cache oracle i u (ne_of_gt (hclock i)))
    N t ht0 htN

end SqrtDiffusion.Predictor.NovemberCausal
