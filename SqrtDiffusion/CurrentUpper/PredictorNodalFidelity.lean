import SqrtDiffusion.CurrentUpper.PredictorAccuracy

/-! Stored causal residuals equal the literal right-cell predictor velocity
at every past node, including the startup boundary. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sourceRelativeVelocity {r : ℕ} (mesh : NodalMesh r) (weights : CellWeights mesh)
    (z cache : E) (oracle : ℕ → E → E) (N : ℕ) (t : ℝ) :=
  sourceRightGlue mesh.time (causalVelocity mesh weights z cache (sourceOracle mesh cache oracle)) 0 N t-
    Real.exp t • cache

/-- Every stored nodal datum is the literal global right-cell relative
velocity, on startup and real-query nodes alike. -/
theorem source_relative_velocity_node {H : ℝ} (hH : 0<H) {m J r : ℕ}
    (hm : 0<m) (hr : 2*r^2 ≤ m) (z cache : E) (oracle : ℕ → E → E)
    {N i : ℕ} (hiN : i<N) :
    let mesh := squareMesh H m J r hm hr
    sourceRelativeVelocity mesh (squareWeights H m J r hm hr) z cache oracle N (mesh.time i)=
      datum mesh cache (sourceOracle mesh cache oracle)
        (history mesh z cache (sourceOracle mesh cache oracle) N) i := by
  intro mesh
  let raw := sourceOracle mesh cache oracle
  have hclock : StrictMono mesh.time := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hH hm J)
  unfold sourceRelativeVelocity
  rw [sourceRightGlue_at_node mesh.time hclock _ _ hiN]
  by_cases hi : i<m
  · have his : i<mesh.startup := hi
    rw [source_datum_startup mesh cache oracle _ his]
    simp only [causalVelocity,his,ite_true,sub_self]
  · have his : mesh.startup ≤ i := Nat.le_of_not_gt hi
    simp only [causalVelocity,not_lt.mpr his,ite_false]
    rw [square_cellVelocity_left hH hm hr z cache (sourceOracle mesh cache oracle) (Nat.le_of_not_gt hi)]
    have hi0 : i≠0 := by omega
    simp only [datum,hi0,ite_false,history_eq_position mesh z cache (sourceOracle mesh cache oracle) hiN.le]
    rfl

/-- The polynomial's entire square stencil agrees with the previously
constructed right-cell relative velocity, including nodes on old seams. -/
theorem source_stencil_matches_velocity {H : ℝ} (hH : 0<H) {m J r : ℕ}
    (hm : 0<m) (hr : 2*r^2 ≤ m) (z cache : E) (oracle : ℕ → E → E)
    {N i : ℕ} (_hi : m ≤ i) (hiN : i<N) (j : Fin (r+1)) :
    let mesh := squareMesh H m J r hm hr
    let k := mesh.stencil i j
    datum mesh cache (sourceOracle mesh cache oracle)
      (history mesh z cache (sourceOracle mesh cache oracle) i) k =
      sourceRelativeVelocity mesh (squareWeights H m J r hm hr) z cache oracle N (mesh.time k) := by
  intro mesh k
  have hk : k ≤ i := mesh.prior i j
  rw [source_relative_velocity_node hH hm hr z cache oracle (hk.trans_lt hiN)]
  unfold datum
  split
  · rfl
  · rw [history_eq_position mesh z cache (sourceOracle mesh cache oracle) hk,
      history_eq_position mesh z cache (sourceOracle mesh cache oracle) (hk.trans hiN.le)]

/-- Accurate-node data errors are exactly the source's literal pointwise
relative-velocity error, evaluated with the right-cell convention. -/
theorem sourceNodeAccurate_iff_velocity {H : ℝ} (hH : 0<H) {m J r : ℕ}
    (hm : 0<m) (hr : 2*r^2 ≤ m) (s c ε : ℝ) (z cache : E)
    (oracle : ℕ → E → E) (exact : ℝ → E → E) {N i : ℕ}
    (hi : m ≤ i) (hiN : i<N) :
    let mesh := squareMesh H m J r hm hr
    let raw := sourceOracle mesh cache oracle
    let x := position mesh z cache raw i
    sourceNodeAccurate mesh s c ε z cache oracle exact i ↔
      ‖sourceRelativeVelocity mesh (squareWeights H m J r hm hr) z cache oracle N (mesh.time i)-
        (exact (s+mesh.time i) x-Real.exp (mesh.time i) • cache)‖ ≤ 2*c*ε := by
  intro mesh raw x
  rw [source_relative_velocity_node hH hm hr z cache oracle hiN]
  have hv := sourceNodeAccurate_iff_relative mesh s c ε z cache oracle exact hi hm
  change sourceNodeAccurate mesh s c ε z cache oracle exact i ↔
    ‖datum mesh cache raw (history mesh z cache raw N) i-
      (exact (s+mesh.time i) (position mesh z cache raw i)-Real.exp (mesh.time i) • cache)‖≤2*c*ε
  have hdata : datum mesh cache raw (history mesh z cache raw N) i=
      datum mesh cache raw (history mesh z cache raw i) i := by
    unfold datum
    split
    · rfl
    · rw [history_eq_position mesh z cache raw hiN.le]
      rfl
  rw [hdata]
  exact hv

end SqrtDiffusion.CurrentUpper
