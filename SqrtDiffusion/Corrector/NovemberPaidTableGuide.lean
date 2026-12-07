import SqrtDiffusion.Corrector.NovemberPaidPredictorTree

/-! Recover *all* inputs of the corrector from the actual paid nodal table.
In particular a subsequent corrector call cannot recompute new perturbed
score queries when it asks for the stored predictor at a new real time. -/

open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {d r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A pure lookup into the paid residual table, independent of the query
argument. This operation contains no score oracle at all. -/
def cachedTableOracle (m : NodalMesh r) (c : E) (tab : ℕ → E) (k : ℕ) (_ : E) : E :=
  tab k + Real.exp (m.time k) • c

private theorem cacheDatum (m : NodalMesh r) (c : E) (tab : ℕ → E) (live : ℕ → E) {k : ℕ} (hk : k≠0) :
    datum m c (cachedTableOracle m c tab) live k=tab k := by simp [datum,hk,cachedTableOracle]

private theorem datum_after_prefix (m : NodalMesh r) (z c : E) (O : ℕ → E → E)
    {N i k : ℕ} (hi : i ≤ N) (hk : k ≤ i) :
    datum m c O (history m z c O N) k = datum m c O (history m z c O i) k := by
  simp only [datum,history_eq_position m z c O (hk.trans hi),history_eq_position m z c O hk]

/-- Table data are usable at all stencil reads in every preceding cell,
not only to reconstruct the last nodal point. -/
private theorem all_tableData (m : NodalMesh r) (z c : E) (O : ℕ → E → E) (tab : ℕ → E)
    (N : ℕ) (htab : ∀ k<N,tab k=datum m c O (history m z c O N) k)
    {i k : ℕ} (hi : i<N) (hk : k ≤ i) (live : ℕ→E) :
    datum m c (cachedTableOracle m c tab) live k=datum m c O (history m z c O i) k := by
  by_cases h0 : k=0
  · subst k; rfl
  · rw [cacheDatum m c tab live h0,htab k (hk.trans_lt hi),datum_after_prefix m z c O hi.le hk]

private theorem all_tableHistory (m : NodalMesh r) (z c : E) (O : ℕ → E → E) (tab : ℕ → E)
    (N : ℕ) (htab : ∀ k<N,tab k=datum m c O (history m z c O N) k)
    (i : ℕ) (hi : i ≤ N) :
    history m z c (cachedTableOracle m c tab) i=history m z c O i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt : i<N := by omega
    have hprev := ih hlt.le
    simp only [history]
    rw [hprev]
    have haj (j : Fin (r+1)) := all_tableData m z c O tab N htab hlt (m.prior i j) (history m z c O i)
    simp_rw [haj]

private theorem glue_eq_on_prefix (clock : ℕ → ℝ) (a b : ℕ→ℝ→E) (z : E) (N : ℕ)
    (h : ∀ i<N, a i=b i) : glue clock a z N=glue clock b z N := by
  induction N with
  | zero => rfl
  | succ i ih =>
    funext t
    simp only [glue,ih (fun k hk => h k (by omega)),h i (by omega)]

theorem paidTable_represents_guides (m : NodalMesh r) (w : CellWeights m) (z c : E)
    (O : ℕ → E → E) (tab : ℕ → E) (N : ℕ) (η : ℝ)
    (htab : ∀ k<N,tab k=datum m c O (history m z c O N) k) :
    computedGuideMean m w z c (cachedTableOracle m c tab) N η = computedGuideMean m w z c O N η ∧
    computedGuideForce m w z c (cachedTableOracle m c tab) N η = computedGuideForce m w z c O N η := by
  let A := cachedTableOracle m c tab
  have hd {i : ℕ} (hi : i<N) (j : Fin (r+1)) :
      datum m c A (history m z c A i) (m.stencil i j) = datum m c O (history m z c O i) (m.stencil i j) :=
    all_tableData m z c O tab N htab hi (m.prior i j) (history m z c A i)
  have hp {i : ℕ} (hi : i<N) : position m z c A i=position m z c O i :=
    congrFun (all_tableHistory m z c O tab N htab i hi.le) i
  have pEq (i : ℕ) (hi : i<N) : causalPoint m w z c A i=causalPoint m w z c O i := by
    funext t
    simp only [causalPoint,cellPosition]
    simp_rw [hp hi,hd hi]
  have vEq (i : ℕ) (hi : i<N) : causalVelocity m w z c A i=causalVelocity m w z c O i := by
    funext t
    simp only [causalVelocity,cellVelocity]
    simp_rw [hd hi]
  have hP := glue_eq_on_prefix m.time (causalPoint m w z c A) (causalPoint m w z c O) z N pEq
  have hV := glue_eq_on_prefix m.time (causalVelocity m w z c A) (causalVelocity m w z c O) 0 N vEq
  constructor
  · change computedGuideMean m w z c A N η = _
    unfold computedGuideMean
    rw [hP]
  · change computedGuideForce m w z c A N η = _
    unfold computedGuideForce
    rw [hV]

/-- In particular the table returned by the raw-reply predictor implements
the two complete mathematical guide functions without any further score query. -/
theorem actualNodalTable_represents_guides (m : NodalMesh r) (w : CellWeights m)
    (z c : E) (O : ℕ → E → ScoreProgram (Fin d) E) (score : ℝ → E → E) (N : ℕ) (η : ℝ) :
    let f := fun i x => (run score (O i x)).1
    let tab := (run score (paidPredictorTree m z c O N)).1.2
    computedGuideMean m w z c (cachedTableOracle m c tab) N η = computedGuideMean m w z c f N η ∧
    computedGuideForce m w z c (cachedTableOracle m c tab) N η = computedGuideForce m w z c f N η := by
  exact paidTable_represents_guides m w z c _ _ N η (paidPredictorTree_represents_history m z c O score N).2
end SqrtDiffusion.Corrector.November
