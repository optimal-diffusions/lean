import SqrtDiffusion.Corrector.NovemberPaidGaussianNodes

/-! Interpret the existing paidRun recursion in *real score instruction trees*,
not just its trace of nodal indices. The paid Gaussian program has deterministic
depth N-1 at every possible sequence of raw replies and produces the actual
nodal residual table. -/
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {d r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

local instance : Monad (ScoreProgram (Fin d)) where
  pure := ScoreProgram.done
  bind := ScoreProgram.bind
  map := ScoreProgram.map

/-- The repository's original paidRun, now using the true raw-score program. -/
def paidPredictorTree (m : NodalMesh r) (z cache : E) (O : ℕ → E → ScoreProgram (Fin d) E) (N : ℕ) :
    ScoreProgram (Fin d) (E × (ℕ → E)) := paidRun m z cache O N

/-- What is computed after a paid residual: no score call can occur here. -/
private def tableAdvance (m : NodalMesh r) (z c : E) (i : ℕ) (rec : E × (ℕ → E)) (a : E) :
    E × (ℕ → E) :=
  let tab := Function.update rec.2 i a
  let e := euler z c (m.time (i+1))
  (if i<m.startup then e else e+(rec.1-euler z c (m.time i))+
    (m.time (i+1)-m.time i) • (∑ j,m.primitive j • tab (m.stencil i j)),tab)

private theorem tree_step (m : NodalMesh r) (z c : E) (O : ℕ → E → ScoreProgram (Fin d) E) (i : ℕ) :
    paidPredictorTree m z c O (i+1) = (paidPredictorTree m z c O i).bind
      (fun rec => (paidDatum m c O rec.1 i).map (tableAdvance m z c i rec)) := by
  rfl

private theorem treeDatum_eval (m : NodalMesh r) (c : E) (O : ℕ → E → ScoreProgram (Fin d) E)
    (score : ℝ → E → E) (i : ℕ) (x : E) :
    (run score (paidDatum m c O x i)).1 =
      datum m c (fun j y => (run score (O j y)).1) (fun _ => x) i := by
  by_cases hi : i=0
  · subst i; rfl
  · simp only [paidDatum,datum,hi,ite_false]
    exact congrArg Prod.fst (run_map score _ _)

theorem paidPredictorTree_exactCalls (m : NodalMesh r) (z c : E)
    (O : ℕ → E → ScoreProgram (Fin d) E) (hO : ∀ j x,ExactCalls 1 (O j x)) (N : ℕ) :
    ExactCalls (N-1) (paidPredictorTree m z c O N) := by
  induction N with
  | zero => exact ExactCalls.done _
  | succ i ih =>
    rw [tree_step]
    by_cases hi : i=0
    · subst i
      exact ExactCalls.done _
    · have hc : i+1-1 = i-1+1 := by omega
      rw [hc]
      apply ih.bind
      intro rec
      apply ExactCalls.map
      simp only [paidDatum,hi,ite_false]
      exact (hO i rec.1).map _

private theorem tree_vs_traced (m : NodalMesh r) (z c : E) (O : ℕ → E → ScoreProgram (Fin d) E)
    (score : ℝ → E → E) (N : ℕ) (seen : List ℕ) :
    (run score (paidPredictorTree m z c O N)).1 =
      ((paidRun m z c (tracedOracle (fun j y => (run score (O j y)).1)) N).run seen).1 := by
  induction N with
  | zero => rfl
  | succ i ih =>
    let oracle := fun j y => (run score (O j y)).1
    rw [tree_step,run_bind]
    simp only [run_map]
    simp only [paidRun,StateT.run_bind]
    generalize hr : (paidRun m z c (tracedOracle oracle) i).run seen = rec
    rcases rec with ⟨⟨x,tbl⟩,hist⟩
    have hraw : (run score (paidPredictorTree m z c O i)).1 = (x,tbl) := by
      change _ = ((x,tbl),hist).1
      exact ih.trans (congrArg Prod.fst hr)
    rw [hraw]
    change tableAdvance m z c i (x,tbl) ((run score (paidDatum m c O x i)).1) =
      tableAdvance m z c i (x,tbl) (((paidDatum m c (tracedOracle oracle) x i).run hist).1)
    rw [treeDatum_eval,paidDatum_traced_value]

/-- The actual raw-reply simulation returns the same live table as the
abstract mathematical predictor on its realized physical query locations. -/
theorem paidPredictorTree_represents_history (m : NodalMesh r) (z c : E)
    (O : ℕ → E → ScoreProgram (Fin d) E) (score : ℝ → E → E) (N : ℕ) :
    let oracle := fun j y => (run score (O j y)).1
    let res := (run score (paidPredictorTree m z c O N)).1
    res.1 = position m z c oracle N ∧
      ∀ k < N,res.2 k = datum m c oracle (history m z c oracle N) k := by
  dsimp only
  rw [tree_vs_traced m z c O score N []]
  exact paidRun_represents_history m z c _ N []

/-- The shared cache costs one query; a window with N>0 then costs exactly
N primal physical score evaluations for cache plus its N-1 paid nodes. -/
def cachedPaidPredictorTree (m : NodalMesh r) (s a : ℝ) (z : E) (g : ℕ→E) (N : ℕ) :
    ScoreProgram (Fin d) (E × (E × (ℕ → E))) :=
  (normalizedAsk ⟨s,z⟩).bind (fun c => (paidPredictorTree m z c (paidGaussianNode m s a c g) N).map
    (fun res => (c,res)))

theorem cachedPaidPredictorTree_exactCalls (m : NodalMesh r) (s a : ℝ) (z : E) (g : ℕ→E)
    (N : ℕ) (hN : 0<N) : ExactCalls N (cachedPaidPredictorTree m s a z g N) := by
  have hi : 1+(N-1)=N := by omega
  have H : ExactCalls (1+(N-1)) (cachedPaidPredictorTree m s a z g N) := by
    apply ExactCalls.bind (normalizedAsk_exactCalls _)
    intro c
    exact (paidPredictorTree_exactCalls m z c (paidGaussianNode m s a c g)
      (paidGaussianNode_exactCalls m s a c g) N).map _
  simpa only [hi] using H

end SqrtDiffusion.Corrector.November
