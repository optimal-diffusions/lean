import SqrtDiffusion.Predictor.NovemberCausalSquareAdapter
import SqrtDiffusion.Predictor.NovemberCausalQueries
import SqrtDiffusion.Predictor.NovemberCausalGlue
import SqrtDiffusion.Predictor.NovemberCausalHorizonTiming

/-! The literal current predictor issues no startup score evaluations.
Its nodal data use the existing causal recurrence, with a pure startup
oracle and fresh Gaussian/score calls only at nodes m,...,(J+1)m-1. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped BigOperators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pure specialization of the nodal oracle on the whole startup block. -/
def sourceOracle {r : ℕ} (mesh : NodalMesh r) (cache : E)
    (oracle : ℕ → E → E) (i : ℕ) (x : E) :=
  if i < mesh.startup then Real.exp (mesh.time i) • cache else oracle i x

/-- The monadic implementation omits both the Gaussian draw and the score
call on startup nodes. On real query nodes it is precisely the written
rescaled approximate posterior mean, at the written time and query point. -/
def sourceGaussianOracle {M : Type → Type} [Monad M] {r : ℕ}
    (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (draw : ℕ → M E) (query : ℝ → E → M E) (i : ℕ) (x : E) : M E :=
  if i < mesh.startup then pure (Real.exp (mesh.time i) • cache)
  else gaussianNodalOracle mesh s a cache (fun j => draw (j-mesh.startup)) query i x

/-- Every stored startup residual is exactly zero, on arbitrary histories. -/
theorem source_datum_startup {r : ℕ} (mesh : NodalMesh r) (cache : E)
    (oracle : ℕ → E → E) (past : ℕ → E) {i : ℕ} (hi : i < mesh.startup) :
    datum mesh cache (sourceOracle mesh cache oracle) past i = 0 := by
  by_cases hi0 : i=0
  · simp [datum,hi0]
  · simp [datum,hi0,sourceOracle,hi]

theorem sourceGaussianOracle_startup {M : Type → Type} [Monad M] {r : ℕ}
    (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (draw : ℕ → M E) (query : ℝ → E → M E) {i : ℕ} (hi : i < mesh.startup) (x : E) :
    sourceGaussianOracle mesh s a cache draw query i x = pure (Real.exp (mesh.time i) • cache) := by
  simp only [sourceGaussianOracle,hi,ite_true]

theorem sourceGaussianOracle_query {M : Type → Type} [Monad M] {r : ℕ}
    (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (draw : ℕ → M E) (query : ℝ → E → M E) {i : ℕ} (hi : mesh.startup ≤ i) (x : E) :
    sourceGaussianOracle mesh s a cache draw query i x = (do
      let noise ← draw (i-mesh.startup)
      let value ← query (nodeQueryTime s (mesh.time i) a)
        (nodeQueryPoint (mesh.time i) a x cache noise)
      pure ((nodeQueryScale a)⁻¹ • value)) := by
  simp only [sourceGaussianOracle,not_lt.mpr hi,ite_false,gaussianNodalOracle]

/-- The trace records score evaluations only, after the startup block. -/
def sourceTracedOracle {r : ℕ} (mesh : NodalMesh r) (cache : E)
    (oracle : ℕ → E → E) (i : ℕ) (x : E) : StateM (List ℕ) E :=
  fun seen => if i < mesh.startup then (Real.exp (mesh.time i) • cache,seen)
    else (oracle i x,seen++[i])

def sourcePaidIndices (startup : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => sourcePaidIndices startup i ++ if i < startup then [] else [i]

/-- Exact score trace, including the first real node and excluding the
terminal node. The extra cached starting score is counted separately. -/
theorem source_paidRun_trace {r : ℕ} (mesh : NodalMesh r) (hstartup : 0 < mesh.startup)
    (z cache : E) (oracle : ℕ → E → E) (N : ℕ) (seen : List ℕ) :
    ((paidRun mesh z cache (sourceTracedOracle mesh cache oracle) N).run seen).2 =
      seen++sourcePaidIndices mesh.startup N := by
  induction N with
  | zero =>
    change seen=seen++[]
    simp only [List.append_nil]
  | succ i ih =>
    simp only [paidRun,StateT.run_bind]
    generalize hres : (paidRun mesh z cache (sourceTracedOracle mesh cache oracle) i).run seen = result
    rcases result with ⟨⟨point,table⟩,trace⟩
    have ht : trace=seen++sourcePaidIndices mesh.startup i := by simpa only [hres] using ih
    simp only [paidDatum,sourcePaidIndices]
    by_cases hi0 : i=0
    · subst i
      have hi : 0 < mesh.startup := hstartup
      simpa [StateT.run,sourceTracedOracle,hi,StateT.pure,StateT.bind,StateT.map,Bind.bind,Pure.pure,Functor.map] using ht
    · by_cases hi : i < mesh.startup
      · simpa [StateT.run,sourceTracedOracle,hi,hi0,StateT.pure,StateT.bind,StateT.map,Bind.bind,Pure.pure,Functor.map] using ht
      · simpa [StateT.run,sourceTracedOracle,hi,hi0,List.append_assoc,StateT.pure,StateT.bind,StateT.map,Bind.bind,Pure.pure,Functor.map] using
          congrArg (fun xs => xs++[i]) ht

/-- The actual no-startup-query execution stores exactly the specialized
pure recurrence datum, independently of the earlier trace. -/
theorem source_paidDatum_value {r : ℕ} (m : NodalMesh r) (cache : E)
    (oracle : ℕ → E → E) (point : E) (i : ℕ) (seen : List ℕ) :
    ((paidDatum m cache (sourceTracedOracle m cache oracle) point i).run seen).1 =
      datum m cache (sourceOracle m cache oracle) (fun _ => point) i := by
  by_cases hi0 : i=0
  · subst i
    rfl
  · by_cases hi : i<m.startup
    · simp [paidDatum,datum,sourceTracedOracle,sourceOracle,hi0,hi,StateT.run,StateT.map,Bind.bind,Pure.pure,Functor.map]
    · simp [paidDatum,datum,sourceTracedOracle,sourceOracle,hi0,hi,StateT.run,StateT.map,Bind.bind,Pure.pure,Functor.map]

/-- Literal value-level realization, on every raw oracle table and trace. -/
theorem source_paidRun_represents_history {r : ℕ} (m : NodalMesh r) (z cache : E)
    (oracle : ℕ → E → E) (N : ℕ) (seen : List ℕ) :
    let res := ((paidRun m z cache (sourceTracedOracle m cache oracle) N).run seen).1
    res.1 = position m z cache (sourceOracle m cache oracle) N ∧
      ∀ k < N, res.2 k = datum m cache (sourceOracle m cache oracle) (history m z cache (sourceOracle m cache oracle) N) k := by
  induction N with
  | zero =>
    exact ⟨rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ i ih =>
    simp only [paidRun, StateT.run_bind]
    generalize hres : (paidRun m z cache (sourceTracedOracle m cache oracle) i).run seen = result
    rcases result with ⟨⟨point, table⟩, trace⟩
    have hbase : point = position m z cache (sourceOracle m cache oracle) i ∧
        ∀ k < i, table k = datum m cache (sourceOracle m cache oracle) (history m z cache (sourceOracle m cache oracle) i) k := by
      simpa only [hres] using ih
    rcases hbase with ⟨hp, htable⟩
    change
      (let val := ((paidDatum m cache (sourceTracedOracle m cache oracle) point i).run trace).1
       let tbl := Function.update table i val
       let x := if i < m.startup then euler z cache (m.time (i + 1)) else
         euler z cache (m.time (i + 1)) + (point - euler z cache (m.time i)) +
           (m.time (i + 1) - m.time i) •
             (∑ j, m.primitive j • tbl (m.stencil i j))
       x = position m z cache (sourceOracle m cache oracle) (i + 1) ∧
         ∀ k < i + 1, tbl k = datum m cache (sourceOracle m cache oracle) (history m z cache (sourceOracle m cache oracle) (i + 1)) k)
    generalize hd : (paidDatum m cache (sourceTracedOracle m cache oracle) point i).run trace = paid
    rcases paid with ⟨value, paidTrace⟩
    have hvalue : value = datum m cache (sourceOracle m cache oracle) (history m z cache (sourceOracle m cache oracle) i) i := by
      have hv := source_paidDatum_value m cache oracle point i trace
      rw [hd] at hv
      simpa [datum, hp, position] using hv
    have hnew : ∀ k ≤ i, Function.update table i value k =
        datum m cache (sourceOracle m cache oracle) (history m z cache (sourceOracle m cache oracle) i) k := by
      intro k hk
      by_cases he : k = i
      · subst k
        simpa using hvalue
      · rw [Function.update_of_ne he]
        exact htable k (by omega)
    constructor
    · change (if i < m.startup then euler z cache (m.time (i + 1)) else
        euler z cache (m.time (i + 1)) + (point - euler z cache (m.time i)) +
          (m.time (i + 1) - m.time i) •
            (∑ j, m.primitive j • Function.update table i value (m.stencil i j))) =
          position m z cache (sourceOracle m cache oracle) (i + 1)
      have hsum : (∑ j, m.primitive j • Function.update table i value (m.stencil i j)) =
          ∑ j, m.primitive j • datum m cache (sourceOracle m cache oracle) (history m z cache (sourceOracle m cache oracle) i) (m.stencil i j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hnew _ (m.prior i j)]
      rw [hsum, hp]
      simp [position, history]
    · intro k hk
      change Function.update table i value k =
        datum m cache (sourceOracle m cache oracle) (history m z cache (sourceOracle m cache oracle) (i + 1)) k
      have hk' : k ≤ i := by omega
      rw [hnew _ hk']
      simp only [datum, history_step_eq_of_le m z cache (sourceOracle m cache oracle) hk']


/-- The queried index list is the consecutive interval [startup,N). -/
theorem sourcePaidIndices_eq_range (m N : ℕ) : sourcePaidIndices m N = List.range' m (N-m) := by
  induction N with
  | zero => simp [sourcePaidIndices]
  | succ i ih =>
    rw [sourcePaidIndices,ih]
    by_cases hi : i < m
    · simp only [hi,ite_true,List.append_nil]
      have h₁ : i-m=0 := by omega
      have h₂ : i+1-m=0 := by omega
      simp only [h₁,h₂]
    · simp only [hi,ite_false]
      have h₁ : i+1-m=(i-m)+1 := by omega
      rw [h₁,List.range'_concat]
      congr 2
      omega

theorem sourcePaidIndices_length (m N : ℕ) : (sourcePaidIndices m N).length=N-m := by
  rw [sourcePaidIndices_eq_range,List.length_range']

/-- Exactly Jm nodal evaluations; one separately cached starting score
makes the literal predictor total 1+Jm. -/
theorem source_predictor_query_count (m J : ℕ) :
    1+(sourcePaidIndices m ((J+1)*m)).length = 1+J*m := by
  rw [sourcePaidIndices_length]
  have he : (J+1)*m=J*m+m := by ring
  omega

/-- The source noise index j is in bijection with the actual queried
physical node m+j, independently of any oracle value or realized path. -/
def sourcePaidSiteEquiv (m J : ℕ) : Fin (J*m) ≃ {i : Fin ((J+1)*m) // m ≤ i.val} where
  toFun j := ⟨⟨m+j.val,by
    have h:=j.isLt
    have he : (J+1)*m=J*m+m := by ring
    omega⟩,by change m ≤ m+j.val; omega⟩
  invFun i := ⟨i.val.val-m,by
    have h:=i.val.isLt
    have he : (J+1)*m=J*m+m := by ring
    have h':=i.property
    omega⟩
  left_inv j := by apply Fin.ext; simp
  right_inv i := by apply Subtype.ext; apply Fin.ext; have h:=i.property; simp; omega

/-- Right-cell convention: every internal knot is read from the cell
beginning there, while the terminal point stays in the final cell. -/
def sourceRightGlue (clock : ℕ → ℝ) (cell : ℕ → ℝ → E) (initial : E) : ℕ → ℝ → E
  | 0 => fun _ => initial
  | n+1 => fun t => if t < clock n then sourceRightGlue clock cell initial n t else cell n t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sourceRightGlue_at_node (clock : ℕ → ℝ) (hclock : StrictMono clock)
    (cell : ℕ → ℝ → E) (initial : E) {N i : ℕ} (hi : i < N) :
    sourceRightGlue clock cell initial N (clock i)=cell i (clock i) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hiN : i=N
    · subst i; simp only [sourceRightGlue,lt_self_iff_false,ite_false]
    · have hiN : i<N := by omega
      simp only [sourceRightGlue,hclock hiN,ite_true]
      exact ih hiN

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sourceRightGlue_terminal (clock : ℕ → ℝ) (hclock : StrictMono clock)
    (cell : ℕ → ℝ → E) (initial : E) (N : ℕ) :
    sourceRightGlue clock cell initial (N+1) (clock (N+1))=cell N (clock (N+1)) := by
  simp only [sourceRightGlue,not_lt.mpr (hclock.monotone (Nat.le_succ N)),ite_false]

/-- Every real score evaluation stays inside the local time window under
the written Ca>=eta*m margin, including the last queried node. -/
theorem source_query_time_cutoff {h η ca : ℝ} (hh : 0<h) (hη : 0≤η) (hca : 0≤ca)
    {m J : ℕ} (hm : 0<m) (hJ : 0<J) (hmargin : ca*η*(m:ℝ)≤1)
    (s : ℝ) (j : Fin (J*m)) :
    nodeQueryTime s (elapsedTime h m J (m+j.val)) (ca*η*h) ≤ s+h := by
  have he : (J+1)*m=J*m+m := by ring
  exact fullHorizon_query_le_step_end hh hη hm hJ hca hmargin (by have h:=j.isLt; omega) s

end SqrtDiffusion.CurrentUpper
