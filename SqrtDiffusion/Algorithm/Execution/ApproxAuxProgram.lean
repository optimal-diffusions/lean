import SqrtDiffusion.Algorithm.Execution.ApproxMixedProgram
import SqrtDiffusion.Algorithm.Execution.ApproxPicardSemantics
import SqrtDiffusion.Algorithm.Execution.ApproxParams
import SqrtDiffusion.Algorithm.Execution.ShortCircuitRecords

/-! # Auxiliary points and their two posterior tests, with immediate rejection

After the Picard update `Z^{[k+1]} = Z^E + 𝒰 f^{[k]}` (nodal data `f^{[k]}`), the auxiliary points
`x^{aux}_{ι,r,±} = Z^E(u₊) ± C_* ω_{u₊} J ρ_J^r ĝ_{ι,r}^{[k]}` (`eq:approximate-auxiliary-points`,
`Predictor.retainedAuxPoint`, with the DCT-I coefficients of the stored data) are tested in a fixed
order.  At each auxiliary point the covariance test (anchor and `2 J_cov` probes, tolerance `L_h`)
comes first; only if it accepts is the posterior mean estimate at the auxiliary point computed,
and the equal-time Jeffreys statistic against the stored Euler look-ahead estimate is tested at
tolerance `𝔏₂⁻¹`.  The first rejecting auxiliary point stops the block and the step.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### A generic count for reached records -/

/-- The trace of an `untilReject` execution has length the sum of the counts of its reached
records, whenever every instruction's trace length is a function of its returned record. -/
theorem approxUntilReject_replies_length {X : Type*} (accept : X → Bool) (cnt : X → ℕ) (n : ℕ)
    (p : Fin n → ScoreProgram ι X) (hp : ∀ i x t, Replies (p i) x t → t.length = cnt x)
    {r : Bool × List X} {trace : List (ScoreEvent ι)}
    (hr : Replies (untilReject accept n p) r trace) : trace.length = (r.2.map cnt).sum := by
  induction n generalizing r trace with
  | zero =>
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp
  | succ n ih =>
    obtain ⟨x, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
    have h0 := hp 0 x t₀ h₀
    by_cases hx : accept x = true
    · simp only [hx, ite_true] at h₁
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp h₁
      have := ih (fun i => p i.succ) (fun i x t h => hp i.succ x t h) ht
      simp only [List.length_append, List.map_cons, List.sum_cons, h0, this]
    · simp only [hx] at h₁
      obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp h₁
      simp [h0]

/-- A completed `untilReject` execution returns at most `n` records, and exactly `n` if it
returned success. -/
theorem approxUntilReject_replies_bounds {X : Type*} (accept : X → Bool) (n : ℕ)
    (p : Fin n → ScoreProgram ι X) {r : Bool × List X} {trace : List (ScoreEvent ι)}
    (hr : Replies (untilReject accept n p) r trace) :
    r.2.length ≤ n ∧ (r.1 = true → r.2.length = n) := by
  induction n generalizing r trace with
  | zero =>
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp hr
    simp
  | succ n ih =>
    obtain ⟨x, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
    by_cases hx : accept x = true
    · simp only [hx, ite_true] at h₁
      obtain ⟨tail, ht, rfl⟩ := (replies_map_iff _ _ _ _).mp h₁
      have := ih (fun i => p i.succ) ht
      simp only [List.length_cons]
      exact ⟨by omega, fun h => by have := this.2 h; omega⟩
    · simp only [hx] at h₁
      obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp h₁
      simp

/-! ### The auxiliary test records -/

/-- An auxiliary point, its covariance record, and, if the covariance test accepted, the estimate
at the point and the equal-time statistic against the stored Euler estimate. -/
structure ApproxAuxRecord (J N M : ℕ) (ι : Type u) [Fintype ι] where
  index : ApproxAuxIndex M N
  point : EuclideanSpace ℝ ι
  cov : ApproxCovarianceRecord J ι
  est : Option (ApproxEstimateRecord ι)
  statistic : Option ℝ

variable {N M : ℕ} (hN : 0 < N) (P : ApproxStepParams) (s h : ℝ)
  (mesh : Fin (M + 1) → ℝ)

/-- The auxiliary point `x^{aux}_{ι,r,±}` of the update with nodal data `d`, with
`ω_{u₊} = sinh (u₊ - s) = sinh (3h)` and the Euler look-ahead value `zE = Z^E(u₊)`. -/
def approxAuxPoint (d : Fin M → Fin (N + 1) → E) (zE : E) (p : ApproxAuxIndex M N) : E :=
  retainedAuxPoint hN s mesh d P.Cstar P.ρ (Real.sinh (3 * h)) (approxAuxSign p.2.2) zE p.1 p.2.1

/-- Both tests accepted: the covariance statistic at `L_h` and the equal-time statistic at `𝔏₂⁻¹`. -/
def approxAuxAccept {J : ℕ} (r : ApproxAuxRecord J N M ι) : Bool :=
  approxAccepts r.cov.run.statistic P.κcov P.L &&
    (match r.statistic with
     | some S => approxAccepts S P.κeq P.ℓeq
     | none => false)

/-- The number of score evaluations of a reached auxiliary record. -/
def approxAuxRecordCount {J : ℕ} (r : ApproxAuxRecord J N M ι) : ℕ :=
  if r.est.isSome then 1 + 2 * J + 2 else 1 + 2 * J

/-- The test at one auxiliary point: covariance first; the estimate and the equal-time statistic
are computed only after the covariance test accepts. -/
def approxAuxTestProgram (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E) (gc : E × (Fin P.Jcov → E × E)) (ge : E × E)
    (p : ApproxAuxIndex M N) : ScoreProgram ι (ApproxAuxRecord P.Jcov N M ι) :=
  (approxCovarianceRecordProgram (s + 3 * h) P.a (approxAuxPoint hN P s h mesh d zE p)
      P.Jcov gc).bind fun c =>
    if approxAccepts c.run.statistic P.κcov P.L then
      (approxEstimateRecordProgram .coarse (s + 3 * h) P.a
          (approxAuxPoint hN P s h mesh d zE p) ge).map fun e =>
        ⟨p, approxAuxPoint hN P s h mesh d zE p, c, some e,
          some (approxEqualTime (approxAuxPoint hN P s h mesh d zE p) zE e eulerEst)⟩
    else .done ⟨p, approxAuxPoint hN P s h mesh d zE p, c, none, none⟩

/-- The block of the `2 M J` auxiliary tests of one update, in the order of `approxAuxOrdinal`,
stopping at the first rejection.  The draws of an auxiliary point are read only when it is
reached. -/
def approxAuxBlockProgram (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E)
    (gc : ApproxAuxIndex M N → E × (Fin P.Jcov → E × E)) (ge : ApproxAuxIndex M N → E × E) :
    ScoreProgram ι (Bool × List (ApproxAuxRecord P.Jcov N M ι)) :=
  untilReject (approxAuxAccept P) (approxAuxCount M N) fun l =>
    approxAuxTestProgram hN P s h mesh zE eulerEst d
      (gc ((approxAuxOrdinal M N).symm l)) (ge ((approxAuxOrdinal M N).symm l))
      ((approxAuxOrdinal M N).symm l)

/-! ### Counts -/

theorem approxAuxTestProgram_atMost (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E) (gc : E × (Fin P.Jcov → E × E)) (ge : E × E)
    (p : ApproxAuxIndex M N) :
    CallsAtMost (1 + 2 * P.Jcov + 2)
      (approxAuxTestProgram hN P s h mesh zE eulerEst d gc ge p) := by
  unfold approxAuxTestProgram
  refine (approxCovarianceRecordProgram_exactCalls _ _ _ _ _).atMost.bind _ fun c => ?_
  split
  · exact (approxEstimateRecordProgram_exactCalls .coarse _ _ _ _).atMost.map _ |>.mono (by simp [approxBranchCount])
  · exact .done _ _

theorem approxAuxTestProgram_replies_length (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E) (gc : E × (Fin P.Jcov → E × E)) (ge : E × E)
    (p : ApproxAuxIndex M N) {r : ApproxAuxRecord P.Jcov N M ι} {t : List (ScoreEvent ι)}
    (hr : Replies (approxAuxTestProgram hN P s h mesh zE eulerEst d gc ge p) r t) :
    t.length = approxAuxRecordCount r := by
  unfold approxAuxTestProgram at hr
  obtain ⟨c, t₀, t₁, h₀, h₁, rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
  have h0 := (approxCovarianceRecordProgram_exactCalls _ _ _ _ _).replies_length h₀
  by_cases hx : approxAccepts c.run.statistic P.κcov P.L = true
  · simp only [hx, ite_true] at h₁
    obtain ⟨e, he, rfl⟩ := (replies_map_iff _ _ _ _).mp h₁
    have h1 := (approxEstimateRecordProgram_exactCalls .coarse _ _ _ _).replies_length he
    simp only [approxBranchCount] at h1
    simp [approxAuxRecordCount, h0, h1]
  · simp only [hx] at h₁
    obtain ⟨rfl, rfl⟩ := (replies_done_iff _ _ _).mp h₁
    simp [approxAuxRecordCount, h0]

theorem approxAuxBlockProgram_atMost (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E)
    (gc : ApproxAuxIndex M N → E × (Fin P.Jcov → E × E)) (ge : ApproxAuxIndex M N → E × E) :
    CallsAtMost (approxAuxCount M N * (1 + 2 * P.Jcov + 2))
      (approxAuxBlockProgram hN P s h mesh zE eulerEst d gc ge) :=
  untilReject_atMost _ _ _ _ fun _ => approxAuxTestProgram_atMost hN P s h mesh zE eulerEst d _ _ _

/-- The evaluations of a completed block are the sum of the counts of its reached records. -/
theorem approxAuxBlockProgram_replies_length (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E)
    (gc : ApproxAuxIndex M N → E × (Fin P.Jcov → E × E)) (ge : ApproxAuxIndex M N → E × E)
    {r : Bool × List (ApproxAuxRecord P.Jcov N M ι)} {trace : List (ScoreEvent ι)}
    (hr : Replies (approxAuxBlockProgram hN P s h mesh zE eulerEst d gc ge) r trace) :
    trace.length = (r.2.map approxAuxRecordCount).sum :=
  approxUntilReject_replies_length _ _ _ _
    (fun _ _ _ ht => approxAuxTestProgram_replies_length hN P s h mesh zE eulerEst d _ _ _ ht) hr

theorem approxAuxBlockProgram_replies_count (zE : E) (eulerEst : ApproxEstimateRecord ι)
    (d : Fin M → Fin (N + 1) → E)
    (gc : ApproxAuxIndex M N → E × (Fin P.Jcov → E × E)) (ge : ApproxAuxIndex M N → E × E)
    {r : Bool × List (ApproxAuxRecord P.Jcov N M ι)} {trace : List (ScoreEvent ι)}
    (hr : Replies (approxAuxBlockProgram hN P s h mesh zE eulerEst d gc ge) r trace) :
    r.2.length ≤ approxAuxCount M N ∧ (r.1 = true → r.2.length = approxAuxCount M N) :=
  approxUntilReject_replies_bounds _ _ _ hr

end SqrtDiffusion.Algorithm.Execution
