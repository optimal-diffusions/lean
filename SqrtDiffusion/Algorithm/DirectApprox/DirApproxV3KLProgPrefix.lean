import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgCov

/-! # `main_upper_v3` with the forward KL stage: the prefix of the coarse step

Algorithm `alg:approximate-coarse-step` of `main_upper_v3_sections` (commit `f52185f`), lines 1--3 in their KL form
("Apply the second moment tests at all Euler points `eq:kl-quadrature-nodes`, then the forward KL test; return FAIL on
rejection"), with `sec:approximate-forward-kl-construction`.  The plan and the diff against the mixed-time prefix are in
`docs/implementation/T5-v3-kl-program.md`.

1. the raw cache `m̂_s^cache = m̂_s(z)` (one evaluation, no draw);
2. the starting covariance run `Ŝ_cov` centred at the cache (`2 J_cov` evaluations); its probe arrays are also the `j = 0` array
   of the forward KL statistic (`F̂_{0,i}`: `v_0 = 1`, `a_0 = a_h`, `G_{0,i}`);
3. the second moment test `Ŝ_mom` (tolerance `L_h`) at each Euler point `j = 1, ..., J+1`,
   `v_j = √(1 + θ_j (v₊² - 1))`, `u_j = s + log v_j`, `z_j = z + (v_j - 1) m̂_s^cache`, probes centred at `v_j m̂_s^cache`,
   antithetic pairs `G^± = ± G_{j,i}` and probes `(m̂⁺ - m̂⁻)/(2√a)` (`dirApproxV3KLCovProgram`), `2 J_cov` evaluations each; the last point is the Euler look-ahead `(u₊, Z^E(u₊))`;
4. the forward KL test: **no evaluation and no draw**; its decision is `Tests.approxKLAccepts` of the stored arrays
   `(G_{j,i}, m̂_{j,i}^{est,+}, m̂_{j,i}^{est,-})`, `j = 0, ..., J+1`, at the critical value `κ ℓ` (`P.κmix * P.ℓmix`).

Exact evaluation count by rejecting stage: `1 + 2 J_cov`, `1 + 2 J_cov + j (2 J_cov)` (rejection at the point `j`), and
`1 + 2 J_cov (J + 2)` (KL rejection and ready).  A rejection returns immediately; later draws are not read.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### The draws of one KL coarse step -/

/-- All Gaussian draws that one coarse local step with the forward KL stage may read.  `gauss i j = G_{j,i}` is the Gaussian
direction of probe `i` at the quadrature point `j` (`j = 0` is the starting point, `j = J + 1` the Euler look-ahead point); the
antithetic pair of the probes is `(G_{j,i}, -G_{j,i})`.  There is no draw for the cache and none for the KL test; the Picard
nodes and the validation nodes read one Gaussian each, and the auxiliary tests read antithetic Gaussians as well. -/
structure DirApproxV3KLSeeds (P : DirApproxParams) (ι : Type u) [Fintype ι] where
  gauss : Fin P.Jcov → Fin (P.J + 2) → EuclideanSpace ℝ ι
  rounds : ℕ → Fin P.J → Fin P.J → EuclideanSpace ℝ ι
  auxGauss : ℕ → Posterior.HullIndex P.J → Fin P.Jcov → EuclideanSpace ℝ ι
  residual : Fin P.J → Fin (P.Nval + 1) → EuclideanSpace ℝ ι

/-- The directions `G_{j,i}`, `i < J_cov`, of the quadrature point `j` (the antithetic pair of probe `i` is `(G_{j,i}, -G_{j,i})`). -/
def dirApproxV3KLDirs {P : DirApproxParams} (sd : DirApproxV3KLSeeds P ι) (j : Fin (P.J + 2)) :
    Fin P.Jcov → E :=
  fun i => sd.gauss i j

/-- The antithetic pairs `(G_{j,i}, -G_{j,i})`, `i < J_cov`, of the quadrature point `j`. -/
def dirApproxV3KLPair {P : DirApproxParams} (sd : DirApproxV3KLSeeds P ι) (j : Fin (P.J + 2)) :
    Fin P.Jcov → E × E :=
  dirApproxV3KLPairOf (dirApproxV3KLDirs sd j)

/-- The draws in the form read by the unchanged v3 round-data and residual programs (only `rounds` and `residual` are used
through this conversion; the starting and Euler fields are the antithetic pairs of `gauss` at `j = 0` and `j = J + 1`, the
auxiliary field the pairs of `auxGauss`, and there is no mixed-time draw). -/
def DirApproxV3KLSeeds.toV3 {P : DirApproxParams} (sd : DirApproxV3KLSeeds P ι) : DirApproxV3Seeds P ι where
  startCov := dirApproxV3KLPair sd 0
  eulerCov := dirApproxV3KLPair sd (Fin.last _)
  mixed := (0, 0)
  rounds := sd.rounds
  auxCov k p i := (sd.auxGauss k p i, -sd.auxGauss k p i)
  residual := sd.residual

/-! ### The Euler quadrature points -/

section Geometry
variable (P : DirApproxParams) (s h : ℝ) (z cache : EuclideanSpace ℝ ι)

/-- `v_j = √(1 + θ_j (v₊² - 1))` with `v₊ = e^{3h}` (`eq:kl-quadrature-nodes`). -/
def dirApproxV3KLScale (h : ℝ) (j : Fin (P.J + 2)) : ℝ :=
  Tests.approxKLScale (Real.exp (3 * h)) P.J j

/-- The time `u_j = s + log v_j`. -/
def dirApproxV3KLTime (s h : ℝ) (j : Fin (P.J + 2)) : ℝ :=
  s + Real.log (dirApproxV3KLScale P h j)

/-- The real Euler point `z_j = z + (v_j - 1) m̂_s^cache`. -/
def dirApproxV3KLPoint (h : ℝ) (z cache : EuclideanSpace ℝ ι) (j : Fin (P.J + 2)) : EuclideanSpace ℝ ι :=
  Tests.approxKLPoint (Real.exp (3 * h)) P.J z cache j

/-- The centre `v_j m̂_s^cache = m̂_{u_j}^cache` of the probes at the point `j`. -/
def dirApproxV3KLCenter (h : ℝ) (cache : EuclideanSpace ℝ ι) (j : Fin (P.J + 2)) : EuclideanSpace ℝ ι :=
  dirApproxV3KLScale P h j • cache

theorem dirApproxV3KLScale_zero : dirApproxV3KLScale P h 0 = 1 := by
  simp [dirApproxV3KLScale, Tests.approxKLScale_zero]

theorem dirApproxV3KLScale_last (hh : 0 ≤ h) :
    dirApproxV3KLScale P h (Fin.last _) = Real.exp (3 * h) := by
  have := Tests.approxKLScale_last (vp := Real.exp (3 * h)) (Real.one_le_exp (by linarith)) P.J
  simpa [dirApproxV3KLScale] using this

/-- The point `j = 0` is the starting point with the cache as centre. -/
theorem dirApproxV3KLTime_zero : dirApproxV3KLTime P s h 0 = s := by
  simp [dirApproxV3KLTime, dirApproxV3KLScale_zero]

theorem dirApproxV3KLPoint_zero : dirApproxV3KLPoint P h z cache 0 = z := by
  simp [dirApproxV3KLPoint, Tests.approxKLPoint, Tests.approxKLScale_zero]

theorem dirApproxV3KLCenter_zero : dirApproxV3KLCenter P h cache 0 = cache := by
  simp [dirApproxV3KLCenter, dirApproxV3KLScale_zero]

/-- **The point `j = J + 1` is the Euler look-ahead point** `(s + 3h, Z^E(s + 3h))` with centre `e^{3h} m̂_s^cache`. -/
theorem dirApproxV3KLTime_last (hh : 0 ≤ h) : dirApproxV3KLTime P s h (Fin.last _) = s + 3 * h := by
  simp [dirApproxV3KLTime, dirApproxV3KLScale_last P h hh]

theorem dirApproxV3KLPoint_last (hh : 0 ≤ h) :
    dirApproxV3KLPoint P h z cache (Fin.last _) =
      Tests.cachedEulerPoint z cache (Real.exp (3 * h)) := by
  have := dirApproxV3KLScale_last P h hh
  simp only [dirApproxV3KLPoint, Tests.approxKLPoint, Tests.cachedEulerPoint]
  simpa [dirApproxV3KLScale] using congrArg (fun v : ℝ => z + (v - 1) • cache) this

theorem dirApproxV3KLCenter_last (hh : 0 ≤ h) :
    dirApproxV3KLCenter P h cache (Fin.last _) = dirApproxV3LookAheadCenter h cache := by
  simp [dirApproxV3KLCenter, dirApproxV3LookAheadCenter, dirApproxV3KLScale_last P h hh]

end Geometry

/-! ### The second moment test at one Euler point and the block -/

/-- A quadrature point (index `j`) with the cached covariance record of its second moment test. -/
abbrev DirApproxV3KLEulerRecord (P : DirApproxParams) (ι : Type u) [Fintype ι] :=
  Fin (P.J + 2) × DirApproxV3CovRecord P.Jcov ι

section EulerBlock
variable (P : DirApproxParams) (s h : ℝ) (z cache : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)

/-- The second moment test accepts at the point `j` when `Ŝ_mom ≤ κmom L_h` with the scale factor `v_j` and the cache. -/
def dirApproxV3KLEulerAccept (r : DirApproxV3KLEulerRecord P ι) : Bool :=
  approxAccepts (dirApproxMomentStatistic (dirApproxV3KLScale P h r.1) cache r.2.run) P.κmom P.L

/-- The covariance run at the Euler point `j`: `2 J_cov` evaluations, probes centred at `v_j m̂_s^cache`. -/
def dirApproxV3KLEulerTestProgram (j : Fin (P.J + 2)) : ScoreProgram ι (DirApproxV3KLEulerRecord P ι) :=
  (dirApproxV3KLCovProgram (dirApproxV3KLTime P s h j) P.a (dirApproxV3KLPoint P h z cache j)
      (dirApproxV3KLCenter P h cache j) P.Jcov (dirApproxV3KLDirs sd j)).map fun c => (j, c)

/-- **The block of the second moment tests at the points `j = 1, ..., J+1`**, in this order, stopping at the first
rejection. -/
def dirApproxV3KLEulerBlockProgram : ScoreProgram ι (Bool × List (DirApproxV3KLEulerRecord P ι)) :=
  untilReject (dirApproxV3KLEulerAccept P h cache) (P.J + 1) fun l =>
    dirApproxV3KLEulerTestProgram P s h z cache sd l.succ

theorem dirApproxV3KLEulerTestProgram_exactCalls (j : Fin (P.J + 2)) :
    ExactCalls (2 * P.Jcov) (dirApproxV3KLEulerTestProgram P s h z cache sd j) :=
  (dirApproxV3KLCovProgram_exactCalls _ _ _ _ _ _).map _

/-- The block makes at most `(J + 1) (2 J_cov)` evaluations. -/
theorem dirApproxV3KLEulerBlockProgram_atMost :
    CallsAtMost ((P.J + 1) * (2 * P.Jcov)) (dirApproxV3KLEulerBlockProgram P s h z cache sd) :=
  untilReject_atMost _ _ _ _ fun _ => (dirApproxV3KLEulerTestProgram_exactCalls P s h z cache sd _).atMost

/-- **A completed block makes `(number of reached points)(2 J_cov)` evaluations**; it reaches at most `J + 1` points, and exactly
`J + 1` when it returns success. -/
theorem dirApproxV3KLEulerBlockProgram_replies_count
    {r : Bool × List (DirApproxV3KLEulerRecord P ι)} {trace : List (ScoreEvent ι)}
    (hr : Replies (dirApproxV3KLEulerBlockProgram P s h z cache sd) r trace) :
    trace.length = r.2.length * (2 * P.Jcov) ∧ r.2.length ≤ P.J + 1 ∧ (r.1 = true → r.2.length = P.J + 1) :=
  untilReject_replies_count _ _ _ _
    (fun _ => dirApproxV3KLEulerTestProgram_exactCalls P s h z cache sd _) hr

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The interpreted covariance record at the point `j`. -/
def dirApproxV3KLEulerRecordOf (j : Fin (P.J + 2)) : DirApproxV3CovRecord P.Jcov ι :=
  dirApproxV3KLCovRecordOf score (dirApproxV3KLTime P s h j) P.a (dirApproxV3KLPoint P h z cache j)
    (dirApproxV3KLCenter P h cache j) P.Jcov (dirApproxV3KLDirs sd j)

/-- The raw events of the interpreted test at the point `j`. -/
def dirApproxV3KLEulerEvents (j : Fin (P.J + 2)) : List (ScoreEvent ι) :=
  dirApproxV3KLCovEvents score (dirApproxV3KLTime P s h j) P.a (dirApproxV3KLPoint P h z cache j)
    (dirApproxV3KLCenter P h cache j) P.Jcov (dirApproxV3KLDirs sd j)

theorem run_dirApproxV3KLEulerTestProgram (ha : 0 < P.a) (j : Fin (P.J + 2)) :
    run score (dirApproxV3KLEulerTestProgram P s h z cache sd j) =
      ((j, dirApproxV3KLEulerRecordOf P s h z cache sd score j),
        dirApproxV3KLEulerEvents P s h z cache sd score j) := by
  unfold dirApproxV3KLEulerTestProgram
  rw [run_map, run_dirApproxV3KLCovProgram score _ P.a ha]
  rfl

/-- The potential records of the block (the point `j = l + 1` at position `l`). -/
def dirApproxV3KLEulerPotentialRecord (l : Fin (P.J + 1)) : DirApproxV3KLEulerRecord P ι :=
  (l.succ, dirApproxV3KLEulerRecordOf P s h z cache sd score l.succ)

/-- The result of the interpreted block: the reached records, and whether all `J + 1` tests passed. -/
def dirApproxV3KLEulerBlockPotential : Bool × List (DirApproxV3KLEulerRecord P ι) :=
  untilRejectValues (dirApproxV3KLEulerAccept P h cache) (P.J + 1)
    (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)

/-- The raw events of the reached points, in order. -/
def dirApproxV3KLEulerBlockEvents : List (ScoreEvent ι) :=
  ((List.ofFn fun l : Fin (P.J + 1) => dirApproxV3KLEulerEvents P s h z cache sd score l.succ).take
    (dirApproxV3KLEulerBlockPotential P s h z cache sd score).2.length).flatten

theorem run_dirApproxV3KLEulerBlockProgram (ha : 0 < P.a) :
    run score (dirApproxV3KLEulerBlockProgram P s h z cache sd) =
      (dirApproxV3KLEulerBlockPotential P s h z cache sd score,
        dirApproxV3KLEulerBlockEvents P s h z cache sd score) := by
  unfold dirApproxV3KLEulerBlockProgram dirApproxV3KLEulerBlockPotential dirApproxV3KLEulerBlockEvents
  exact approxRun_untilReject score (dirApproxV3KLEulerAccept P h cache) (P.J + 1) _ _ _
    (fun l => run_dirApproxV3KLEulerTestProgram P s h z cache sd score ha l.succ)

/-- The number of reached points is at most `J + 1`, and exactly `J + 1` after success. -/
theorem dirApproxV3KLEulerBlockPotential_length (ha : 0 < P.a) :
    (dirApproxV3KLEulerBlockPotential P s h z cache sd score).2.length ≤ P.J + 1 ∧
      ((dirApproxV3KLEulerBlockPotential P s h z cache sd score).1 = true →
        (dirApproxV3KLEulerBlockPotential P s h z cache sd score).2.length = P.J + 1) := by
  have hr := run_replies score (dirApproxV3KLEulerBlockProgram P s h z cache sd)
  rw [run_dirApproxV3KLEulerBlockProgram P s h z cache sd score ha] at hr
  exact (dirApproxV3KLEulerBlockProgram_replies_count P s h z cache sd hr).2

theorem dirApproxV3KLEulerBlockEvents_length (ha : 0 < P.a) :
    (dirApproxV3KLEulerBlockEvents P s h z cache sd score).length =
      (dirApproxV3KLEulerBlockPotential P s h z cache sd score).2.length * (2 * P.Jcov) := by
  have hr := run_replies score (dirApproxV3KLEulerBlockProgram P s h z cache sd)
  rw [run_dirApproxV3KLEulerBlockProgram P s h z cache sd score ha] at hr
  exact (dirApproxV3KLEulerBlockProgram_replies_count P s h z cache sd hr).1

/-- A block returns exactly a prefix of the potential records, ending at the first rejection. -/
theorem dirApproxV3KLEulerBlockPotential_prefix :
    (dirApproxV3KLEulerBlockPotential P s h z cache sd score).2 =
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)).take
        (dirApproxV3KLEulerBlockPotential P s h z cache sd score).2.length := by
  unfold dirApproxV3KLEulerBlockPotential
  exact untilRejectValues_take _ _ _

/-- A successful block returns all `J + 1` potential records. -/
theorem dirApproxV3KLEulerBlockPotential_pass
    (hp : (dirApproxV3KLEulerBlockPotential P s h z cache sd score).1 = true) (ha : 0 < P.a) :
    (dirApproxV3KLEulerBlockPotential P s h z cache sd score).2 =
      List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score) := by
  have hlen := (dirApproxV3KLEulerBlockPotential_length P s h z cache sd score ha).2 hp
  rw [dirApproxV3KLEulerBlockPotential_prefix P s h z cache sd score, hlen]
  simp

/-- The block passes iff every second moment test of the points `j = 1, ..., J+1` accepts. -/
theorem dirApproxV3KLEulerBlockPotential_flag_iff :
    (dirApproxV3KLEulerBlockPotential P s h z cache sd score).1 = true ↔
      ∀ l : Fin (P.J + 1), dirApproxV3KLEulerAccept P h cache
        (dirApproxV3KLEulerPotentialRecord P s h z cache sd score l) = true := by
  unfold dirApproxV3KLEulerBlockPotential
  generalize dirApproxV3KLEulerPotentialRecord P s h z cache sd score = v
  generalize P.J + 1 = n at v
  induction n with
  | zero => simp [untilRejectValues]
  | succ n ih =>
    by_cases h0 : dirApproxV3KLEulerAccept P h cache (v 0) = true
    · simp only [untilRejectValues, h0, ite_true, ih, Fin.forall_fin_succ, true_and]
    · simp only [untilRejectValues, h0, ite_false, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨0, h0⟩

end EulerBlock

/-! ### The stored arrays and the forward KL decision -/

section KL
variable {Jc : ℕ} {J : ℕ}

/-- The record of the point `j` among the stored records: the starting record at `j = 0`, the `j`-th entry of the
Euler records at `j ≥ 1`; `none` if the point was not reached. -/
def dirApproxV3KLRecordAt (c0 : DirApproxV3CovRecord Jc ι)
    (cs : List (Fin (J + 2) × DirApproxV3CovRecord Jc ι)) (j : Fin (J + 2)) :
    Option (DirApproxV3CovRecord Jc ι) :=
  if j.val = 0 then some c0 else (cs[j.val - 1]?).map Prod.snd

/-- The stored positive estimates `m̂_{j,i}^{est,+}` (`0` at a point that was not reached). -/
def dirApproxV3KLPlus (c0 : DirApproxV3CovRecord Jc ι) (cs : List (Fin (J + 2) × DirApproxV3CovRecord Jc ι))
    (i : Fin Jc) (j : Fin (J + 2)) : EuclideanSpace ℝ ι :=
  match dirApproxV3KLRecordAt c0 cs j with
  | some r => r.run.plusEstimates i
  | none => 0

/-- The stored negative estimates `m̂_{j,i}^{est,-}`. -/
def dirApproxV3KLMinus (c0 : DirApproxV3CovRecord Jc ι) (cs : List (Fin (J + 2) × DirApproxV3CovRecord Jc ι))
    (i : Fin Jc) (j : Fin (J + 2)) : EuclideanSpace ℝ ι :=
  match dirApproxV3KLRecordAt c0 cs j with
  | some r => r.run.minusEstimates i
  | none => 0

/-- The stored Gaussian directions `G_{j,i}` (the positive member of the stored pair). -/
def dirApproxV3KLDirection (c0 : DirApproxV3CovRecord Jc ι)
    (cs : List (Fin (J + 2) × DirApproxV3CovRecord Jc ι)) (i : Fin Jc) (j : Fin (J + 2)) :
    EuclideanSpace ℝ ι :=
  match dirApproxV3KLRecordAt c0 cs j with
  | some r => (r.seeds i).1
  | none => 0

variable (P : DirApproxParams)

/-- The statistic `Ŝ_KL` (`eq:forward-kl-statistic`) of the stored arrays. -/
def dirApproxV3KLStatistic (h : ℝ) (z cache : EuclideanSpace ℝ ι)
    (c0 : DirApproxV3CovRecord P.Jcov ι) (cs : List (DirApproxV3KLEulerRecord P ι)) : ℝ :=
  Tests.approxKLStatistic (Real.exp (3 * h)) P.a P.J P.Jcov z cache
    (dirApproxV3KLDirection c0 cs) (dirApproxV3KLPlus c0 cs) (dirApproxV3KLMinus c0 cs)

/-- **The forward KL test**: acceptance of the statistic of the stored arrays at the critical value `κ ℓ`
(`κ = P.κmix`, `ℓ = 𝔏₂⁻¹ = P.ℓmix`). -/
def dirApproxV3KLAccept (h : ℝ) (z cache : EuclideanSpace ℝ ι)
    (c0 : DirApproxV3CovRecord P.Jcov ι) (cs : List (DirApproxV3KLEulerRecord P ι)) : Bool :=
  approxAccepts (dirApproxV3KLStatistic P h z cache c0 cs) P.κmix P.ℓmix

/-- **The decision of the forward KL test is `Tests.approxKLAccepts` of the stored arrays.** -/
theorem dirApproxV3KLAccept_iff (h : ℝ) (z cache : EuclideanSpace ℝ ι)
    (c0 : DirApproxV3CovRecord P.Jcov ι) (cs : List (DirApproxV3KLEulerRecord P ι)) :
    dirApproxV3KLAccept P h z cache c0 cs = true ↔
      Tests.approxKLAccepts (Real.exp (3 * h)) P.a P.J P.Jcov z cache
        (dirApproxV3KLDirection c0 cs) (dirApproxV3KLPlus c0 cs) (dirApproxV3KLMinus c0 cs)
        (P.κmix * P.ℓmix) := by
  simp [dirApproxV3KLAccept, approxAccepts_iff, Tests.approxKLAccepts, dirApproxV3KLStatistic]

end KL

/-! ### Prefix results -/

/-- The data computed so far, by rejecting stage.  `eulerRejected` carries the records of the reached points (the last one
rejected), `klRejected` and `ready` all `J + 1` records.  `ready` is not a local sample.  Every stage keeps the raw cache. -/
inductive DirApproxV3KLPrefixResult (P : DirApproxParams) (ι : Type u) [Fintype ι] where
  | startRejected (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord P.Jcov ι)
  | eulerRejected (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord P.Jcov ι)
      (cs : List (DirApproxV3KLEulerRecord P ι))
  | klRejected (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord P.Jcov ι)
      (cs : List (DirApproxV3KLEulerRecord P ι))
  | ready (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord P.Jcov ι)
      (cs : List (DirApproxV3KLEulerRecord P ι))

namespace DirApproxV3KLPrefixResult
variable {P : DirApproxParams}

def isReady : DirApproxV3KLPrefixResult P ι → Bool
  | .ready .. => true
  | _ => false

/-- The raw cache evaluated at the start of the step. -/
def cache : DirApproxV3KLPrefixResult P ι → EuclideanSpace ℝ ι
  | .startRejected c .. => c
  | .eulerRejected c .. => c
  | .klRejected c .. => c
  | .ready c .. => c

/-- Score evaluations of the prefix as a function of the rejecting stage. -/
def count (P : DirApproxParams) : DirApproxV3KLPrefixResult P ι → ℕ
  | .startRejected .. => 1 + 2 * P.Jcov
  | .eulerRejected _ _ cs => 1 + 2 * P.Jcov + cs.length * (2 * P.Jcov)
  | .klRejected .. => 1 + 2 * P.Jcov + (P.J + 1) * (2 * P.Jcov)
  | .ready .. => 1 + 2 * P.Jcov + (P.J + 1) * (2 * P.Jcov)

end DirApproxV3KLPrefixResult

section Prefix
variable (P : DirApproxParams) (s h : ℝ) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)

/-- The stages 3 and 4 after the starting test `c0` accepted: the block of second moment tests, then the forward KL test on the
stored arrays (no further evaluation). -/
def dirApproxV3KLPrefixAfterStart (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord P.Jcov ι) :
    ScoreProgram ι (DirApproxV3KLPrefixResult P ι) :=
  (dirApproxV3KLEulerBlockProgram P s h z cache sd).map fun blk =>
    if blk.1 then
      if dirApproxV3KLAccept P h z cache c0 blk.2 then .ready cache c0 blk.2 else .klRejected cache c0 blk.2
    else .eulerRejected cache c0 blk.2

/-- **The v3 prefix with the forward KL stage and immediate rejection**: the raw cache, the starting `Ŝ_cov` test centred at it,
the second moment tests at the points `j = 1, ..., J+1`, then the forward KL test. -/
def dirApproxV3KLPrefixProgram : ScoreProgram ι (DirApproxV3KLPrefixResult P ι) :=
  (dirApproxV3CacheProgram s z).bind fun cache =>
    (dirApproxV3KLCovProgram s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)).bind fun c0 =>
      if approxAccepts c0.run.statistic P.κmom P.L then dirApproxV3KLPrefixAfterStart P s h z sd cache c0
      else .done (.startRejected cache c0)

theorem dirApproxV3KLPrefixAfterStart_atMost (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord P.Jcov ι) :
    CallsAtMost ((P.J + 1) * (2 * P.Jcov)) (dirApproxV3KLPrefixAfterStart P s h z sd cache c0) :=
  (dirApproxV3KLEulerBlockProgram_atMost P s h z cache sd).map _

/-- **The prefix makes at most `1 + 2 J_cov (J + 2)` evaluations**
(`1 + 2 J_cov + (J + 1)(2 J_cov)`). -/
theorem dirApproxV3KLPrefixProgram_atMost :
    CallsAtMost (1 + (2 * P.Jcov + (P.J + 1) * (2 * P.Jcov))) (dirApproxV3KLPrefixProgram P s h z sd) := by
  unfold dirApproxV3KLPrefixProgram
  refine CallsAtMost.bind (dirApproxV3CacheProgram_exactCalls s z).atMost _ fun cache => ?_
  refine CallsAtMost.bind (dirApproxV3KLCovProgram_exactCalls s P.a z cache P.Jcov _).atMost _ fun c0 => ?_
  split
  · exact dirApproxV3KLPrefixAfterStart_atMost P s h z sd cache c0
  · exact (CallsAtMost.done _ _).mono (Nat.zero_le _)

/-! ### Interpreted prefix -/

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The result after the starting test accepted, as a function of the cache and the starting record. -/
def dirApproxV3KLAfterStartPotential (cache : EuclideanSpace ℝ ι) (c0 : DirApproxV3CovRecord P.Jcov ι) :
    DirApproxV3KLPrefixResult P ι :=
  let blk := dirApproxV3KLEulerBlockPotential P s h z cache sd score
  if blk.1 then
    if dirApproxV3KLAccept P h z cache c0 blk.2 then .ready cache c0 blk.2 else .klRejected cache c0 blk.2
  else .eulerRejected cache c0 blk.2

/-- Proof denotation of the interpreted prefix. -/
def dirApproxV3KLPrefixPotential : DirApproxV3KLPrefixResult P ι :=
  let cache := Oracle.normalizedField score s z
  let c0 := dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)
  if approxAccepts c0.run.statistic P.κmom P.L then dirApproxV3KLAfterStartPotential P s h z sd score cache c0
  else .startRejected cache c0

/-- The raw events of the interpreted prefix: only the reached stages. -/
def dirApproxV3KLPrefixEvents : List (ScoreEvent ι) :=
  let cache := Oracle.normalizedField score s z
  let c0 := dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)
  scoreEvent score (dirApproxV3CacheEvaluation s z) ::
    (dirApproxV3KLCovEvents score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0) ++
      if approxAccepts c0.run.statistic P.κmom P.L then dirApproxV3KLEulerBlockEvents P s h z cache sd score
      else [])

/-- **Interpreted v3 prefix with the forward KL stage and immediate rejection.**  The result is the potential record of the
reached stages; a rejection at a stage leaves the later draws unread. -/
theorem run_dirApproxV3KLPrefixProgram (ha : 0 < P.a) :
    run score (dirApproxV3KLPrefixProgram P s h z sd) =
      (dirApproxV3KLPrefixPotential P s h z sd score, dirApproxV3KLPrefixEvents P s h z sd score) := by
  unfold dirApproxV3KLPrefixProgram
  simp only [run_bind, run_dirApproxV3CacheProgram, run_dirApproxV3KLCovProgram score s P.a ha]
  by_cases h0 : approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z)
      P.Jcov (dirApproxV3KLDirs sd 0)).run.statistic P.κmom P.L = true
  · simp only [h0, ite_true]
    unfold dirApproxV3KLPrefixAfterStart
    simp only [run_map, run_dirApproxV3KLEulerBlockProgram P s h z _ sd score ha]
    simp [dirApproxV3KLPrefixPotential, dirApproxV3KLPrefixEvents, dirApproxV3KLAfterStartPotential, h0]
  · simp [ScoreProgram.run, dirApproxV3KLPrefixPotential, dirApproxV3KLPrefixEvents, h0]

/-- **Exact evaluation count of the interpreted KL prefix, including early rejection**: the number of raw events is the count of
the stage that returned. -/
theorem dirApproxV3KLPrefixEvents_length (ha : 0 < P.a) :
    (dirApproxV3KLPrefixEvents P s h z sd score).length =
      (dirApproxV3KLPrefixPotential P s h z sd score).count P := by
  have hc' := fun u x c g => dirApproxV3KLCovEvents_length score u P.a ha x c P.Jcov g
  unfold dirApproxV3KLPrefixEvents dirApproxV3KLPrefixPotential dirApproxV3KLAfterStartPotential
  by_cases h0 : approxAccepts (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z)
      P.Jcov (dirApproxV3KLDirs sd 0)).run.statistic P.κmom P.L = true
  · have hb := dirApproxV3KLEulerBlockEvents_length P s h z (Oracle.normalizedField score s z) sd score ha
    have hl := dirApproxV3KLEulerBlockPotential_length P s h z (Oracle.normalizedField score s z) sd score ha
    by_cases h1 : (dirApproxV3KLEulerBlockPotential P s h z (Oracle.normalizedField score s z) sd score).1 = true
    · have := hl.2 h1
      by_cases h2 : dirApproxV3KLAccept P h z (Oracle.normalizedField score s z)
          (dirApproxV3KLCovRecordOf score s P.a z (Oracle.normalizedField score s z) P.Jcov
            (dirApproxV3KLDirs sd 0))
          (dirApproxV3KLEulerBlockPotential P s h z (Oracle.normalizedField score s z) sd score).2 = true
      · simp [h0, h1, h2, hc', hb, this, DirApproxV3KLPrefixResult.count]
        ring
      · simp [h0, h1, h2, hc', hb, this, DirApproxV3KLPrefixResult.count]
        ring
    · simp [h0, h1, hc', hb, DirApproxV3KLPrefixResult.count]
      ring
  · simp [h0, hc', DirApproxV3KLPrefixResult.count]
    ring

/-- The cache of every prefix result is the raw evaluation `m̂_s(z)`. -/
theorem dirApproxV3KLPrefixPotential_cache :
    (dirApproxV3KLPrefixPotential P s h z sd score).cache = Oracle.normalizedField score s z := by
  unfold dirApproxV3KLPrefixPotential dirApproxV3KLAfterStartPotential
  dsimp only
  split_ifs <;> rfl

/-- **A ready prefix** is the potential record of every stage: the cache is the raw evaluation `m̂_s(z)`, the starting record is
the cache-centred run, the Euler records are those of all `J + 1` points, and every second moment test and the forward KL test
accepted. -/
theorem dirApproxV3KLPrefixPotential_ready (ha : 0 < P.a) (cache c0 cs)
    (hr : dirApproxV3KLPrefixPotential P s h z sd score = .ready cache c0 cs) :
    cache = Oracle.normalizedField score s z ∧
      c0 = dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0) ∧
      cs = List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score) ∧
      approxAccepts c0.run.statistic P.κmom P.L = true ∧
      (∀ l : Fin (P.J + 1), dirApproxV3KLEulerAccept P h cache
        (dirApproxV3KLEulerPotentialRecord P s h z cache sd score l) = true) ∧
      dirApproxV3KLAccept P h z cache c0 cs = true := by
  unfold dirApproxV3KLPrefixPotential dirApproxV3KLAfterStartPotential at hr
  dsimp only at hr
  split_ifs at hr with h0 h1 h2
  cases hr
  refine ⟨rfl, rfl, dirApproxV3KLEulerBlockPotential_pass P s h z _ sd score h1 ha, h0,
    (dirApproxV3KLEulerBlockPotential_flag_iff P s h z _ sd score).1 h1, h2⟩

/-- A KL rejection has passed every second moment test and rejected on the stored arrays. -/
theorem dirApproxV3KLPrefixPotential_klRejected (ha : 0 < P.a) (cache c0 cs)
    (hr : dirApproxV3KLPrefixPotential P s h z sd score = .klRejected cache c0 cs) :
    cache = Oracle.normalizedField score s z ∧
      c0 = dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0) ∧
      cs = List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score) ∧
      approxAccepts c0.run.statistic P.κmom P.L = true ∧
      (∀ l : Fin (P.J + 1), dirApproxV3KLEulerAccept P h cache
        (dirApproxV3KLEulerPotentialRecord P s h z cache sd score l) = true) ∧
      dirApproxV3KLAccept P h z cache c0 cs = false := by
  unfold dirApproxV3KLPrefixPotential dirApproxV3KLAfterStartPotential at hr
  dsimp only at hr
  split_ifs at hr with h0 h1 h2
  cases hr
  exact ⟨rfl, rfl, dirApproxV3KLEulerBlockPotential_pass P s h z _ sd score h1 ha, h0,
    (dirApproxV3KLEulerBlockPotential_flag_iff P s h z _ sd score).1 h1, by simpa using h2⟩

/-! ### The stored arrays are the exact-field probes of `KLStatistic.lean` -/

theorem dirApproxV3KLProbe_zero (cache : EuclideanSpace ℝ ι) (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι) :
    Tests.approxKLProbe field s (Real.exp (3 * h)) P.a P.J z cache 0 g =
      Tests.covarianceProbeEstimate field s P.a z cache g := by
  have e1 := dirApproxV3KLTime_zero P s h
  have e2 := dirApproxV3KLPoint_zero P h z cache
  have e3 := dirApproxV3KLCenter_zero P h cache
  simp only [dirApproxV3KLTime, dirApproxV3KLPoint, dirApproxV3KLCenter, dirApproxV3KLScale] at e1 e2 e3
  simp only [Tests.approxKLProbe, e1, e2, e3]

/-- **The stored arrays of a completed prefix are the field-level arrays of `approxKLFieldStatistic`.**  With the records of the
potential run (the starting record at the cache and all `J + 1` Euler records), the statistic of the stored arrays is
`approxKLFieldStatistic` of the score field with the directions `G_{j,i}`. -/
theorem dirApproxV3KLStatistic_eq_field (cache : EuclideanSpace ℝ ι) :
    dirApproxV3KLStatistic P h z cache
        (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
        (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) =
      Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov z cache
        sd.gauss := by
  have hrec : ∀ (j : Fin (P.J + 2)),
      dirApproxV3KLRecordAt (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
        (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) j =
      some (if j.val = 0 then dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)
            else dirApproxV3KLEulerRecordOf P s h z cache sd score j) := by
    intro j
    unfold dirApproxV3KLRecordAt
    by_cases hj : j.val = 0
    · simp [hj]
    · have hl : j.val - 1 < P.J + 1 := by omega
      have hj' : (⟨j.val - 1, hl⟩ : Fin (P.J + 1)).succ = j := by
        ext; simp; omega
      simp only [hj, ↓reduceIte, List.getElem?_ofFn, hl, dite_true,
        dirApproxV3KLEulerPotentialRecord, hj']
      rfl
  have hP : ∀ i j, dirApproxV3KLPlus
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i j =
      Tests.approxKLProbe (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J z cache j (sd.gauss i j) := by
    intro i j
    unfold dirApproxV3KLPlus
    rw [hrec j]
    by_cases hj : j.val = 0
    · have : j = 0 := Fin.ext hj
      subst this
      simp only [Fin.val_zero, ↓reduceIte]
      rw [dirApproxV3KLProbe_zero P s h z cache]
      rfl
    · simp only [hj, ↓reduceIte]
      rfl
  have hM : ∀ i j, dirApproxV3KLMinus
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i j =
      Tests.approxKLProbe (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J z cache j (-sd.gauss i j) := by
    intro i j
    unfold dirApproxV3KLMinus
    rw [hrec j]
    by_cases hj : j.val = 0
    · have : j = 0 := Fin.ext hj
      subst this
      simp only [Fin.val_zero, ↓reduceIte]
      rw [dirApproxV3KLProbe_zero P s h z cache]
      rfl
    · simp only [hj, ↓reduceIte]
      rfl
  have hG : ∀ i j, dirApproxV3KLDirection
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i j = sd.gauss i j := by
    intro i j
    unfold dirApproxV3KLDirection
    rw [hrec j]
    by_cases hj : j.val = 0
    · have : j = 0 := Fin.ext hj
      subst this
      rfl
    · simp only [hj, ↓reduceIte]
      rfl
  unfold dirApproxV3KLStatistic Tests.approxKLStatistic Tests.approxKLFieldStatistic Tests.approxKLFieldReplica
  congr 1
  funext i
  have e1 : (dirApproxV3KLDirection
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i) = sd.gauss i :=
    funext (hG i)
  have e2 : (dirApproxV3KLPlus
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i) =
      fun j => Tests.approxKLProbe (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J z cache j
        (sd.gauss i j) := funext (hP i)
  have e3 : (dirApproxV3KLMinus
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i) =
      fun j => Tests.approxKLProbe (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J z cache j
        (-sd.gauss i j) := funext (hM i)
  rw [e1, e2, e3]

/-- **The point `j = J + 1` is the Euler look-ahead test of the mixed-time prefix** (`dirApproxV3PrefixProgram`): the same time
`s + 3h`, nominal point `Z^E(u₊)`, centre `e^{3h} m̂_s^cache` and moment statistic, with the antithetic pairs of `gauss · (J+1)`. -/
theorem dirApproxV3KLEulerRecordOf_last (hh : 0 ≤ h) :
    dirApproxV3KLEulerRecordOf P s h z cache sd score (Fin.last _) =
      dirApproxV3KLCovRecordOf score (s + 3 * h) P.a (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
        (dirApproxV3LookAheadCenter h cache) P.Jcov (dirApproxV3KLDirs sd (Fin.last _)) := by
  unfold dirApproxV3KLEulerRecordOf
  rw [dirApproxV3KLTime_last P s h hh, dirApproxV3KLPoint_last P h z cache hh,
    dirApproxV3KLCenter_last P h cache hh]

theorem dirApproxV3KLEulerAccept_last (hh : 0 ≤ h) (r : DirApproxV3CovRecord P.Jcov ι) :
    dirApproxV3KLEulerAccept P h cache (Fin.last _, r) =
      approxAccepts (dirApproxMomentStatistic (Real.exp (3 * h)) cache r.run) P.κmom P.L := by
  simp [dirApproxV3KLEulerAccept, dirApproxV3KLScale_last P h hh]

end Prefix

end SqrtDiffusion.Algorithm.Execution
