import SqrtDiffusion.Complexity.V3Count.VirtualFailures
import SqrtDiffusion.Algorithm.V3GridTime
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSourceCompleteness

/-! # `prop:count` (`top_down_proof.tex`, l. 1913--1950): the count of score evaluations before the first exception

`docs/implementation/V3-count.md`.

The proof of `prop:count` has three facts: `lem:rejection` (an executed rejection before the first exception is a virtual
failure), `prop:virtual-failures`, and `lem:last-coarse-acceptance` (no rejection at `h ≤ 2h_f`).

* `V3Run`: an execution of the coarse steps of the adaptive loop on the grid `V3Grid.ofReference S.sched`, recorded up to the first
  exception: the executed coarse steps (a list of potential intervals), the executed boundary steps, and for each potential
  interval `p` the history `q p = (z, seeds)` of the step (starting point and seeds), whose outcome is the program's
  `dirApproxV3KLCoarsePotential`.  `V3Run.rejected p` is `p` executed and the program rejects.
* `V3Run.Linked run Z ω`: the link of the abstract run to the program and to the exact diffusion `Z` (the interface of the
  adaptive controller, plan item T8): the bookkeeping of the loop (`steps_potential`, `steps_nodup`, `boundary_*`,
  `parent_rejected`: a rejected interval is replaced by its two halves) and the two facts of "before the first exception" for every
  executed coarse step: `start_eq` (its starting point is `Z_s`, `lem:comparison-exact`) and `no_exception` (the history is
  outside `dirKLSourceException`, the manuscript's first exception at that step).
* `valid_of_linked`: `V3AdaptiveHistory.Valid` for the virtual failure `¬ VirtualCerts` at `Z_s`, using `rejection_of_virtual_certs_source`
  (`lem:rejection`) for `rejection_virtual` and `lastCoarse_acceptance_approx_source_of_le` (`lem:last-coarse-acceptance`) for
  `no_reject_below_two_hF`.
* `count_of_virtual_failures`: `prop:count`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical

namespace SqrtDiffusion.Complexity.V3Count

open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
open SqrtDiffusion.Complexity.V3Mmse

section Run

variable (S : DirApproxSchedData)

/-- The recorded execution of the adaptive loop on the grid of `S` up to the first exception. -/
structure V3Run where
  /-- the executed coarse steps (potential intervals), in order -/
  steps : List (Σ _ : ℕ, ℕ)
  /-- the executed boundary steps -/
  boundary : List ℕ
  /-- the history `(starting point, seeds)` of the coarse step on the potential interval `p` -/
  q : ∀ p : Σ _ : ℕ, ℕ, EuclideanSpace ℝ (Fin S.data.d) ×
    DirApproxV3KLFlat (schedParams S ((V3Grid.ofReference S.sched).mesh p.1)) (Fin S.data.d)

variable {S}

/-- The coarse step on `p` rejects: it is executed and the program's coarse local step does not accept. -/
def V3Run.rejected (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (run : V3Run S) (p : Σ _ : ℕ, ℕ) : Prop :=
  p ∈ run.steps ∧ ¬ (dirApproxV3KLCoarsePotential
    (schedParams S ((V3Grid.ofReference S.sched).mesh p.1))
    (schedParams_two_le_J S ((V3Grid.ofReference S.sched).mesh p.1))
    (schedParams_Nval_pos S ((V3Grid.ofReference S.sched).mesh p.1)) ((V3Grid.ofReference S.sched).start p)
    ((V3Grid.ofReference S.sched).mesh p.1) (run.q p).1 (dirApproxV3KLToSeeds (run.q p).2) score).accepted = true

/-- The abstract history of the run. -/
def V3Run.toHistory (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (run : V3Run S) : V3AdaptiveHistory where
  coarseSteps := run.steps
  boundarySteps := run.boundary
  rejected := run.rejected score

/-- **The link of a run to the program and to the exact diffusion** (adaptive controller interface): the dyadic bookkeeping of the
loop and, for every executed coarse step before the first exception, that its starting point is the exact diffusion `Z_s` and
that its history is outside the exception `dirKLSourceException`. -/
structure V3Run.Linked (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (run : V3Run S) {Ω : Type*} (Z : ℝ → Ω → EuclideanSpace ℝ (Fin S.data.d)) (ω : Ω) : Prop where
  steps_potential : ∀ p ∈ run.steps, p ∈ (V3Grid.ofReference S.sched).coarse
  steps_nodup : run.steps.Nodup
  boundary_potential : ∀ b ∈ run.boundary, b < (V3Grid.ofReference S.sched).boundaryCount
  boundary_nodup : run.boundary.Nodup
  parent_rejected : ∀ p ∈ run.steps, 0 < p.1 →
    V3Grid.parent p ∈ run.steps ∧ run.rejected score (V3Grid.parent p)
  start_eq : ∀ p ∈ run.steps, (run.q p).1 = Z ((V3Grid.ofReference S.sched).start p) ω
  no_exception : ∀ p ∈ run.steps, run.q p ∉ dirKLSourceException S ((V3Grid.ofReference S.sched).mesh p.1) prior score
    ((V3Grid.ofReference S.sched).start p) dirKLRepConst

/-- **`V3AdaptiveHistory.Valid` for a linked run** (the bridge of `rejection_virtual` and `no_reject_below_two_hF`): every executed
rejection is a virtual failure at `Z_s` (`lem:rejection`, `rejection_of_virtual_certs_source`) and no coarse step with `h ≤ 2h_f` is
rejected (`lem:last-coarse-acceptance`, `lastCoarse_acceptance_approx_source_of_le`). -/
theorem valid_of_linked {prior : Measure (EuclideanSpace ℝ (Fin S.data.d))} [IsProbabilityMeasure prior]
    {score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
    (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞) (hscore : Measurable (Function.uncurry score))
    (εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log S.data.delta / 2) εsc)
    {cv : ℝ} (hcv0 : 0 ≤ cv) (hcv : cv ≤ S.X.κ / 32000)
    {Ω : Type*} {Z : ℝ → Ω → EuclideanSpace ℝ (Fin S.data.d)} {ω : Ω} {run : V3Run S}
    (hL : V3Run.Linked prior score run Z ω) :
    (run.toHistory score).Valid (V3Grid.ofReference S.sched) (virtualFailure S prior cv Z ω) := by
  refine ⟨hL.steps_potential, hL.steps_nodup, hL.boundary_potential, hL.boundary_nodup, hL.parent_rejected,
    fun p hp => hp.1, ?_, ?_⟩
  · -- no rejection at `h ≤ 2 h_f`
    intro p hp
    by_contra hcon
    have hcon' : (V3Grid.ofReference S.sched).mesh p.1 ≤ 2 * (V3Grid.ofReference S.sched).hF := not_lt.mp hcon
    obtain ⟨hF, hhi, hu⟩ := V3GridTime.coarse_hu S (hL.steps_potential p hp.1)
    exact hp.2 (lastCoarse_acceptance_approx_source_of_le G prior hF.le hhi hprior score hscore _ _ εsc hass hu GLc hcon' le_rfl _
      (hL.no_exception p hp.1))
  · -- an executed rejection is a virtual failure
    intro p hp
    refine ⟨hL.steps_potential p hp.1, fun hV => ?_⟩
    obtain ⟨hF, hhi, hu⟩ := V3GridTime.coarse_hu S (hL.steps_potential p hp.1)
    apply hp.2
    have := rejection_of_virtual_certs_source G prior hF.le hhi hprior score hscore _ _ εsc hass hu hcv0 hcv le_rfl (run.q p)
      (hL.no_exception p hp.1) (by rw [hL.start_eq p hp.1]; exact hV)
    exact this

end Run


section Count

variable {S : DirApproxSchedData}
variable {prior : Measure (EuclideanSpace ℝ (Fin S.data.d))} [IsProbabilityMeasure prior]
variable {score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)}

/-- **`prop:count`** (`top_down_proof.tex`, l. 1913--1950).  Let `Z` be the exact diffusion (a process with `Z_s ∼ q_s`), let
`run ω` be the recorded executions of the adaptive loop up to the first exception, linked to the program and to `Z`
(`V3Run.Linked`), and let the virtual failure be `¬ VirtualCerts` at `Z_s` (`virtualFailure`).  Then:

* before the first exception the query count is at most `Q_good = W_0 + 2 A_loc ∑_h 𝓕_h`
  (`V3Grid.queryCount_le_Qgood`, `valid_of_linked`);
* no coarse step of length at most `2h_f` is rejected (`lem:last-coarse-acceptance`);
* `W_0 ≤ n₀ 𝔏₂^C` (`V3GridCountSchedule.W0_le`);
* `E(Q_good - W_0)² ≤ V_0 = d⋆ 𝔏₂^{C_V}` (`V3GridCountSchedule.Qgood_second_moment`, `virtual_failures`).

The remaining hypotheses are the schedule calibrations not contained in `DirApproxCalibration`: `hsmall`
(`|β_g| ≪ √L_h`, `AuxDisplacementSmall`) and `hexp` (`e^{-𝔏₁} ≤ h_f²`, "once `C_{𝔏₁}` is large"). -/
theorem count_of_virtual_failures (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
    (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar)
    (hscore : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log S.data.delta / 2) εsc)
    {cv : ℝ} (hcv0 : 0 < cv) (hcv : cv ≤ S.X.κ / 32000) (hsmall : AuxDisplacementSmall S cv)
    (hexp : Real.exp (-1 * S.L1) ≤ S.hF ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : ℝ → Ω → EuclideanSpace ℝ (Fin S.data.d)}
    (hZm : ∀ p ∈ (V3Grid.ofReference S.sched).coarse, Measurable (Z ((V3Grid.ofReference S.sched).start p)))
    (hZ : ∀ p ∈ (V3Grid.ofReference S.sched).coarse,
      μ.map (Z ((V3Grid.ofReference S.sched).start p)) = Channel.outputLaw prior ((V3Grid.ofReference S.sched).start p))
    (run : Ω → V3Run S)
    (hlink : ∀ ω, V3Run.Linked prior score (run ω) Z ω) :
      (∀ ω, ((run ω).toHistory score).queryCount S.sched.common.localAllowance ≤
        (V3Grid.ofReference S.sched).Qgood S.sched.common.localAllowance (virtualFailure S prior cv Z ω)) ∧
      (∀ ω p, (run ω).rejected score p → 2 * S.hF < (V3Grid.ofReference S.sched).mesh p.1) ∧
      (V3Grid.ofReference S.sched).W0 S.sched.common.localAllowance ≤ S.sched.n0 * S.L2 ^ V3GridCountSchedule.CW0 S.c ∧
      ∫ ω, ((V3Grid.ofReference S.sched).Qgood S.sched.common.localAllowance (virtualFailure S prior cv Z ω) -
          (V3Grid.ofReference S.sched).W0 S.sched.common.localAllowance) ^ 2 ∂μ ≤
        S.data.dstar * S.L2 ^ V3GridCountSchedule.CV S.c (virtualFailureExponent S cv) := by
  have hκ := S.X.κ_le
  have hcv1 : cv ≤ 1 / 32000 := by
    have : S.X.κ / 32000 ≤ 1 / 32000 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith
    linarith
  have hCvf := virtualFailureConst_le_pow (S := S) hcv0
  refine ⟨?_, ?_, V3GridCountSchedule.W0_le S, ?_⟩
  · intro ω
    exact V3Grid.queryCount_le_Qgood (valid_of_linked G GLc hprior hscore εsc hass hcv0.le hcv (hlink ω))
      S.sched.common.localAllowance_pos.le
  · intro ω p hp
    exact (valid_of_linked G GLc hprior hscore εsc hass hcv0.le hcv (hlink ω)).no_reject_below_two_hF p hp
  · refine V3GridCountSchedule.Qgood_second_moment S μ (virtualFailure S prior cv Z)
      (measurableSet_virtualFailure cv hZm) (virtualFailureExponent S cv) 1 hexp ?_
    intro i hi
    refine (virtual_failures hprior hdim hcv0 hcv1 hsmall μ hZm hZ hi).trans ?_
    have hG := (V3Grid.ofReference S.sched).mesh_pos i
    have hspan := (V3Grid.ofReference S.sched).span_pos
    have hdstar : 0 ≤ S.data.dstar := (zero_le_one).trans S.data.one_le_dstar
    have hnn : 0 ≤ (1 + (V3Grid.ofReference S.sched).span) *
        (S.data.dstar * (V3Grid.ofReference S.sched).mesh i +
          Real.exp (-1 * S.L1) / (V3Grid.ofReference S.sched).mesh i) := by positivity
    calc virtualFailureConst S cv * (1 + (V3Grid.ofReference S.sched).span) *
          (S.data.dstar * (V3Grid.ofReference S.sched).mesh i +
            Real.exp (-1 * S.L1) / (V3Grid.ofReference S.sched).mesh i)
        = virtualFailureConst S cv * ((1 + (V3Grid.ofReference S.sched).span) *
          (S.data.dstar * (V3Grid.ofReference S.sched).mesh i +
            Real.exp (-1 * S.L1) / (V3Grid.ofReference S.sched).mesh i)) := by ring
      _ ≤ S.L2 ^ virtualFailureExponent S cv * ((1 + (V3Grid.ofReference S.sched).span) *
          (S.data.dstar * (V3Grid.ofReference S.sched).mesh i +
            Real.exp (-1 * S.L1) / (V3Grid.ofReference S.sched).mesh i)) :=
          mul_le_mul_of_nonneg_right hCvf hnn
      _ = _ := by ring

end Count

end SqrtDiffusion.Complexity.V3Count
