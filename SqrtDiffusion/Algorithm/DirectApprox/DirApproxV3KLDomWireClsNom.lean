import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsRows
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxR0Node

/-!
# The exact-score comparison `hnom` for every evaluation, from the certified sets by rows

`docs/implementation/T5-v3-dom-wire-cls.md`.  From `DirKLRowCerts` (certificates `RhoGood ϑ … z m` on measurable sets `T_m` of starting points)
and `μ ≤ q_s`, derive the hypothesis `hnom` of `dirKL_hdomW_of_comparison_derived`: for every evaluation `e` other than the cache,
`(μ.restrict (dirKLSsetRows … e)).map (dirKLExactMap … e) ≤ C_e q_{u_e}`, with `C_e` the absolute constants of `dirKLC0`
(`e`, `e^{3/2}`, `e^{1 + 624 C(2)(C₀+1)⁴}`).

* `dirKL_round_dom`: the candidate values of round `1 ≤ n ≤ J` at any real time `u ∈ [s, s+h]`, from `RhoGood` for the first `m ≥ n - 1` rows.
* `dirKL_aux_dom`: the auxiliary points of row `k`, from `RhoGood` for the first `m ≥ k` rows.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.RhoJ.ExpG (RhoGood)
universe u

/-- The `ρ_J` condition for the schedule's parameters, from the one for `S.J`. -/
instance schedParams_rhoJOK (S : DirApproxSchedData) (h cρ : ℝ) [RhoJ.RhoJOK S.J cρ] :
    RhoJ.RhoJOK (schedParams S h).J cρ := ‹RhoJ.RhoJOK S.J cρ›

section Round

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (cρ : ℝ) [RhoJ.RhoJOK S.J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞) (s : ℝ) {ϑ : ℝ}
variable (hθlo : RhoJ.ExpG.thetaLo ≤ ϑ) (hθhi : ϑ ≤ 1 / 32)
variable (T : Set (EuclideanSpace ℝ ι)) (hT : MeasurableSet T) (m : ℕ) (hm : m ≤ S.J)
variable (hg : ∀ z ∈ T, RhoGood ϑ cρ prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z m)
variable (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ ≤ Channel.outputLaw prior s)

include hlo hhi hprior hθlo hθhi hT hm hg hμ in
/-- **Domination of the candidate values of round `n ≥ 1`** (`Z^{[n],⋆}_u`) at every real time `u ∈ [s, s+h]`, with constant `dirKLCandConst S`, from the
certificates for the first `m ≥ n - 1` rows.  (Round `0` is the Euler curve, dominated from the starting certificates alone: `dirApproxR0_eulerMap_domination`.) -/
theorem dirKL_round_dom (n : ℕ) (hn : n ≤ S.J) (hpos : 1 ≤ n) (hnm : n - 1 ≤ m) (u : ℝ) (hu : u ∈ Icc s (s + h)) :
    (μ.restrict T).map (canonicalCoarsePicard prior S.sched.common.two_le_J s h n u) ≤
      ENNReal.ofReal (dirKLCandConst S) • Channel.outputLaw prior u := by
  obtain ⟨k0, rfl⟩ : ∃ k0, n = k0 + 1 := ⟨n - 1, by omega⟩
  exact (dirKL_cmp_dom_of_rhoGood S cρ prior hlo hhi hprior s hθlo hθhi m hm T hT hg μ hμ).2.2
    ⟨k0, by omega⟩ (by simpa using hnm) u hu

include hlo hhi hprior hθlo hθhi hT hm hg hμ in
/-- **Domination of the auxiliary points of row `k`** (`k ≤ m`), constant `e^{3/2}`. -/
theorem dirKL_aux_dom (k : Fin S.J) (hk : k.val ≤ m) (pt : Posterior.HullIndex S.J) :
    (μ.restrict T).map (fun z => RhoJ.coarsePotentialPoint cρ S.sched.common.two_le_J prior s h S.X.Cstar z (k, pt)) ≤
      ENNReal.ofReal (Real.exp (3 / 2)) • Channel.outputLaw prior (s + 3 * h) := by
  have h1 := (dirKL_cmp_dom_of_rhoGood S cρ prior hlo hhi hprior s hθlo hθhi m hm T hT hg μ hμ).2.1 k hk pt 1
    ⟨zero_le_one, le_rfl⟩
  have e : RhoJ.coarseAuxiliarySegment cρ prior S.sched.common.two_le_J s h S.X.Cstar (k, pt) 1 =
      fun x => RhoJ.coarsePotentialPoint cρ S.sched.common.two_le_J prior s h S.X.Cstar x (k, pt) := by
    funext x; exact RhoJ.coarseAuxiliarySegment_one cρ prior _ s h S.X.Cstar (k, pt) x
  rwa [e] at h1

end Round

end SqrtDiffusion.Algorithm.DirectApprox
