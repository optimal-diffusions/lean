import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsMain

/-!
# The single certified set `DirKLCertSet`, the start-certificate containment, and the last coarse scale

`docs/implementation/T5-v3-dom-wire-cls.md`.

* `lastCoarse_rhoGood_exp_gen`: `ExpG.lastCoarse_rhoGood_exp` in an arbitrary dimension `ι` (the same proof; no property of the dimension is read).
* `DirKLCertSet`: **one** measurable set `S₀` with `RhoGood ϑ … z J` on `S₀` (all rows) **and** the containment `{start event ∧ covariance bound} ⊆ S₀`.
  The containment makes `hqS` derivable (`dirKL_hqS_of_startSet`) but forces `{start event ∧ covariance bound} ⊆ {RhoGood J}`, i.e. that the starting moment event
  and the covariance bound alone certify the whole exact-score iteration.  This holds at the last coarse scale (`lem:last-coarse-acceptance`,
  `DirKLCertSet.ofLastCoarse`) and is not derived in the manuscript for coarse steps `h > 2 h_f` (see the documentation: there the Euler look-ahead KL certificate and the
  auxiliary certificates come from the accepted tests, not from the starting certificates); there use `DirKLRowCerts` with the retention hypothesis.
* `DirKLCertSet.toRows`: the constant family `T_m := S₀`.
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

section LastGen

open SqrtDiffusion.RhoJ.ExpG SqrtDiffusion.RhoJ in
/-- **`ExpG.lastCoarse_rhoGood_exp` in an arbitrary dimension**: the record `RhoGood (1/10400) … z m` for every `m ≤ J` from the starting moment event alone, at the
last coarse scale `h_f ≤ h ≤ min{h_c, 2 h_f}`. -/
theorem lastCoarse_rhoGood_exp_gen {ι : Type u} [Fintype ι] [DecidableEq ι] (S : DirApproxSchedData) (cρ : ℝ) [RhoJOK S.J cρ]
    (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (h2 : h ≤ 2 * S.hF) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (z : EuclideanSpace ℝ ι) (s : ℝ) (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)) :
    ∀ m : ℕ, m ≤ S.J →
      RhoGood lastExp cρ prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z m := by
  have hL2 := S.L2_pos
  obtain ⟨hε, hjeff⟩ := LastCoarse.euler_margins S hlo h2
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have h3e := exp_three_h_le S hhi hh
  have hδ1 : coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar ≤ 1 := by
    have hbig := S.L2_ge_big
    have h1 := LastCoarse.delta_sqrt_d1_le S hlo hhi h2
    have hd := S.d1_pos
    have hs : 1 ≤ Real.sqrt S.d1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (LastCoarse.hd1_one S)
    have hδ0 := (S.scale hlo hhi).delta_nonneg
    have h3 : 2 / S.L2 ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : S.L2 ≤ S.L2 ^ 3 := LastCoarse.L2_pow_ge S 3 (by norm_num)
      linarith
    nlinarith
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := S.L2_ge_big
      nlinarith
    linarith
  have p := CoarseTrajectoryScale.mk' (S.scale hlo hhi) lastExp_range.1 lastExp_range.2
  exact rhoGood_of_local_exp prior cρ S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z
    p (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL hstart (LastCoarse.hd1_one S) h3e
    (by exact instExp_le (LastCoarse.hd1_one S)) hδ1
    (LastCoarse.tau_margin S hcm hCm hlo h2) (LastCoarse.delta_margin S hcm hCm hlo hhi h2)
    (LastCoarse.num_margin S hcm hCm hlo hhi h2) hε hjeff

end LastGen

section CertSet

variable {ι : Type u} [Fintype ι]
variable (S : DirApproxSchedData) (h : ℝ) (cρ : ℝ) [RhoJ.RhoJOK S.J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s ϑ : ℝ)

/-- **One certified set** (see the module documentation): `S₀` measurable, `RhoGood ϑ … z J` on `S₀`, and `S₀` contains every starting point that satisfies the
starting event `(1/32, 16 d₁)` and the covariance bound `|C_s(z)|_F ≤ 3 κ_mom L_h` of the starting test accepted without a false decision. -/
structure DirKLCertSet where
  set : Set (EuclideanSpace ℝ ι)
  meas : MeasurableSet set
  good : ∀ z ∈ set,
    RhoGood ϑ cρ prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z S.J
  theta_lo : RhoJ.ExpG.thetaLo ≤ ϑ
  theta_hi : ϑ ≤ 1 / 32
  start_sub : ∀ z : EuclideanSpace ℝ ι, PosteriorExpMoment prior s z (1 / 32) (16 * S.d1) →
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (S.X.κ * S.tol h) → z ∈ set

variable {S h cρ prior s ϑ}

/-- The constant family of rows `T_m := S₀`. -/
def DirKLCertSet.toRows (C : DirKLCertSet S h cρ prior s ϑ) : DirKLRowCerts S h cρ prior s ϑ where
  set := fun _ => C.set
  meas := fun _ => C.meas
  good := fun _ hm z hz => (C.good z hz).mono hm
  theta_lo := C.theta_lo
  theta_hi := C.theta_hi

variable (S h cρ prior s)

/-- **The certified set at the last coarse scale, from the starting moment event alone**
(`lem:last-coarse-acceptance`; needs `c_m = 1/32`, `C_m = 16`, `h_f ≤ h ≤ min{h_c, 2 h_f}`): `S₀ = {z | PosteriorExpMoment prior s z (1/32) (16 d₁)}`. -/
def DirKLCertSet.ofLastCoarse (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) [DecidableEq ι] (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (h2 : h ≤ 2 * S.hF) : DirKLCertSet S h cρ prior s RhoJ.ExpG.lastExp where
  set := {z | PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)}
  meas := RetainedComparison.approxAsm_measurableSet_expMoment prior s (16 * S.d1) (x := id) measurable_id
  good := fun z hz => lastCoarse_rhoGood_exp_gen S cρ hcm hCm hlo hhi h2 prior z s hz S.J le_rfl
  theta_lo := RhoJ.ExpG.lastExp_range.1
  theta_hi := RhoJ.ExpG.lastExp_range.2
  start_sub := fun _ hz _ => hz

end CertSet

end SqrtDiffusion.Algorithm.DirectApprox
