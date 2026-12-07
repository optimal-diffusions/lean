import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropagAux
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropagMeas

/-!
# Propagation (`lem:propagation`): `RhoGood` at the exact counterpart from a prefix of accepted tests

`docs/implementation/T5-v3-propagation.md`.

`dirKL_rhoGood_of_prefix`: for a history `q = (z, f)` that, at every slot read by the first `m` rounds (`DirKLPre m`: the cache, the starting slot,
the Euler slots, the node and auxiliary slots of the rounds `< m`), satisfies the side conditions, has no false decision and accepts, the exact-score
counterpart of the starting point `z` satisfies `ExpG.RhoGood ϑ_r … z m`: the certificates at the starting point, at the exact Euler look-ahead
point, and at the exact auxiliary points of the rows `< m`.

Sources of the fields (all at the constants of `RhoGood`, see `DirKLPropagGuards`):
* `exp_start`, `exp_euler`, and the exponential moments at the auxiliary points: the starting event `(1/32, 16 d₁)` (accepted starting slot) with the
  exponent-preserving forward lemma (`expMoment_at_point`), without loss of exponent;
* `cov_start`: soundness of the starting test, `|C_s(z)|_F ≤ 3 κ L_h ≤ 12 L_h`;
* `cov_euler`, `mean_euler`, `kl_euler`, and `AuxMomentCert`: soundness of the second moment tests and of the forward KL test at the computed points,
  transferred to the exact counterparts by `lem:shift` (`dirKL_prop_euler_fields`, `dirKL_aux_fields_of_prefix`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

section Main

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem thetaStar_le_thirtysecond {d1 ϑr : ℝ} (hd1 : 1 ≤ d1)
    (hϑr : ϑr ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)) : ϑr ≤ 1 / 32 := by
  refine hϑr.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **`RhoGood` at the exact counterpart of the starting point, from a prefix of accepted tests** (`lem:propagation` (c)). -/
theorem dirKL_rhoGood_of_prefix (S : DirApproxSchedData) {h : ℝ}
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (hKJ : (schedParams S h).K ≤ (schedParams S h).J) (hh6 : h ≤ 1 / 6)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec εn : ℝ) (kl : DirKLKLParams)
    {ϑ' : ℝ} {N : ℕ} (hN : 0 < N) {b cρ R' : ℝ} [RhoJ.RhoJOK S.J cρ] (hb : b = S.L2)
    (C : DirKLChain (N := N) ϑ' b S.d1 h cρ (schedParams S h) k kn Ec εn kl)
    (Dh : DirKLDispHyp (N := N) ϑ' b S.d1 h (schedParams S h) kn Ec εn R')
    (Num : DirKLGoodNum h S.d1 Ec k kn kv)
    {c R : ℝ} (G : DirKLPropagGuards (N := N) S h k kl cρ Ec εn R c)
    (hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound N b (schedParams S h).L Ec εn + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    {ϑr : ℝ} (hϑr0 : RhoJ.ExpG.thetaLo ≤ ϑr)
    (hϑr : ϑr ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1))
    (m : ℕ) (hm : m ≤ (schedParams S h).K) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι)
    (hpre : ∀ τ, DirKLPre (schedParams S h) m τ →
      q ∈ dirKLAsmSide prior (schedParams S h) hJ hNv s h score k kn kv Ec kl τ ∧
        q ∉ dirKLAsmBad prior (schedParams S h) hJ hNv s h score kn kv Ec kl τ)
    (hdec : ∀ τ, DirKLPre (schedParams S h) m τ →
      q ∈ dirApproxV3KLDecisionSet (schedParams S h) hJ s h score τ) :
    RhoJ.ExpG.RhoGood ϑr cρ prior hJ s h (schedParams S h).Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 q.1 m := by
  have hh : 0 < h := C.p.step_pos
  have hϑ32 : ϑr ≤ 1 / 32 := thetaStar_le_thirtysecond Num.hd1 hϑr
  have hϑpos : 0 < ϑr := lt_of_lt_of_le RhoJ.ExpG.thetaLo_pos hϑr0
  have h3 : 3 * h ≤ Real.log 2 := by
    have := Num.h3
    have := Real.log_two_gt_d9
    linarith
  have hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec :=
    (hpre .cache trivial).1.2
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hstart32 : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) :=
    (((hpre .startCov trivial).1.1.1).mono Num.hstart32.1).mono_budget Num.hstart32.2
  have hEulerEq : channelEulerPoint prior s (3 * h) q.1 0 = coarseTrajectoryEuler prior s h q.1 := by
    rw [channelEulerPoint_zero_eq_eulerMap, coarseTrajectoryEuler_eq_eulerMap]
  have hstartC : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ 3 * (S.X.κ * S.tol h) :=
    dirKLGood_conclusion_slot prior (σ := .startCov) (by nofun) (by nofun) (hpre .startCov trivial).2
      (hdec .startCov trivial)
  have hEulerC := dirKL_conclusion_eulerLast (schedParams S h) hJ s h score prior Ec hh.le q.1
    (dirApproxV3KLToSeeds q.2)
    (dirKLGood_conclusion_slot prior (σ := .eulerCov (Fin.last (schedParams S h).J)) (by nofun) (by nofun)
      (hpre (.eulerCov (Fin.last (schedParams S h).J)) trivial).2 (hdec (.eulerCov (Fin.last _)) trivial))
  have hKLC : (klDiv (Channel.posterior prior s q.1) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint q.1 (dirApproxV3Cache score s q.1) (Real.exp (3 * h))))).toReal ≤
      kl.k0 (schedParams S h) h :=
    dirKLGood_KL_slot prior (hpre (.eulerCov (Fin.last _)) trivial).2 (hdec (.eulerCov (Fin.last _)) trivial)
  have hlocE := dirKL_loc_eulerLast (schedParams S h) s h score prior hh.le q.1 k.cf k.Kf
    (hpre (.eulerCov (Fin.last _)) trivial).1.1.1.1
  obtain ⟨hv, hvhi, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h Num.hh h3
  have hcovE := (Tests.approxMom_certificates_of_soundness prior s (Real.exp (3 * h)) S.X.κ (S.tol h) hv hvhi
    (dirApproxV3Cache score s q.1) _ hEulerC).2.2
  rw [Real.log_exp] at hcovE
  have hexpE : PosteriorExpMoment prior (s + 3 * h)
      (Tests.cachedEulerPoint q.1 (dirApproxV3Cache score s q.1) (Real.exp (3 * h))) c (16 * S.d1) :=
    (hlocE.mono G.hck).mono_budget C.hexp_chain.2
  have hr0 : 0 ≤ dirKLPropagR S h N cρ εn := by
    unfold dirKLPropagR
    have := C.hεn
    have := S.X.Cstar_ge
    have := Num.hh
    positivity
  have h6r : 6 * h * Ec ≤ dirKLPropagR S h N cρ εn := by
    unfold dirKLPropagR
    have hE := Dh.hEcn
    have := S.X.Cstar_ge
    have hh0 := Num.hh
    have h1 : 0 ≤ 10 * S.X.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith [mul_nonneg hh0 hEc0, mul_nonneg (mul_nonneg hh0 (hEc0.trans hE)) h1,
      mul_le_mul_of_nonneg_left hE hh0]
  have hMr := G.hM
  have hmax1 : 1 ≤ max 1 (44 * (S.X.κ * S.tol h)) := le_max_left _ _
  have hmax0 : 0 ≤ 3 * max 1 (44 * (S.X.κ * S.tol h)) := by positivity
  have hsqM := sq_nonneg (2 * (Real.sqrt (11 * (S.X.κ * S.tol h)) + Ec) +
    3 * max 1 (44 * (S.X.κ * S.tol h)) * dirKLPropagR S h N cρ εn)
  have hL1 : 1 ≤ S.tol h := by linarith
  have hcovm : 3 * max 1 (44 * (S.X.κ * S.tol h)) ≤ 12 * S.tol h := by linarith
  have hMe : (2 * (Real.sqrt (11 * (S.X.κ * S.tol h)) + Ec) +
      3 * max 1 (44 * (S.X.κ * S.tol h)) * (6 * h * Ec)) ^ 2 ≤ 3 * S.tol h := by
    have hin : 2 * (Real.sqrt (11 * (S.X.κ * S.tol h)) + Ec) +
        3 * max 1 (44 * (S.X.κ * S.tol h)) * (6 * h * Ec) ≤
        2 * (Real.sqrt (11 * (S.X.κ * S.tol h)) + Ec) +
        3 * max 1 (44 * (S.X.κ * S.tol h)) * dirKLPropagR S h N cρ εn := by
      have := mul_le_mul_of_nonneg_left h6r (show 0 ≤ 3 * max 1 (44 * (S.X.κ * S.tol h)) by positivity)
      linarith
    have h0 : 0 ≤ 2 * (Real.sqrt (11 * (S.X.κ * S.tol h)) + Ec) +
        3 * max 1 (44 * (S.X.κ * S.tol h)) * (6 * h * Ec) := by positivity
    exact (pow_le_pow_left₀ h0 hin 2).trans (by linarith)
  have hEul := dirKL_prop_euler_fields prior s h c R (44 * (S.X.κ * S.tol h)) Ec (11 * (S.X.κ * S.tol h))
    (kl.k0 (schedParams S h) h) (S.tol h) S.L2 q.1 (dirApproxV3Cache score s q.1) Num.hh h3 hEc0 hcache G.hc
    (by linarith [Num.hd1]) G.hR G.hKR G.hradius
    (le_trans (mul_le_mul_of_nonneg_right h6r G.hR) G.hrR)
    (le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6r 2) G.hc.le) G.hrq)
    hexpE hcovE hEulerC hKLC hcovm hMe G.hKLm
  refine ⟨hstart32.mono_exponent hϑ32, ?_, hstartC.trans ?_, hEul.1, hEul.2.1, hEul.2.2, ?_, hϑpos, hϑ32⟩
  · have := SqrtDiffusion.RhoJ.ExpG.expMoment_at_point prior s (3 * h) h q.1 0 Num.hd1 hstart32
      (by linarith [Num.hh]) le_rfl Num.h3e (by simp) hϑr
    rwa [hEulerEq] at this
  · have := S.X.κ_le
    nlinarith
  · intro k' hk' a
    exact dirKL_aux_fields_of_prefix prior S hJ hNv hKJ hh6 score s k kn kv Ec εn kl hN hb C Dh Num G hδaux hϑr m hm q
      hpre hdec ⟨k'.val, lt_of_lt_of_le hk' hm⟩ hk' a

end Main

end SqrtDiffusion.Algorithm.DirectApprox
