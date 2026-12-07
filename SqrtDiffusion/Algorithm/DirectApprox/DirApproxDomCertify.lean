import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomLip
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomShift

/-!
# `RhoGood` from the computed certificates (gap C, deterministic assembly)

Manuscript: `lem:propagation` (c) ("the exact-score tested posteriors satisfy the same hypotheses, with constants
enlarged by fixed factors, so Proposition `prop:approximate-exact-counterpart` applies") and the proof of
`lem:propagation`, "Transfer of posterior certificates".

`dirDom_rhoGoodG_of_computed` produces the generic record `RhoGoodG` (`DirApproxDomGood.lean`) at the exact starting
point `z`, for the first `m` rows, from

* the accepted tests at the **computed** points: the second moment tests at the computed Euler look-ahead point and at
  the computed auxiliary points of rows `< m` (`|A_{u,x}|_F ≤ B`), the starting covariance bound, the cache accuracy `ε`
  and the nodal estimate errors `ε` of the rounds `< m`;
* the exponential moment bound `(c, K)` and the covariance bound `L_acc` at those computed points (the side family at
  exponent `3/16`, `dirDomSide`);
* the certificate along the computed iterates at real times (`hcert`, from the computed hull `dirWire_node_moment`);
* the Jeffreys bound at the exact Euler point (`hjeff`, obtained from the computed one by
  `dirDom_jeffreys_exact_euler` under the variance premise);
* the scalar guards of `lem:shift` for the displacement bounds `56 h ε/3` (iterates) and `r = (6 + 10 C_* e^{c_ρ} J²) h ε`
  (auxiliary points).

The displacement of the auxiliary points is **derived** (`dirDom_coarse_aux_displacement`, resolving `hLip` through
the ordered induction `dirDom_coarse_displacement`), not assumed.

Combined with `RhoGoodG.toRhoGood` (and `dirDom_consts_le_hard`, the margin check) this gives `RhoGood`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory InformationTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.RhoJ SqrtDiffusion.Algorithm.Execution

/-- The constants of the record produced by the transfer.  `Lg = max 1 L_acc`; `Ma` is the bound for the
mean offset at an exact auxiliary point (`M' = 2(√B + ε) + 3 Lg r`). -/
def dirDomConsts (c K Lcs Lacc B ε h r jc : ℝ) : RhoGoodConsts where
  θ := c / 6
  K := (17 + c) * K
  Lc := max Lcs (3 * max 1 Lacc)
  Me := (2 * (Real.sqrt B + ε) + 3 * max 1 Lacc * (6 * h * ε)) ^ 2
  jc := jc
  Aa := 3 * max 1 Lacc + (2 * (Real.sqrt B + ε) + 3 * max 1 Lacc * r) ^ 2
  Ab := 3 * max 1 Lacc
  Am := (2 * (Real.sqrt B + ε) + 3 * max 1 Lacc * r) ^ 2

/-- **Margin check**: the transferred constants are at least as good as the hard-wired ones of `RhoGood`
whenever the following scalar inequalities hold. -/
theorem dirDom_consts_le_hard {c K Lcs Lacc B ε h r jc L b d1 : ℝ}
    (hθ : 1 / 32 ≤ c / 6) (hK : (17 + c) * K ≤ 16 * d1) (hLcs : Lcs ≤ 12 * L)
    (hLg : 3 * max 1 Lacc ≤ 12 * L)
    (hMe : (2 * (Real.sqrt B + ε) + 3 * max 1 Lacc * (6 * h * ε)) ^ 2 ≤ 3 * L)
    (hj : jc ≤ 2 / b)
    (hAa : 3 * max 1 Lacc + (2 * (Real.sqrt B + ε) + 3 * max 1 Lacc * r) ^ 2 ≤ 3 * L)
    (hAb : 3 * max 1 Lacc ≤ 3 * L) (hAm : (2 * (Real.sqrt B + ε) + 3 * max 1 Lacc * r) ^ 2 ≤ 3 * L) :
    (dirDomConsts c K Lcs Lacc B ε h r jc).LE (RhoGoodConsts.hard L b d1) :=
  ⟨hθ, hK, max_le hLcs hLg, hMe, hj, hAa, hAb, hAm⟩

/-- **The margins are jointly satisfiable** (scalar witness; `c = 3/16`, so the exponent is `1/32` after the shift;
`ε = 0` is the degenerate cache-exact case, and `B = 1` is a second moment certificate): the transferred constants
are at least as good as the hard-wired ones at `L = 8`, `b = 2`, `d1 = 2`. -/
theorem dirDom_consts_le_hard_example :
    (dirDomConsts (3 / 16) 1 1 1 1 0 (1 / 100) 0 1).LE (RhoGoodConsts.hard 8 2 2) := by
  refine dirDom_consts_le_hard ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

section Assembly

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ} (hh : 0 < h)
variable (z mhat : EuclideanSpace ℝ ι) (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

include hN hh in
/-- **`RhoGoodG` at the exact starting point from the computed certificates.** -/
theorem dirDom_rhoGoodG_of_computed {cρ Cstar : ℝ} [RhoJ.RhoJOK (N + 1) cρ]
    {ε c K R Lacc cL KL RL LaccL Lcs B jc : ℝ} (m : ℕ)
    (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ) (hε : 0 ≤ ε) (hh6 : h ≤ 1 / 6) (h3 : 3 * h ≤ Real.log 2)
    -- the cache and the nodal estimates
    (hm : ‖mhat - Channel.posteriorMean prior s z‖ ≤ ε)
    (hest : ∀ k < m, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z mhat F' k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z mhat F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    -- the certificate along the computed iterates (computed hull) and the guards for the displacement of the iterates
    (hcert : ∀ k < m, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z mhat F' k u) cL KL ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (dirApproxCoarsePicard hJ s h z mhat F' k u))) ≤ LaccL)
    (hcL : 0 < cL) (hKL : 1 ≤ KL) (hRL : 0 ≤ RL) (hKRL : KL ≤ RL ^ 2)
    (hradiusL : KL + 1 + Real.log (4 / cL) ≤ cL * RL ^ 2 / 2)
    (hDL : 56 / 3 * h * ε * RL ≤ min (Real.log 2) (eulerTiltCommonRadius cL))
    (hDLq : (56 / 3 * h * ε) ^ 2 / cL ≤ 1)
    (hκ : 4 * h * (3 * max 1 LaccL) ≤ 1 / 4)
    -- the shift guards at the displacement `r` of the auxiliary points
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hrR : (6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε * R ≤
      min (Real.log 2) (eulerTiltCommonRadius c))
    (hrq : ((6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε) ^ 2 / c ≤ 1)
    -- the accepted tests at the computed Euler look-ahead point
    (hexpE : PosteriorExpMoment prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) c K)
    (hcovE : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))) ≤ Lacc)
    (hAE : Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) ≤ B)
    -- the accepted tests at the computed auxiliary points of the rows `< m`
    (hexpA : ∀ k : Fin (N + 1), k.val < m → ∀ a : HullIndex (N + 1), PosteriorExpMoment prior (s + 3 * h)
      (dirApproxAuxPoint (N + 1) s h Cstar (Predictor.rhoJ cρ (N + 1)) z mhat
        (dirApproxCoefficient (directCoarseSamples hJ s h mhat (F' k.val)
          (dirApproxCoarsePicard hJ s h z mhat F' k.val))) a) c K)
    (hcovA : ∀ k : Fin (N + 1), k.val < m → ∀ a : HullIndex (N + 1),
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
        (dirApproxAuxPoint (N + 1) s h Cstar (Predictor.rhoJ cρ (N + 1)) z mhat
          (dirApproxCoefficient (directCoarseSamples hJ s h mhat (F' k.val)
            (dirApproxCoarsePicard hJ s h z mhat F' k.val))) a))) ≤ Lacc)
    (hAA : ∀ k : Fin (N + 1), k.val < m → ∀ a : HullIndex (N + 1),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
        (dirApproxAuxPoint (N + 1) s h Cstar (Predictor.rhoJ cρ (N + 1)) z mhat
          (dirApproxCoefficient (directCoarseSamples hJ s h mhat (F' k.val)
            (dirApproxCoarsePicard hJ s h z mhat F' k.val))) a) ≤ B)
    -- the starting point (no shift) and the Jeffreys bound at the exact Euler point
    (hexp_start : PosteriorExpMoment prior s z (c / 6) ((17 + c) * K))
    (hcov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ Lcs)
    (hjeff : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal jc) :
    RhoJ.RhoGoodG cρ prior hJ s h Cstar
      (dirDomConsts c K Lcs Lacc B ε h
        ((6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε) jc) z m := by
  set r := (6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε with hr
  have hh0 : 0 ≤ h := hh.le
  have hCs : 0 ≤ Cstar := by linarith
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hEr : 6 * h * ε ≤ r := by
    rw [hr]
    have : 0 ≤ 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith [mul_nonneg hh0 hε, mul_nonneg this (mul_nonneg hh0 hε)]
  obtain ⟨hv, hvhi, -, -, -⟩ := Tests.exp_three_mul_scale_bounds h hh0 h3
  have hlog : s + Real.log (Real.exp (3 * h)) = s + 3 * h := by rw [Real.log_exp]
  have hLg0 : 0 ≤ max 1 Lacc := le_trans zero_le_one (le_max_left _ _)
  -- the displacement of the auxiliary points (resolving `hLip`)
  have hdisp := dirDom_coarse_aux_displacement prior hN hJ s hh z mhat F' (Cstar := Cstar) (cρ := cρ)
    hCs hc0 hε hh6 hm m hest hcert hcL hKL hRL hKRL hradiusL hDL hDLq hκ
  have hguard : ‖(Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s z - mhat)‖ ≤ 6 * h * ε :=
    norm_dirDom_euler_shift_le prior s h ε z mhat hh0 h3 hε hm
  have euler := dirDom_euler_point_certs prior s h c K R Lacc ε B z mhat hh0 h3 hε hc hK hR hKR
    (le_trans (mul_le_mul_of_nonneg_right hEr hR) hrR)
    (le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hEr 2) hc.le) hrq)
    hradius hexpE hcovE hAE hm
  refine ⟨hexp_start, euler.1, hcov_start.trans (le_max_left _ _),
    euler.2.1.trans (le_max_right _ _), euler.2.2, hjeff, ?_⟩
  intro k hk a
  have hdist : ‖RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a) -
      dirApproxAuxPoint (N + 1) s h Cstar (Predictor.rhoJ cρ (N + 1)) z mhat
        (dirApproxCoefficient (directCoarseSamples hJ s h mhat (F' k.val)
          (dirApproxCoarsePicard hJ s h z mhat F' k.val))) a‖ ≤ r := by
    rw [norm_sub_rev]
    have := hdisp k.val hk a
    rwa [dirDom_exactAux_eq_potential prior hJ s z (cρ := cρ) Cstar k a] at this
  have key := dirDom_exact_point_certs prior s (Real.exp (3 * h)) c K R Lacc ε B r z mhat
    (dirApproxAuxPoint (N + 1) s h Cstar (Predictor.rhoJ cρ (N + 1)) z mhat
        (dirApproxCoefficient (directCoarseSamples hJ s h mhat (F' k.val)
          (dirApproxCoarsePicard hJ s h z mhat F' k.val))) a)
    (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)) hv hvhi hc hK hR hKR
    (le_trans (mul_le_mul_of_nonneg_right hdist hR) hrR)
    (le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdist 2) hc.le) hrq)
    hradius (by rw [hlog]; exact hexpA k hk a) (by rw [hlog]; exact hcovA k hk a) (hAA k hk a) hm hdist hr0
  obtain ⟨k1, -, -, k4⟩ := key
  rw [hlog] at k1
  exact ⟨k4, k1⟩

end Assembly

end SqrtDiffusion.Algorithm.DirectApprox
