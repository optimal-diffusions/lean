import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomCertify
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomDom

/-!
# End-to-end assembly (deterministic displacement + restricted domination) for the auxiliary points

* `dirDom_rhoGood_of_computed`: `RhoGood` (the hard-wired record consumed by `Predictor/RhoJ`) from the computed
  certificates, as `dirDom_rhoGoodG_of_computed` followed by `RhoGoodG.toRhoGood`; the margins are the single
  hypothesis `hle` (discharged by `dirDom_consts_le_hard`).
* `DomIterGood`: the deterministic hypotheses on a history for the displacement induction.
* `dirDom_aux_anchor_domination_of_computed`: for a row `k ≤ m` and an auxiliary index `p`, the restricted
  law of the **computed** anchor query at the auxiliary point is at most `e^{3/2} e^{1 + c/(2L)} q_{u - log b}`:
  nominal domination of the exact auxiliary point (`rhoJ_comparison_domination_of_goodG`), the displacement of the
  computed auxiliary point from it on the retained histories (`dirDom_coarse_aux_displacement`, i.e. `hLip` resolved
  by the ordered induction), and the Gaussian-query lemma (`dirDom_anchor_domination`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.RhoJ SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Parameters

section Good

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hJ : 2 ≤ N + 1) (s h : ℝ)

/-- The deterministic hypotheses of the displacement induction on a history: the cache error `ε`, the nodal
estimate errors `ε` of the rounds `< n`, and the exponential moment / covariance certificate `(c, K, L_acc)` along the
computed iterates of the rounds `< n` at all real times. -/
def DomIterGood (z mhat : EuclideanSpace ℝ ι)
    (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (n : ℕ) (ε c K Lacc : ℝ) : Prop :=
  ‖mhat - Channel.posteriorMean prior s z‖ ≤ ε ∧
  (∀ k < n, ∀ i j : Fin (N + 1),
    ‖F' k (directCoarseNode hJ s h (i, j))
        (dirApproxCoarsePicard hJ s h z mhat F' k (directCoarseNode hJ s h (i, j))) -
      Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
        (dirApproxCoarsePicard hJ s h z mhat F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε) ∧
  (∀ k < n, ∀ u ∈ Icc s (s + h),
    PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z mhat F' k u) c K ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
      (dirApproxCoarsePicard hJ s h z mhat F' k u))) ≤ Lacc)

end Good

section Hard

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ} (hh : 0 < h)
variable (z mhat : EuclideanSpace ℝ ι) (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

include hN hh in
/-- **`RhoGood` (hard-wired constants) from the computed certificates.**  Same hypotheses as
`dirDom_rhoGoodG_of_computed`, plus the margin `hle` that the transferred constants are at least as good as the
hard-wired ones (see `dirDom_consts_le_hard`). -/
theorem dirDom_rhoGood_of_computed {cρ Cstar : ℝ} [RhoJ.RhoJOK (N + 1) cρ]
    {ε c K R Lacc cL KL RL LaccL Lcs B jc eps L b d1 : ℝ} (m : ℕ)
    (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ) (hε : 0 ≤ ε) (hh6 : h ≤ 1 / 6) (h3 : 3 * h ≤ Real.log 2)
    (hm : ‖mhat - Channel.posteriorMean prior s z‖ ≤ ε)
    (hest : ∀ k < m, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z mhat F' k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z mhat F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hcert : ∀ k < m, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z mhat F' k u) cL KL ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (dirApproxCoarsePicard hJ s h z mhat F' k u))) ≤ LaccL)
    (hcL : 0 < cL) (hKL : 1 ≤ KL) (hRL : 0 ≤ RL) (hKRL : KL ≤ RL ^ 2)
    (hradiusL : KL + 1 + Real.log (4 / cL) ≤ cL * RL ^ 2 / 2)
    (hDL : 56 / 3 * h * ε * RL ≤ min (Real.log 2) (eulerTiltCommonRadius cL))
    (hDLq : (56 / 3 * h * ε) ^ 2 / cL ≤ 1)
    (hκ : 4 * h * (3 * max 1 LaccL) ≤ 1 / 4)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hrR : (6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε * R ≤
      min (Real.log 2) (eulerTiltCommonRadius c))
    (hrq : ((6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε) ^ 2 / c ≤ 1)
    (hexpE : PosteriorExpMoment prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) c K)
    (hcovE : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))))) ≤ Lacc)
    (hAE : Tests.approxMomTarget prior s (Real.exp (3 * h)) mhat
      (Tests.cachedEulerPoint z mhat (Real.exp (3 * h))) ≤ B)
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
    (hexp_start : PosteriorExpMoment prior s z (c / 6) ((17 + c) * K))
    (hcov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ Lcs)
    (hjeff : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal jc)
    (hle : (dirDomConsts c K Lcs Lacc B ε h
      ((6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε) jc).LE
        (RhoGoodConsts.hard L b d1)) :
    RhoJ.RhoGood cρ prior hJ s h Cstar eps L b d1 z m :=
  (dirDom_rhoGoodG_of_computed prior hN hJ s hh z mhat F' m hC hc0 hε hh6 h3 hm hest hcert hcL hKL hRL hKRL
    hradiusL hDL hDLq hκ hc hK hR hKR hradius hrR hrq hexpE hcovE hAE hexpA hcovA hAA hexp_start hcov_start
    hjeff).toRhoGood hle

end Hard

section Anchor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)

include hprior in
/-- **Domination of the computed anchor query at an auxiliary point** (end-to-end for the deterministic part).

History data: `zOf` (starting point), the cache `mhat`, the round fields `F'` and the computed auxiliary point `xhat`
as functions of the history.  On the retained histories `R` the deterministic hypotheses `DomIterGood` hold for the
rounds `≤ k` with cache and nodal error `ε`, and `xhat` is the computed auxiliary point `x̂_{k,p}`; the
certificates `RhoGoodG … κ` carry the starting points of `R` (`R ⊆ zOf⁻¹' S`).  Then the restricted
law of the anchor query at `x̂_{k,p}` is at most `e^{3/2} e^{1 + c/(2L)} q_{s+3h - log b}`, provided
`r²/a ≤ c/L` for the displacement bound `r = (6 + 10 C_* e^{c_ρ} J²) h ε` of `dirDom_coarse_aux_displacement`
(`hLip` resolved by the ordered induction). -/
theorem dirDom_aux_anchor_domination_of_computed {N : ℕ} (hJ : 2 ≤ N + 1) (cρ : ℝ) [RhoJOK (N + 1) cρ]
    (s h Cstar eps L b d1 : ℝ) (p : CoarseTrajectoryScale (N + 1) b d1 h L Cstar)
    (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar) (heps : 0 < eps) (hepsL : eps ≤ L)
    (m : ℕ) (hm : m ≤ N + 1) (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
    (κ : RhoGoodConsts) (hκ : κ.LE (RhoGoodConsts.hard L b d1))
    (hSg : ∀ x ∈ S, RhoGoodG cρ prior hJ s h Cstar κ x m)
    (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ ≤ Channel.outputLaw prior s)
    {H : Type*} [MeasurableSpace H] (μH : Measure H) [IsFiniteMeasure μH]
    (zOf : H → EuclideanSpace ℝ ι) (hz : Measurable zOf) (hμH : μH.map zOf ≤ μ)
    {R : Set H} (hRm : MeasurableSet R) (hR : R ⊆ zOf ⁻¹' S)
    (a Lq cc : ℝ) (ha : 0 < a) (hL : 0 < Lq) (hcc : 0 < cc)
    (k : Fin (N + 1)) (hk : k.val ≤ m) (pt : HullIndex (N + 1))
    (mhat : H → EuclideanSpace ℝ ι) (F' : H → ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (xhat : H → EuclideanSpace ℝ ι) (hxhat : Measurable xhat)
    {ε c K R' Lacc : ℝ} (hε : 0 ≤ ε) (hh6 : h ≤ 1 / 6) (hc0 : 0 ≤ cρ)
    (hgood : ∀ x ∈ R, DomIterGood prior hJ s h (zOf x) (mhat x) (F' x) (k.val + 1) ε c K Lacc)
    (hxhat_eq : ∀ x ∈ R, xhat x = dirApproxAuxPoint (N + 1) s h Cstar (Predictor.rhoJ cρ (N + 1)) (zOf x)
      (mhat x) (dirApproxCoefficient (directCoarseSamples hJ s h (mhat x) (F' x k.val)
        (dirApproxCoarsePicard hJ s h (zOf x) (mhat x) (F' x) k.val))) pt)
    (hc : 0 < c) (hK : 1 ≤ K) (hR' : 0 ≤ R') (hKR : K ≤ R' ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R' ^ 2 / 2)
    (hD : 56 / 3 * h * ε * R' ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hDq : (56 / 3 * h * ε) ^ 2 / c ≤ 1)
    (hκ' : 4 * h * (3 * max 1 Lacc) ≤ 1 / 4)
    (hrs : ((6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε) ^ 2 / a ≤ cc / Lq) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ ι)))
        (Oracle.anchorQueryRetention a
          (fun x => xhat x - coarsePotentialPoint cρ hJ prior s h Cstar (zOf x) (k, pt)) ∩ R ×ˢ univ)
        (fun q => Oracle.anchorQuery a (xhat q.1) q.2) ≤
      ENNReal.ofReal (Real.exp (3 / 2) * Real.exp (1 + cc / (2 * Lq))) •
        Channel.outputLaw prior (s + 3 * h - Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hN : 0 < N := by omega
  have hh : 0 < h := p.step_pos
  -- the exact nominal map and its domination
  obtain ⟨-, hA, -⟩ := rhoJ_comparison_domination_of_goodG cρ prior hprior hJ s h Cstar eps L b d1 p h3 hC heps
    hepsL m hm S hS κ hκ hSg μ hμ
  have h1 := hA k hk pt 1 ⟨zero_le_one, le_rfl⟩
  have e : coarseAuxiliarySegment cρ prior hJ s h Cstar (k, pt) 1 =
      fun x => coarsePotentialPoint cρ hJ prior s h Cstar x (k, pt) := by
    funext x; exact coarseAuxiliarySegment_one cρ prior _ s h Cstar (k, pt) x
  rw [e] at h1
  have hT : Measurable (fun x => coarsePotentialPoint cρ hJ prior s h Cstar x (k, pt)) := by
    rw [← e]; exact measurable_coarseAuxiliarySegment cρ prior hp hJ s h Cstar (k, pt) 1
  have hΔ : Measurable (fun x => xhat x - coarsePotentialPoint cρ hJ prior s h Cstar (zOf x) (k, pt)) :=
    hxhat.sub (hT.comp hz)
  -- the displacement on the retained histories
  have hsmall : ∀ x ∈ R, ‖xhat x - coarsePotentialPoint cρ hJ prior s h Cstar (zOf x) (k, pt)‖ ^ 2 / a ≤
      cc / Lq := by
    intro x hx
    obtain ⟨hmx, hestx, hcertx⟩ := hgood x hx
    have hd := dirDom_coarse_aux_displacement prior hN hJ s hh (zOf x) (mhat x) (F' x) (Cstar := Cstar)
      (cρ := cρ) (by linarith) hc0 hε hh6 hmx (k.val + 1) hestx hcertx hc hK hR' hKR hradius hD hDq hκ'
      k.val (Nat.lt_succ_self _) pt
    rw [dirDom_exactAux_eq_potential prior hJ s (zOf x) (cρ := cρ) Cstar k pt] at hd
    rw [hxhat_eq x hx]
    refine le_trans (div_le_div_of_nonneg_right ?_ ha.le) hrs
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have key := dirDom_anchor_domination μH prior (s + 3 * h) a Lq cc (Real.exp (3 / 2)) ha hL hcc
    (Real.exp_pos _).le zOf hz μ hμH hS hRm hR hT h1
    (fun x => xhat x - coarsePotentialPoint cρ hJ prior s h Cstar (zOf x) (k, pt)) hΔ
    (fun x hx => hsmall x hx)
  have hq : Oracle.displacedAnchorQuery a
      ((fun x => coarsePotentialPoint cρ hJ prior s h Cstar x (k, pt)) ∘ zOf)
      (fun x => xhat x - coarsePotentialPoint cρ hJ prior s h Cstar (zOf x) (k, pt)) =
      fun q => Oracle.anchorQuery a (xhat q.1) q.2 := by
    funext q
    simp [Oracle.displacedAnchorQuery]
  rw [hq] at key
  exact key

include hprior in
/-- **Domination of the computed anchor query at the Euler look-ahead point.**  The computed point
`x_E = z + (e^{3h} - 1) m̂` is within `6 h ε` of the exact Euler point `z + (e^{3h} - 1) m_s(z)`
(`norm_dirDom_euler_shift_le`), where `ε` bounds the cache error on the retained histories. -/
theorem dirDom_euler_anchor_domination_of_computed {J : ℕ} (hJ : 2 ≤ J) (cρ : ℝ) [RhoJOK J cρ]
    (s h Cstar eps L b d1 : ℝ) (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar) (heps : 0 < eps) (hepsL : eps ≤ L)
    (m : ℕ) (hm : m ≤ J) (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
    (κ : RhoGoodConsts) (hκ : κ.LE (RhoGoodConsts.hard L b d1))
    (hSg : ∀ x ∈ S, RhoGoodG cρ prior hJ s h Cstar κ x m)
    (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ ≤ Channel.outputLaw prior s)
    {H : Type*} [MeasurableSpace H] (μH : Measure H) [IsFiniteMeasure μH]
    (zOf : H → EuclideanSpace ℝ ι) (hz : Measurable zOf) (hμH : μH.map zOf ≤ μ)
    {R : Set H} (hRm : MeasurableSet R) (hR : R ⊆ zOf ⁻¹' S)
    (a Lq cc : ℝ) (ha : 0 < a) (hL : 0 < Lq) (hcc : 0 < cc)
    (mhat : H → EuclideanSpace ℝ ι) (hmhat : Measurable mhat) {ε : ℝ} (hε : 0 ≤ ε)
    (hcache : ∀ x ∈ R, ‖mhat x - Channel.posteriorMean prior s (zOf x)‖ ≤ ε)
    (hrs : (6 * h * ε) ^ 2 / a ≤ cc / Lq) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ ι)))
        (Oracle.anchorQueryRetention a
          (fun x => Tests.cachedEulerPoint (zOf x) (mhat x) (Real.exp (3 * h)) -
            eulerMap prior s (3 * h) (zOf x)) ∩ R ×ˢ univ)
        (fun q => Oracle.anchorQuery a (Tests.cachedEulerPoint (zOf q.1) (mhat q.1) (Real.exp (3 * h))) q.2) ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp (1 + cc / (2 * Lq))) •
        Channel.outputLaw prior (s + 3 * h - Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hh : 0 < h := p.step_pos
  obtain ⟨hE, -, -⟩ := rhoJ_comparison_domination_of_goodG cρ prior hprior hJ s h Cstar eps L b d1 p h3 hC heps
    hepsL m hm S hS κ hκ hSg μ hμ
  have hT : Measurable (eulerMap prior s (3 * h)) := Posterior.measurable_eulerMap prior hp s (3 * h)
  have hxE : Measurable (fun x => Tests.cachedEulerPoint (zOf x) (mhat x) (Real.exp (3 * h))) := by
    unfold Tests.cachedEulerPoint; fun_prop
  have hΔ : Measurable (fun x => Tests.cachedEulerPoint (zOf x) (mhat x) (Real.exp (3 * h)) -
      eulerMap prior s (3 * h) (zOf x)) := hxE.sub (hT.comp hz)
  have hsmall : ∀ x ∈ R, ‖Tests.cachedEulerPoint (zOf x) (mhat x) (Real.exp (3 * h)) -
      eulerMap prior s (3 * h) (zOf x)‖ ^ 2 / a ≤ cc / Lq := by
    intro x hx
    have hn := norm_dirDom_euler_shift_le prior s h ε (zOf x) (mhat x) hh.le h3 hε (hcache x hx)
    have e : Tests.cachedEulerPoint (zOf x) (mhat x) (Real.exp (3 * h)) - eulerMap prior s (3 * h) (zOf x) =
        -((Real.exp (3 * h) - 1) • (Channel.posteriorMean prior s (zOf x) - mhat x)) := by
      have := dirDom_euler_shift_eq prior s h (zOf x) (mhat x)
      rw [coarseTrajectoryEuler_eq_eulerMap] at this
      rw [← this]; abel
    rw [e, norm_neg]
    exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) ha.le) hrs
  have key := dirDom_anchor_domination μH prior (s + 3 * h) a Lq cc (Real.exp 1) ha hL hcc (Real.exp_pos _).le
    zOf hz μ hμH hS hRm hR hT hE _ hΔ hsmall
  have hq : Oracle.displacedAnchorQuery a (eulerMap prior s (3 * h) ∘ zOf)
      (fun x => Tests.cachedEulerPoint (zOf x) (mhat x) (Real.exp (3 * h)) -
        eulerMap prior s (3 * h) (zOf x)) =
      fun q => Oracle.anchorQuery a (Tests.cachedEulerPoint (zOf q.1) (mhat q.1) (Real.exp (3 * h))) q.2 := by
    funext q
    simp [Oracle.displacedAnchorQuery]
  rw [hq] at key
  exact key

include hprior in
/-- **Domination of the computed anchor query at a node of round `k + 1`**: the computed nominal point is the
real value `Ẑ^{[k+1]}_u`, within `(56/3) h ε` of the exact `Z^{[k+1],⋆}_u` by `dirDom_coarse_displacement`
(rounds `≤ k`).  Row `k ≤ m` of `RhoGood` certifies the exact nominal law (`rhoJ_comparison_domination`). -/
theorem dirDom_node_anchor_domination_of_computed {N : ℕ} (hJ : 2 ≤ N + 1) (cρ : ℝ) [RhoJOK (N + 1) cρ]
    (s h Cstar eps L b d1 : ℝ) (p : CoarseTrajectoryScale (N + 1) b d1 h L Cstar)
    (h3 : 3 * h ≤ Real.log 2) (hC : 32 ≤ Cstar) (heps : 0 < eps) (hepsL : eps ≤ L)
    (m : ℕ) (hm : m ≤ N + 1) (S : Set (EuclideanSpace ℝ ι)) (hS : MeasurableSet S)
    (κ : RhoGoodConsts) (hκ : κ.LE (RhoGoodConsts.hard L b d1))
    (hSg : ∀ x ∈ S, RhoGoodG cρ prior hJ s h Cstar κ x m)
    (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ ≤ Channel.outputLaw prior s)
    {H : Type*} [MeasurableSpace H] (μH : Measure H) [IsFiniteMeasure μH]
    (zOf : H → EuclideanSpace ℝ ι) (hz : Measurable zOf) (hμH : μH.map zOf ≤ μ)
    {R : Set H} (hRm : MeasurableSet R) (hR : R ⊆ zOf ⁻¹' S)
    (a Lq cc : ℝ) (ha : 0 < a) (hL : 0 < Lq) (hcc : 0 < cc)
    (k : Fin (N + 1)) (hk : k.val ≤ m) (u : ℝ) (hu : u ∈ Icc s (s + h))
    (mhat : H → EuclideanSpace ℝ ι) (F' : H → ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (xhat : H → EuclideanSpace ℝ ι) (hxhat : Measurable xhat)
    {ε c K R' Lacc : ℝ} (hε : 0 ≤ ε) (hh2 : h ≤ 1 / 2)
    (hgood : ∀ x ∈ R, DomIterGood prior hJ s h (zOf x) (mhat x) (F' x) (k.val + 1) ε c K Lacc)
    (hxhat_eq : ∀ x ∈ R, xhat x = dirApproxCoarsePicard hJ s h (zOf x) (mhat x) (F' x) (k.val + 1) u)
    (hc : 0 < c) (hK : 1 ≤ K) (hR' : 0 ≤ R') (hKR : K ≤ R' ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R' ^ 2 / 2)
    (hD : 56 / 3 * h * ε * R' ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hDq : (56 / 3 * h * ε) ^ 2 / c ≤ 1)
    (hκ' : 4 * h * (3 * max 1 Lacc) ≤ 1 / 4)
    (hrs : (56 / 3 * h * ε) ^ 2 / a ≤ cc / Lq) :
    Oracle.restrictedQueryLaw (μH.prod (stdGaussian (EuclideanSpace ℝ ι)))
        (Oracle.anchorQueryRetention a
          (fun x => xhat x - canonicalCoarsePicard prior hJ s h (k.val + 1) u (zOf x)) ∩ R ×ˢ univ)
        (fun q => Oracle.anchorQuery a (xhat q.1) q.2) ≤
      ENNReal.ofReal (Real.exp (lebesgueLog (N + 1 - 1) * (13 * interpolationRemainderConstant 2 *
          coarseTrajectoryQ (N + 1) b / h) * (u - s) + 1) * Real.exp (1 + cc / (2 * Lq))) •
        Channel.outputLaw prior (u - Real.log (Oracle.queryScale a)) := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hN : 0 < N := by omega
  have hh : 0 < h := p.step_pos
  obtain ⟨-, -, hK3⟩ := rhoJ_comparison_domination_of_goodG cρ prior hprior hJ s h Cstar eps L b d1 p h3 hC
    heps hepsL m hm S hS κ hκ hSg μ hμ
  have hT : Measurable (canonicalCoarsePicard prior hJ s h (k.val + 1) u) :=
    measurable_canonicalCoarsePicard prior hJ s h hp (k.val + 1) u
  have hΔ : Measurable (fun x => xhat x - canonicalCoarsePicard prior hJ s h (k.val + 1) u (zOf x)) :=
    hxhat.sub (hT.comp hz)
  have hsmall : ∀ x ∈ R, ‖xhat x - canonicalCoarsePicard prior hJ s h (k.val + 1) u (zOf x)‖ ^ 2 / a ≤
      cc / Lq := by
    intro x hx
    obtain ⟨hmx, hestx, hcertx⟩ := hgood x hx
    have hd := (dirDom_coarse_displacement prior hN hJ s hh (zOf x) (mhat x) (F' x) hε hh2 hmx (k.val + 1)
      hestx hcertx hc hK hR' hKR hradius hD hDq hκ').1 (k.val + 1) le_rfl u hu
    rw [hxhat_eq x hx]
    refine le_trans (div_le_div_of_nonneg_right ?_ ha.le) hrs
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have key := dirDom_anchor_domination μH prior u a Lq cc _ ha hL hcc (Real.exp_pos _).le zOf hz μ hμH hS hRm
    hR hT (hK3 k hk u hu) _ hΔ hsmall
  have hq : Oracle.displacedAnchorQuery a (canonicalCoarsePicard prior hJ s h (k.val + 1) u ∘ zOf)
      (fun x => xhat x - canonicalCoarsePicard prior hJ s h (k.val + 1) u (zOf x)) =
      fun q => Oracle.anchorQuery a (xhat q.1) q.2 := by
    funext q
    simp [Oracle.displacedAnchorQuery]
  rw [hq] at key
  exact key

/-- **The form consumed by the first-failure bound.**  Markov's inequality with the domination of
`dirDom_aux_anchor_domination_of_computed` (or the Euler / node versions): the history mass of the retained anchor
queries with a prescribed score error failure `‖error(x^{anc})‖ > θ` is at most `C · budget / θ²`.
This is `Oracle.restricted_query_error_probability` (the stage lemma behind `dirProp_firstScoreFailure_le`) at the
dominations above. -/
theorem dirDom_scoreFailure_of_domination {H E' : Type*} [MeasurableSpace H] [NormedAddCommGroup E']
    [MeasurableSpace E'] [BorelSpace E'] (μ' : Measure H) (retained : Set H) (query : H → E')
    (hq : Measurable query) (ν : Measure E') (C budget : ℝ≥0∞)
    (hdom : Oracle.restrictedQueryLaw μ' retained query ≤ C • ν)
    (error : E' → E') (he : Measurable error) (θ : ℝ) (hθ : 0 < θ)
    (herr : (∫⁻ x, ENNReal.ofReal (‖error x‖ ^ 2) ∂ν) ≤ budget) :
    μ' (retained ∩ {q | θ < ‖error (query q)‖}) ≤ (C * budget) / ENNReal.ofReal (θ ^ 2) := by
  rw [inter_comm]
  exact (Measure.le_restrict_apply _ _).trans
    (Oracle.restricted_query_error_probability μ' retained query hq ν C budget hdom error he θ hθ herr)

end Anchor

end SqrtDiffusion.Algorithm.DirectApprox
