import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExc
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgAccepted
import SqrtDiffusion.Algorithm.Execution.CorrectorStored
import SqrtDiffusion.Parameters.DirApproxSchedResidual
import SqrtDiffusion.Predictor.DirectResidual.DirResStartup

/-!
# The T5 adapter: certificates of an accepted coarse step as the hypotheses of `claimA_two_radii`

`predictor_certificate_approx_firstExc` (i) (T5) and `dirKLMs_start_of_not` give, for an accepted history `q` outside
`dirKLMsException`, the starting posterior moment bound, the cache error, and the bounds along the iterate `dirKLPrev ... K`
(covariance and residual on the panels).  The corrector theorem `claimA_two_radii` instead wants these for the *stored array*
of the executed coarse program: `hmoment`, `hcache`, `hsel` (the selected derivative `coarseStoredDerivative` of the stored
predictor against the exact posterior mean along `coarseStoredEval`) and `hcov` on all of `[s, s + h]`.

* `coarseStoredOf`: the stored array of the coarse step at `q` (namespace `SqrtDiffusion.Algorithm.DirectApprox`);
* `Ec_le_eps_div`: `E_c ≤ ε_h / 147460` (extracted from `startup_margins`);
* `coarseSelectedDerivative_bound`: generic selected-derivative bound from the panel bound (T5 (i), third conjunct) and the
  startup residual;
* `coarse_certificates_of_accepted`: the four hypotheses of `claimA_two_radii` for `coarseStoredOf`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

/-! ### The stored array of the coarse step -/

/-- **The stored array of the coarse step at `q = (z, seeds)`**: the `stored` field of the potential result of the coarse
program (`some` array of the last Picard round for an accepted step with `K_Pic ≥ 1`). -/
def coarseStoredOf (S : DirApproxSchedData) (h : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d)) :
    CoarseStored (schedParams S h).J (Fin S.data.d) :=
  (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
    (dirApproxV3KLToSeeds q.2) score).stored

/-! ### Numerical facts -/

/-- `E_c ≤ ε_h / 147460` (the cache error is a small fraction of `ε_h`; proof as in `startup_margins`). -/
theorem Ec_le_eps_div (S : DirApproxSchedData) {h : ℝ} (hhi : h ≤ S.hC) :
    S.Ec h ≤ S.eps h / 147460 := by
  have hEcE := S.Ec_le_E hhi
  have hE := S.sched.retainedCal_E_le h
  have hbig := S.L2_ge_big
  have hε := S.sched.epsilon_pos h
  have hEc : S.Ec h ≤ S.eps h / S.L2 := hEcE.trans hE
  refine hEc.trans ?_
  exact div_le_div_of_nonneg_left hε.le (by norm_num) hbig

theorem Ec_le_eps (S : DirApproxSchedData) {h : ℝ} (hhi : h ≤ S.hC) : S.Ec h ≤ S.eps h := by
  have h1 := Ec_le_eps_div S hhi
  have hε := S.sched.epsilon_pos h
  linarith

/-! ### Selected derivative from the panel bound -/

section Selected
variable {ι : Type*} [Fintype ι]

/-- A panel index with `u` in its half-open panel, for `s + τ₀ ≤ u < s + h`. -/
theorem exists_panel_active (N : ℕ) (s : ℝ) {h : ℝ} (hh : 0 < h) {u : ℝ}
    (hu0 : s + directCoarseStartup (N + 1) h ≤ u) (hu1 : u < s + h) :
    ∃ i : Fin (N + 1), correctorPanelActive (N + 1) s h i u := by
  classical
  let A : Finset (Fin (N + 1 + 1)) := Finset.univ.filter (fun k => directCoarseEndpoint (N + 1) s h k ≤ u)
  have hne : A.Nonempty := ⟨0, by simpa [A, directCoarseEndpoint_zero] using hu0⟩
  set k := A.max' hne with hk
  have hkA : k ∈ A := Finset.max'_mem A hne
  have hkle : directCoarseEndpoint (N + 1) s h k ≤ u := (Finset.mem_filter.1 hkA).2
  have hlast : k ≠ Fin.last (N + 1) := by
    intro hl
    rw [hl, directCoarseEndpoint_last] at hkle
    linarith
  obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 hlast
  refine ⟨i, ?_⟩
  refine ⟨by rw [hi]; exact hkle, ?_⟩
  by_contra hcon
  have hle : directCoarseEndpoint (N + 1) s h i.succ ≤ u := not_lt.1 hcon
  have hmem : i.succ ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩
  have h1 : i.succ ≤ k := Finset.le_max' A _ hmem
  rw [← hi] at h1
  have : (i.castSucc : Fin (N + 1 + 1)) < i.succ := Fin.castSucc_lt_succ
  exact absurd h1 (not_le.2 this)

/-- **The selected derivative of the stored array along a curve `F`**: if `F` is the stored curve and satisfies the residual
bound on every closed panel (in the form of T5 (i), third conjunct) and the Euler curve satisfies it on the startup
interval, then the selected derivative `coarseStoredDerivative` of the stored array satisfies it on all of `[s, s + h]`. -/
theorem coarseSelectedDerivative_bound {N Jn : ℕ} (e : Jn = N + 1) (hJ : 2 ≤ Jn) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (z m : EuclideanSpace ℝ ι) (values : CoarseArray Jn ι)
    (F : ℝ → EuclideanSpace ℝ ι) (hF : coarseStoredEval hJ s h z m (some values) = F) {ε : ℝ}
    (hstart : ∀ u ∈ Icc s (s + directCoarseStartup Jn h),
      ‖Real.exp (u - s) • m - Channel.posteriorMean prior u (directEulerCurve s z m u)‖ ≤ ε)
    (hP : ∀ i : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h i, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt F d (directCoarsePanel (N + 1) s h i) t →
      ‖d - Channel.posteriorMean prior t (F t)‖ ≤ ε) :
    ∀ u ∈ Icc s (s + h),
      ‖coarseStoredDerivative hJ s h m (some values) u -
        Channel.posteriorMean prior u (coarseStoredEval hJ s h z m (some values) u)‖ ≤ ε := by
  subst e
  intro u hu
  have hmono := (directCoarseEndpoint_strictMono (N + 1) s hh).monotone
  -- the panel case
  have hpanel : ∀ i : Fin (N + 1), u ∈ directCoarsePanel (N + 1) s h i →
      ‖coarseStoredPanelDerivative hJ s (h := h) m values i u -
        Channel.posteriorMean prior u (coarseStoredEval hJ s h z m (some values) u)‖ ≤ ε := by
    intro i hui
    have hd := coarseStored_hasDerivWithin_panel hJ s hh z m values i hui
    rw [hF] at hd ⊢
    exact hP i u hui _ hd
  by_cases hs0 : u < s + directCoarseStartup (N + 1) h
  · rw [coarseStoredDerivative_before_startup hJ s hh m values hs0,
      coarseStoredEval_startup hJ s hh z m (some values) hs0.le]
    exact hstart u ⟨hu.1, hs0.le⟩
  · rw [not_lt] at hs0
    by_cases hfin : u = s + h
    · subst hfin
      let i : Fin (N + 1) := ⟨N + 1 - 1, by omega⟩
      have hsucc : i.succ = Fin.last (N + 1) := by
        apply Fin.ext
        simp [i]
      have hui : s + h ∈ directCoarsePanel (N + 1) s h i := by
        refine ⟨?_, ?_⟩
        · rw [← directCoarseEndpoint_last (N + 1) s h, ← hsucc]
          exact hmono (Fin.castSucc_le_succ i)
        · rw [← directCoarseEndpoint_last (N + 1) s h, ← hsucc]
      rw [coarseStoredDerivative_final hJ s m values]
      exact hpanel i hui
    · have hu1 : u < s + h := lt_of_le_of_ne hu.2 hfin
      obtain ⟨i, hi⟩ := exists_panel_active N s hh hs0 hu1
      rw [coarseStoredDerivative_active hJ s hh m values hi]
      exact hpanel i ⟨hi.1, hi.2.le⟩

end Selected

/-! ### The adapter -/

section Main

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
  (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G hκ hκmix hκlow hF hhi hprior hscore hass hu

/-- **The T5 adapter.**  For an accepted history `q` outside `dirKLMsException`, with `m = m̂_s^cache = dirApproxV3Cache score s q.1`
and `stored = coarseStoredOf S h score s q` (the stored array of the executed coarse program), the hypotheses `hmoment`, `hcache`
(with `E_c`, and with `ε_h`), `hsel`, `hcov` of `claimA_two_radii` hold, with `hcov` at `L = 7584 · tol_h` (`= 632 · 12 · tol_h`),
which is at least `1`. -/
theorem coarse_certificates_of_accepted
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hq : q ∉ dirKLMsException S h prior score s)
    (hacc : (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true) :
    PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) ∧
    ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.Ec h ∧
    ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.eps h ∧
    (∀ u ∈ Icc s (s + h),
      ‖coarseStoredDerivative (schedParams_two_le_J S h) s h (dirApproxV3Cache score s q.1) (coarseStoredOf S h score s q) u -
        Channel.posteriorMean prior u (coarseStoredEval (schedParams_two_le_J S h) s h q.1
          (dirApproxV3Cache score s q.1) (coarseStoredOf S h score s q) u)‖ ≤ S.eps h) ∧
    (∀ u ∈ Icc s (s + h),
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (coarseStoredEval (schedParams_two_le_J S h) s h q.1
        (dirApproxV3Cache score s q.1) (coarseStoredOf S h score s q) u))) ≤ 7584 * S.tol h) ∧
    1 ≤ 7584 * S.tol h := by
  have hlo : S.hF ≤ h := hF.le
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hT := (predictor_certificate_approx_firstExc G hκ hκmix hκlow hF hhi prior hprior score hscore s umax εsc hass hu).1
    q hq hacc
  obtain ⟨hcache, hmomcov, hpan⟩ := hT
  have hmom := dirKLMs_start_of_not hq
  have hcacheε : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ S.eps h :=
    hcache.trans (Ec_le_eps S hhi)
  -- identification of the stored curve with the iterate `dirKLPrev`
  obtain ⟨cache, c0, cs, hpr, hcach, hlen, hcurve⟩ := dirApproxV3KLCoarse_accepted_semantics
    (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1 (dirApproxV3KLToSeeds q.2) score hh
    (S.prec_pos h) hacc
  have hcurve' : coarseStoredEval (schedParams_two_le_J S h) s h q.1 (dirApproxV3Cache score s q.1)
      (coarseStoredOf S h score s q) = dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score q.1
        (dirApproxV3KLToSeeds q.2) (schedParams S h).K := by
    funext u
    have := hcurve u
    rw [hcach] at this
    exact this
  -- the stored array is `some`
  obtain ⟨cache', c0', cs', r, hpr', hc', hr', hrun', hres', hstoredrec⟩ :=
    dirApproxV3KLCoarsePotential_accepted_residual (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
      s h q.1 (dirApproxV3KLToSeeds q.2) score (S.prec_pos h) hacc
  have hKpos : (schedParams S h).K = ((schedParams S h).K - 1) + 1 := by
    have : 0 < S.J := S.sched.common.J_pos
    show S.J = (S.J - 1) + 1
    omega
  have hsome : ∃ values : CoarseArray (schedParams S h).J (Fin S.data.d),
      coarseStoredOf S h score s q = some values := by
    unfold coarseStoredOf
    rw [hstoredrec, hKpos]
    exact ⟨_, rfl⟩
  obtain ⟨values, hvalues⟩ := hsome
  rw [hvalues] at hcurve' ⊢
  have hhcov : ∀ u ∈ Icc s (s + h),
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (coarseStoredEval (schedParams_two_le_J S h) s h q.1
        (dirApproxV3Cache score s q.1) (some values) u))) ≤ 7584 * S.tol h := by
    intro u hu'
    rw [hcurve']
    have := (hmomcov u hu').2
    linarith
  -- the selected derivative
  have hsel := coarseSelectedDerivative_bound (N := NN S) (hNJ S) (schedParams_two_le_J S h) s hh prior q.1
    (dirApproxV3Cache score s q.1) values _ hcurve'
    (ε := S.eps h) ?_ ?_
  · refine ⟨hmom, hcache, hcacheε, hsel, hhcov, ?_⟩
    have h1 : 1 ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    linarith
  · -- startup
    obtain ⟨ht, hΔ, hεst⟩ := S.startup_margins hh hhi
    intro u hu'
    refine (dirRes_startup_residual prior s q.1 (dirApproxV3Cache score s q.1) (Ec := S.Ec h)
      (by have := S.sched.common.one_lt_d1; linarith) ht hΔ hcache hmom hu').trans hεst
  · -- panels
    intro i t ht d hd
    exact hpan i t ht d hd

end Main

end SqrtDiffusion.Algorithm.DirectApprox
