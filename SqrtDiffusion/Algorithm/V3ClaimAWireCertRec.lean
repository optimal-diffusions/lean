import SqrtDiffusion.Algorithm.V3ClaimAWireCert
import SqrtDiffusion.Algorithm.V3CorrectorRemainingDrift
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgMeasurable

/-!
# The T5 adapter in the form of the certificate record

`coarse_hyps_of_cert`: from the conclusions of `predictor_certificate_approx_firstExc` (i) (the conjuncts of the certificate of
an accepted coarse step: starting moment bound, cache error, moment and covariance bounds along `dirKLPrev`, residual on the
panels) to the hypotheses `hcache`, `hcov` of `claimA_two_radii`, and the full residual record `PicardResidual` (whose
`selected` field is the hypothesis `hsel` of `claimA_two_radii`), for the stored array
`coarseStoredK` of the *unconditional* recurrence at `K_Pic` rounds (equal to the stored array of the executed program when
the step is accepted, `coarseStoredK_eq_of_accepted`).  The unconditional array is a measurable function of the starting
point and seeds (`measurable_coarseStoredK`), which makes the corrector a Markov kernel on `(z, seeds)`.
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

/-- **The stored array of the unconditional recurrence** at `K_Pic` rounds from the starting point `z` and the seeds `sd`. -/
def coarseStoredK (S : DirApproxSchedData) (h : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin S.data.d)) (sd : DirApproxV3KLFlat (schedParams S h) (Fin S.data.d)) :
    CoarseStored (schedParams S h).J (Fin S.data.d) :=
  dirApproxV3VStoredBefore (schedParams S h) (schedParams_two_le_J S h) s h score z (dirApproxV3KLToSeeds sd).toV3
    (schedParams S h).K

theorem measurable_coarseStoredK (S : DirApproxSchedData) (h : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (hscore : Measurable (Function.uncurry score)) (s : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d) =>
      coarseStoredK S h score s q.1 q.2) :=
  dirApproxV3KL_measurable_storedBefore score hscore (schedParams S h) (schedParams_two_le_J S h) s h
    (schedParams S h).K

theorem coarseStoredK_eq_of_accepted (S : DirApproxSchedData) (h : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hacc : (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true) :
    coarseStoredOf S h score s q = coarseStoredK S h score s q.1 q.2 := by
  obtain ⟨cache', c0', cs', r, hpr', hc', hr', hrun', hres', hstoredrec⟩ :=
    dirApproxV3KLCoarsePotential_accepted_residual (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h)
      s h q.1 (dirApproxV3KLToSeeds q.2) score (S.prec_pos h) hacc
  rw [hc'] at hstoredrec
  exact hstoredrec

/-! ### The full residual record from the panel bound -/

section Residual
variable {ι : Type*} [Fintype ι]

/-- **The residual record `PicardResidual` from the panel bound and the startup residual.**  The selected derivative is
`coarseSelectedDerivative_bound`.  The remaining two one-sided values are the left-hand panel derivative at the right end of
each closed panel, which is the within-panel derivative there (so the closed-panel hypothesis `hP` already covers it), and
the left-hand value `e^{τ₀} m` at the end of the startup interval, which is covered by the startup residual `hstart`. -/
theorem picardResidual_of_panels {N Jn : ℕ} (e : Jn = N + 1) (hJ : 2 ≤ Jn) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (z m : EuclideanSpace ℝ ι)
    (values : CoarseArray Jn ι) (F : ℝ → EuclideanSpace ℝ ι)
    (hFe : coarseStoredEval hJ s h z m (some values) = F) {ε : ℝ}
    (hstart : ∀ u ∈ Icc s (s + directCoarseStartup Jn h),
      ‖Real.exp (u - s) • m - Channel.posteriorMean prior u (directEulerCurve s z m u)‖ ≤ ε)
    (hP : ∀ i : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h i, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt F d (directCoarsePanel (N + 1) s h i) t →
      ‖d - Channel.posteriorMean prior t (F t)‖ ≤ ε) :
    PicardResidual hJ s h prior z m (some values) ε := by
  subst e
  refine ⟨coarseSelectedDerivative_bound rfl hJ s hh prior z m values F hFe hstart hP, ?_, ?_⟩
  · -- the left value at the end of the startup interval
    rintro v -
    rw [coarseStoredEval_startup hJ s hh z m (some values) le_rfl]
    have h1 := hstart (s + directCoarseStartup (N + 1) h)
      ⟨by linarith [directCoarseStartup_pos (N + 1) hh], le_rfl⟩
    simpa using h1
  · -- the left-hand panel derivative at the right end of a closed panel
    rintro v hv i
    rw [← Option.some.inj hv]
    have hmem : directCoarseEndpoint (N + 1) s h i.succ ∈ directCoarsePanel (N + 1) s h i :=
      ⟨(directCoarseEndpoint_strictMono (N + 1) s hh).monotone (Fin.castSucc_le_succ i), le_rfl⟩
    have hd := coarseStored_hasDerivWithin_panel hJ s hh z m values i hmem
    rw [hFe] at hd
    have hbd := hP i _ hmem _ hd
    rw [← hFe] at hbd
    simpa only [coarseStoredPanelDerivative, picardPiece] using hbd

end Residual

section Rec

variable {S : DirApproxSchedData} {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
include hF hhi

/-- **The adapter from the certificate record.**  The hypotheses are the conjuncts of the certificate of an accepted coarse
step (as stated by `predictor_certificate_approx_firstExc` (i)); the conclusion is the list of premises of `claimA_two_radii`
for `m = dirApproxV3Cache score s z` and the stored array `coarseStoredK`. -/
theorem coarse_hyps_of_cert (z : EuclideanSpace ℝ (Fin S.data.d))
    (sd : DirApproxV3KLFlat (schedParams S h) (Fin S.data.d))
    (hmom : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1))
    (hcache : ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ S.Ec h)
    (hmomcov : ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score z
        (dirApproxV3KLToSeeds sd) (schedParams S h).K u) (dirKLPredTheta / 90)
        (1000 * (S.J : ℝ) ^ 3 * S.d1 * S.L2 ^ 2) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirKLPrev (schedParams S h)
        (schedParams_two_le_J S h) s h score z (dirApproxV3KLToSeeds sd) (schedParams S h).K u))) ≤
        632 * (12 * S.tol h))
    (hpan : ∀ i : Fin (NN S + 1), ∀ t ∈ directCoarsePanel (NN S + 1) s h i, ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score z
        (dirApproxV3KLToSeeds sd) (schedParams S h).K) d (directCoarsePanel (NN S + 1) s h i) t →
      ‖d - Channel.posteriorMean prior t (dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score z
        (dirApproxV3KLToSeeds sd) (schedParams S h).K t)‖ ≤ S.eps h) :
    ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ S.eps h ∧
    PicardResidual (schedParams_two_le_J S h) s h prior z (dirApproxV3Cache score s z)
      (coarseStoredK S h score s z sd) (S.eps h) ∧
    (∀ u ∈ Icc s (s + h),
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (coarseStoredEval (schedParams_two_le_J S h) s h z
        (dirApproxV3Cache score s z) (coarseStoredK S h score s z sd) u))) ≤ 7584 * S.tol h) := by
  have hh : 0 < h := S.sched.hF_pos.trans hF
  have hcacheε : ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ S.eps h :=
    hcache.trans (Ec_le_eps S hhi)
  have hcurve' : coarseStoredEval (schedParams_two_le_J S h) s h z (dirApproxV3Cache score s z)
      (coarseStoredK S h score s z sd) = dirKLPrev (schedParams S h) (schedParams_two_le_J S h) s h score z
        (dirApproxV3KLToSeeds sd) (schedParams S h).K :=
    dirKL_storedBefore_eval (sd := dirApproxV3KLToSeeds sd) hh (schedParams S h).K
  have hKpos : (schedParams S h).K = ((schedParams S h).K - 1) + 1 := by
    have : 0 < S.J := S.sched.common.J_pos
    show S.J = (S.J - 1) + 1
    omega
  have hsome : ∃ values : CoarseArray (schedParams S h).J (Fin S.data.d),
      coarseStoredK S h score s z sd = some values := by
    unfold coarseStoredK dirApproxV3VStoredBefore
    rw [hKpos]
    exact ⟨_, rfl⟩
  obtain ⟨values, hvalues⟩ := hsome
  rw [hvalues] at hcurve' ⊢
  refine ⟨hcacheε, ?_, ?_⟩
  · refine picardResidual_of_panels (N := NN S) (hNJ S) (schedParams_two_le_J S h) s hh prior z
      (dirApproxV3Cache score s z) values _ hcurve' (ε := S.eps h) ?_ ?_
    · obtain ⟨ht, hΔ, hεst⟩ := S.startup_margins hh hhi
      intro u hu'
      refine (dirRes_startup_residual prior s z (dirApproxV3Cache score s z) (Ec := S.Ec h)
        (by have := S.sched.common.one_lt_d1; linarith) ht hΔ hcache hmom hu').trans hεst
    · intro i t ht d hd
      exact hpan i t ht d hd
  · intro u hu'
    rw [hcurve']
    have := (hmomcov u hu').2
    linarith

end Rec

end SqrtDiffusion.Algorithm.DirectApprox
