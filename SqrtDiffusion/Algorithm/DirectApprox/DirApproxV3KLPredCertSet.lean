import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsAssembly
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropagSchedFinal

/-!
# `prop:predictor-certificate`, approximate scores: the forward KL replica hypotheses on the good starting points

`docs/implementation/T5-v3-predcert.md`.  The pre-draw hypotheses `Tests.KLScoreHyp` of `lem:forward-kl-score` (nominal-law domination, likelihood shifts, traces,
displacement margin, `L^2` score error) at the `J + 2` quadrature nodes cannot hold for an arbitrary restricted measure `μ ≤ q_s` of starting points: they involve the
starting moment event, the starting covariance bound and the cache accuracy of the starting point.  They hold on the set `A = dirKLPredStart` of starting points that carry
these three facts (which every history retained after the starting slot has: `dirKLPredStart_of_retained`), for the exact-score Euler maps `barX j = eulerMap (log v_j)`.

* `klPreShift_norm_le`: the likelihood shift, the trace and the bridge displacement at a node from the starting event and the cache accuracy;
* `dirKLPredStart`, `measurableSet_dirKLPredStart`, `dirKLPredStart_of_retained`;
* `dirKLPred_klScoreHyp`: `KLScoreHyp` for `μ.restrict A` from the score error assumption (`eq:score-assumption-normalized`) at the query times and the starting certificates.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Pre

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The likelihood shift, the trace and the bridge displacement at a quadrature node** of the forward KL test, for the exact-score Euler point
`barX_j(z) = z + (v_j - 1) m_s(z)` of the node `j` (`v_j ∈ [1, e^{3h}]`): from the starting event `(1/32, 16 d₁)` and the cache accuracy `E_c`, by the forward moments at the exact
point (`dirKL_exactPoint_data`). -/
theorem klPreShift_norm_le (s h Ec d1 ϑ ah : ℝ) (J : ℕ) (j : Fin (J + 2)) (cache : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ ι)
    (hd1 : 1 ≤ d1) (hh : 0 ≤ h) (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (h3 : 3 * h ≤ 1 / 65) (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048)
    (hcache : ‖cache z - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : 0 ≤ Ec)
    (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)) (hah : 0 < ah) :
    ‖Tests.klPreShift prior s (Tests.approxKLScale (Real.exp (3 * h)) J j)
        (Tests.approxKLPrecision (Real.exp (3 * h)) ah J j) (fun z => z) cache
        (Posterior.eulerMap prior s (Real.log (Tests.approxKLScale (Real.exp (3 * h)) J j))) z‖ ≤
      (Real.exp (3 * h) - 1) * Ec / Real.sqrt ah + Real.sqrt ah * (Real.exp (3 * h) * Ec + 385 * Real.sqrt (17 * d1)) ∧
    (Tests.approxKLPrecision (Real.exp (3 * h)) ah J j / Tests.approxKLScale (Real.exp (3 * h)) J j ^ 2) *
      Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (Tests.approxKLScale (Real.exp (3 * h)) J j))
        (Posterior.eulerMap prior s (Real.log (Tests.approxKLScale (Real.exp (3 * h)) J j)) z)) ≤ ah * (16 * d1 / ϑ) ∧
    ‖Oracle.bridgeDisplacement
        (Tests.approxKLPrecision (Real.exp (3 * h)) ah J j / Tests.approxKLScale (Real.exp (3 * h)) J j ^ 2)
        (Tests.klDisplacement (Tests.approxKLScale (Real.exp (3 * h)) J j) (fun z => z) cache
          (Posterior.eulerMap prior s (Real.log (Tests.approxKLScale (Real.exp (3 * h)) J j)))) z‖ ≤
      Oracle.queryScale ah * ((Real.exp (3 * h) - 1) * Ec) / Real.sqrt ah := by
  have hvp1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  set w := Tests.approxKLScale (Real.exp (3 * h)) J j with hw
  have hw1 : 1 ≤ w := Tests.one_le_approxKLScale hvp1 J j
  have hwv : w ≤ Real.exp (3 * h) := Tests.approxKLScale_le hvp1 J j
  have hwpos : 0 < w := by linarith
  have hτ0 : 0 ≤ Real.log w := Real.log_nonneg hw1
  have hτh : Real.log w ≤ 3 * h := by
    rw [← Real.log_exp (3 * h)]; exact Real.log_le_log hwpos hwv
  have hexp : Real.exp (Real.log w) = w := Real.exp_log hwpos
  have ha_eq : Tests.approxKLPrecision (Real.exp (3 * h)) ah J j / w ^ 2 = ah := by
    unfold Tests.approxKLPrecision; rw [← hw]; field_simp
  have hsa : 0 < Real.sqrt ah := Real.sqrt_pos.mpr hah
  -- the displacement
  have hΔ : Tests.klDisplacement w (fun z => z) cache (Posterior.eulerMap prior s (Real.log w)) z =
      (w - 1) • (cache z - Channel.posteriorMean prior s z) := by
    unfold Tests.klDisplacement Tests.cachedEulerPoint Posterior.eulerMap
    rw [hexp]; module
  have hΔn : ‖Tests.klDisplacement w (fun z => z) cache (Posterior.eulerMap prior s (Real.log w)) z‖ ≤
      (Real.exp (3 * h) - 1) * Ec := by
    rw [hΔ, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hcache (norm_nonneg _) (by linarith)
  have hdat := dirKL_exactPoint_data prior s (Real.log w) h z (cache z)
    (Posterior.eulerMap prior s (Real.log w) z) hd1 hstart hτ0 hτh h3 h3e hcache
    (δx := 0) (by unfold Posterior.eulerMap; simp) (by norm_num) hϑ0 hϑ
  rw [hexp] at hdat
  refine ⟨?_, ?_, ?_⟩
  · unfold Tests.klPreShift Oracle.estimateHistoryShift
    rw [ha_eq]
    refine (norm_queryComparisonShift_le hah _ _ _).trans ?_
    have h1 : ‖Tests.klDisplacement w (fun z => z) cache (Posterior.eulerMap prior s (Real.log w)) z‖ / Real.sqrt ah ≤
        (Real.exp (3 * h) - 1) * Ec / Real.sqrt ah := div_le_div_of_nonneg_right hΔn hsa.le
    have h2 : ‖w • cache z - Channel.posteriorMean prior (s + Real.log w) (Posterior.eulerMap prior s (Real.log w) z)‖ ≤
        Real.exp (3 * h) * Ec + 385 * Real.sqrt (17 * d1) := by
      refine hdat.1.trans ?_
      have : w * Ec ≤ Real.exp (3 * h) * Ec := mul_le_mul_of_nonneg_right hwv hEc
      linarith
    have h3' := mul_le_mul_of_nonneg_left h2 hsa.le
    linarith
  · rw [ha_eq]
    refine mul_le_mul_of_nonneg_left ?_ hah.le |>.trans le_rfl
    exact hdat.2
  · unfold Oracle.bridgeDisplacement
    rw [ha_eq, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsa.le),
      Real.norm_of_nonneg (Oracle.queryScale_pos hah).le]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔn (Oracle.queryScale_pos hah).le) hsa.le

/-- The time `log v_j` of the quadrature node `j` lies in `[0, 3h]`. -/
theorem klNode_log_mem {h : ℝ} (hh : 0 ≤ h) (J : ℕ) (j : Fin (J + 2)) :
    0 ≤ Real.log (Tests.approxKLScale (Real.exp (3 * h)) J j) ∧
      Real.log (Tests.approxKLScale (Real.exp (3 * h)) J j) ≤ 3 * h := by
  have hvp1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hw1 := Tests.one_le_approxKLScale hvp1 J j
  have hwv := Tests.approxKLScale_le hvp1 J j
  have hwpos : 0 < Tests.approxKLScale (Real.exp (3 * h)) J j := by linarith
  refine ⟨Real.log_nonneg hw1, ?_⟩
  exact (Real.log_le_log hwpos hwv).trans (Real.log_exp (3 * h)).le

end Pre

section StartSet

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)

/-- **The good starting points**: the starting event `(1/32, 16 d₁)` and the covariance bound `|C_s(z)|_F ≤ 12 L_h` of the starting certificates `R0Start`
(`dirKLStartSet`), and the cache accuracy `‖m̂_s(z) - m_s(z)‖ ≤ E_c`.  Every history retained after the starting slot starts here (`dirKLPredStart_of_retained`). -/
def dirKLPredStart : Set (EuclideanSpace ℝ ι) :=
  dirKLStartSet S h prior s ∩ {z | ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ S.Ec h}

theorem measurableSet_dirKLPredStart (hscore : Measurable (Function.uncurry score)) :
    MeasurableSet (dirKLPredStart S h prior score s) := by
  refine (measurableSet_dirKLStartSet S h prior s).inter ?_
  have hc := dirApproxV3Measurable_cache score hscore s (z := fun z : EuclideanSpace ℝ ι => z) measurable_id
  have hm : Measurable (fun z : EuclideanSpace ℝ ι => Channel.posteriorMean prior s z) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  exact measurableSet_le (hc.sub hm).norm measurable_const

variable {S h prior score s}

/-- **A history retained after the starting slot starts at a good point**: the starting event and the covariance bound `3 κ L_h` come from the accepted starting test and
its side conditions, the cache accuracy from the side condition at the cache. -/
theorem dirKLPredStart_of_retained {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {k : DirKLConsts} {kn kv : DirKLNodeConsts}
    {kl : DirKLKLParams} (hP : P = schedParams S h)
    (Num : DirKLGoodNum h S.d1 (S.Ec h) k kn kv) {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι} {σ : DirApproxV3KLSlot P}
    (hσ : (.startCov : DirApproxV3KLSlot P) < σ)
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv (S.Ec h) kl σ) :
    q.1 ∈ dirKLPredStart S h prior score s := by
  subst hP
  obtain ⟨h1, h2⟩ := dirKL_retained_start_cert prior Num hσ hret
  exact ⟨dirKLStartSet_of_cert S h prior s h1 h2,
    dirKLGood_retained_cache prior hret (lt_trans dirKLGood_cache_lt_start hσ)⟩


end StartSet

section Hyp

variable {S : DirApproxSchedData} {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (μ : Measure (EuclideanSpace ℝ ι)) (hmu : μ ≤ Channel.outputLaw prior s)
include hlo hhi hprior hscore hmu

/-- **The pre-draw hypotheses `KLScoreHyp` of `lem:forward-kl-score` on the good starting points.**  For the restricted measure `μ.restrict A` of the good starting points
`A = dirKLPredStart` (`μ ≤ q_s` arbitrary), the exact-score Euler maps `barX_j = eulerMap (log v_j)` of the `J + 2` quadrature nodes and the constants
`C₀ = e`, `tr = a_h 16 d₁/c_f`, `B_δ = (b (e^{3h} - 1) E_c/√a_h)²` (`b = √(1 + a_h)`):
the nominal-law domination (`dirApproxR0_eulerMap_domination`, `lem:euler-density`), the likelihood shifts, traces and displacements (`klPreShift_norm_le`), and the `L²` score error
at the query times (the score error assumption `eq:score-assumption-normalized`, with all query times `s + 3h + log b ≤ u_max`).  The margin `hmarg` is the retention margin of
`lem:gaussian-query` for the Euler points (`hmargin` of `DirKLScheduleGuards`). -/
theorem dirKLPred_klScoreHyp {k : DirKLConsts} {kn kv : DirKLNodeConsts}
    (Num : DirKLGoodNum h S.d1 (S.Ec h) k kn kv) (hcfpos : 0 < k.cf)
    (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
    {L c : ℝ}
    (hmarg : ((Real.exp (3 * h) - 1) * S.Ec h / Real.sqrt (S.prec h) +
      Real.sqrt (S.prec h) * (Real.exp (3 * h) * S.Ec h + 385 * Real.sqrt (17 * S.d1))) ^ 2 ≤ c / L) :
    Tests.KLScoreHyp prior (Oracle.normalizedField score) (μ.restrict (dirKLPredStart S h prior score s)) s
      (Real.exp (3 * h)) (S.prec h) L c (Real.exp 1) (S.prec h * (16 * S.d1 / k.cf))
      ((Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h)) ^ 2) εsc S.J
      (fun z => z) (fun z => dirApproxV3Cache score s z)
      (fun j => Posterior.eulerMap prior s (Real.log (Tests.approxKLScale (Real.exp (3 * h)) S.J j))) := by
  have hA := measurableSet_dirKLPredStart S h prior score s hscore
  have hh0 : 0 ≤ h := (S.sched.hF_pos.trans_le hlo).le
  have hEc0 : 0 ≤ S.Ec h := S.Ec_nonneg h
  have hah : 0 < S.prec h := S.prec_pos h
  have h3 := S.three_h_le_log_two hlo hhi
  have hd1 := Num.hd1
  have hfield : Measurable (Function.uncurry (Oracle.normalizedField score)) := Oracle.measurable_normalizedField hscore
  -- the pointwise facts on `A`
  have hpt : ∀ z ∈ dirKLPredStart S h prior score s, ∀ j : Fin (S.J + 2),
      _ := fun z hz j =>
    klPreShift_norm_le prior s h (S.Ec h) S.d1 k.cf (S.prec h) S.J j (fun z => dirApproxV3Cache score s z) z hd1 hh0
      (hz.1.1) Num.h3 Num.h3e hz.2 hEc0 hcfpos Num.hcf hah
  have hbq : 0 ≤ Oracle.queryScale (S.prec h) * ((Real.exp (3 * h) - 1) * S.Ec h) / Real.sqrt (S.prec h) := by
    have := Oracle.queryScale_pos hah
    have hv : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
    positivity
  refine
    { small := fun j => ?_
      trace := fun j => ?_
      nom := fun j => ?_
      margin := fun j => ?_
      meas := fun j => ?_
      memLp := fun j => ?_
      err := fun j => ?_ }
  · refine ae_restrict_of_forall_mem hA fun z hz => ?_
    exact (pow_le_pow_left₀ (norm_nonneg _) (hpt z hz j).1 2).trans hmarg
  · refine ae_restrict_of_forall_mem hA fun z hz => ?_
    exact (hpt z hz j).2.1
  · obtain ⟨hτ0, hτh⟩ := klNode_log_mem hh0 S.J j
    have := dirApproxR0_eulerMap_domination prior s h S.X.Cstar (S.tol h) S.L2 S.d1 (S.scale hlo hhi) h3 hprior
      (dirKLPredStart S h prior score s) hA (fun z hz => hz.1) μ hmu
      (Real.log (Tests.approxKLScale (Real.exp (3 * h)) S.J j)) ⟨hτ0, hτh⟩
    exact this
  · refine ae_restrict_of_forall_mem hA fun z hz => ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt z hz j).2.2 2
  all_goals
    have hv : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
    have hw1 := Tests.one_le_approxKLScale hv S.J j
    have hwpos : 0 < Tests.approxKLScale (Real.exp (3 * h)) S.J j := by linarith
    have hbpos := Oracle.queryScale_pos hah
    have hmq : Tests.mixedTimeQueryScale (Tests.approxKLScale (Real.exp (3 * h)) S.J j)
        (Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j) =
        Tests.approxKLScale (Real.exp (3 * h)) S.J j * Oracle.queryScale (S.prec h) := by
      unfold Tests.mixedTimeQueryScale Tests.approxKLPrecision Oracle.queryScale
      rw [← Real.sqrt_sq hwpos.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      rw [Real.sqrt_sq hwpos.le]; ring
    have ht : s + Real.log (Tests.mixedTimeQueryScale (Tests.approxKLScale (Real.exp (3 * h)) S.J j)
        (Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j)) ≤ umax := by
      rw [hmq, Real.log_mul hwpos.ne' hbpos.ne']
      have := (klNode_log_mem hh0 S.J j).2
      linarith
    have hme : Measurable (Tests.klScoreError prior (Oracle.normalizedField score) s
        (Tests.approxKLScale (Real.exp (3 * h)) S.J j)
        (Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J j)) :=
      Tests.measurable_meanHistoryScoreError prior (Oracle.normalizedField score) hfield _
    have hint := ScoreErrorAssumption.integral_le hfield hass ht
  · exact hme
  · exact (memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable).mpr hint.1
  · exact hint.2

end Hyp

end SqrtDiffusion.Algorithm.DirectApprox
