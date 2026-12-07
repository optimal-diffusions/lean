import SqrtDiffusion.Complexity.V3Count.AuxFailures
import SqrtDiffusion.Complexity.V3Mmse.Euler
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxR0Node
import SqrtDiffusion.Algorithm.Execution.NominalMomentProbability

/-! # The probability of a virtual failure at one potential interval (`prop:virtual-failures`, the proof, l. 2075--2077)

`docs/implementation/V3-count.md`.  For a starting time `s` and a coarse step size `h`, a virtual failure at `Z_s = z` is
`¬ VirtualCerts S h prior s z cv`.  `virtual_failure_prob_le` bounds `q_s{z : ¬ VirtualCerts}` by the sum of

* (V1) `e^{-𝔏₁}` (`nominalMoment_source_bad_real_le`, `p = 𝔏₁`);
* (V2) the covariance tail `(1+hL')/(hL'²) Δ_h(s)` at the starting point and, through the domination of the Euler map on the set
  where (V1) and the starting covariance certificate hold (`dirApproxR0_eulerMap_domination`), `e (1+hL')/(hL'²) Δ_h(s+3h)`
  at the Euler look-ahead point;
* (V3) Markov's inequality at the threshold `c_v/𝔏₂` for `E KL(ν_{s,z} ‖ ν_{s+3h,Z^E})`
  (`euler_posterior_kl_le_intrinsic`, `τ = 3h`), with `Δ_{3h}(s) ≤ Δ_h(s) + Δ_h(s+h) + Δ_h(s+2h)`
  (`mmseDecrement_three_le`, the telescoping identity replacing the three residue classes);
* (V4) `lem:auxiliary-failures` for each of the `2J³` auxiliary points (`auxiliary_failures`), the first row with a failure being
  the row `k` of the set `Γ_k` (`not_virtualCerts_subset`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal

namespace SqrtDiffusion.Complexity.V3Count

open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Complexity.V3Mmse

section Telescoping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Δ_{3h}(s) = Δ_h(s) + e^{-2h} Δ_h(s+h) + e^{-4h} Δ_h(s+2h)`. -/
theorem mmseDecrement_three (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (h s : ℝ) :
    mmseDecrement μ (3 * h) s = mmseDecrement μ h s + Real.exp (-2 * h) * mmseDecrement μ h (s + h) +
      Real.exp (-4 * h) * mmseDecrement μ h (s + 2 * h) := by
  have e1 : s + h + h = s + 2 * h := by ring
  have e2 : s + 2 * h + h = s + 3 * h := by ring
  have a1 : Real.exp (-2 * (3 * h)) = Real.exp (-4 * h) * Real.exp (-2 * h) := by
    rw [← Real.exp_add]; ring_nf
  have a2 : Real.exp (-4 * h) = Real.exp (-2 * h) * Real.exp (-2 * h) := by
    rw [← Real.exp_add]; ring_nf
  simp only [mmseDecrement, e1, e2]
  rw [a1, a2]
  ring

theorem mmseDecrement_three_le (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] {h : ℝ} (hh : 0 < h)
    (s : ℝ) :
    mmseDecrement μ (3 * h) s ≤ mmseDecrement μ h s + mmseDecrement μ h (s + h) +
      mmseDecrement μ h (s + 2 * h) := by
  rw [mmseDecrement_three]
  have h0 := mmseDecrement_nonneg μ s hh
  have h1 := mmseDecrement_nonneg μ (s + h) hh
  have h2 := mmseDecrement_nonneg μ (s + 2 * h) hh
  have e1 : Real.exp (-2 * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e2 : Real.exp (-4 * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have p1 : 0 ≤ Real.exp (-2 * h) := (Real.exp_pos _).le
  have p2 : 0 ≤ Real.exp (-4 * h) := (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_right e1 h1, mul_le_mul_of_nonneg_right e2 h2]

end Telescoping


section Prob

variable {S : DirApproxSchedData}
variable {prior : Measure (EuclideanSpace ℝ (Fin S.data.d))} [IsProbabilityMeasure prior]

/-- The potential-point formula of (V4) as a function of the starting point and the auxiliary index. -/
abbrev secondMomentFrob (S : DirApproxSchedData) (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
    [IsProbabilityMeasure prior] (h s : ℝ) (z : EuclideanSpace ℝ (Fin S.data.d))
    (p : Fin S.J × Posterior.HullIndex S.J) : ℝ :=
  Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
    (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z p)))

/-- A virtual failure is a failure of (V1), of the starting covariance certificate, of the covariance certificate at the Euler
look-ahead point (given the first two), of (V3), or of (V4) at an auxiliary point of the first row with a failure. -/
theorem not_virtualCerts_subset (h cv s : ℝ) :
    {z | ¬ VirtualCerts S h prior s z cv} ⊆
      {z | ¬ PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)} ∪
      {z | cv * S.tol h < Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))} ∪
      {z | (PosteriorExpMoment prior s z (1 / 32) (16 * S.d1) ∧
          Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ cv * S.tol h) ∧
        cv * S.tol h < Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
          (coarseTrajectoryEuler prior s h z)))} ∪
      {z | ¬ klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
          ENNReal.ofReal (cv / S.L2)} ∪
      ⋃ p : Fin S.J × Posterior.HullIndex S.J, {z | z ∈ virtualGamma S prior h cv s p.1.val ∧
        cv * S.tol h < secondMomentFrob S prior h s z p} := by
  intro z hz
  by_contra hcon
  apply hz
  simp only [mem_union, not_or] at hcon
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hcon
  have hV1 : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1) := by
    by_contra hc; exact h1 hc
  have hV2s : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ cv * S.tol h := by
    by_contra hc; exact h2 (lt_of_not_ge hc)
  have hV2e : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
      (coarseTrajectoryEuler prior s h z))) ≤ cv * S.tol h := by
    by_contra hc; exact h3 ⟨⟨hV1, hV2s⟩, lt_of_not_ge hc⟩
  have hV3 : klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
        ENNReal.ofReal (cv / S.L2) := by
    by_contra hc; exact h4 hc
  have hall : ∀ n : ℕ, ∀ (k : Fin S.J), k.val = n → ∀ a : Posterior.HullIndex S.J,
      secondMomentFrob S prior h s z (k, a) ≤ cv * S.tol h := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk a
      by_contra hc
      exact h5 (mem_iUnion.2 ⟨(k, a), ⟨hV1, hV2s, hV2e, hV3,
        fun k' a' hk' => ih k'.val (hk ▸ hk') k' rfl a'⟩, lt_of_not_ge hc⟩)
  exact ⟨hV1, hV2s, hV2e, hV3, fun k a => hall k.val k rfl a⟩


/-- The covariance tail coefficient `(1 + hL)/(h L²)` of `eq:mmse-finite-increment`. -/
abbrev covTailCoef (h L : ℝ) : ℝ := (1 + h * L) / (h * L ^ 2)

/-- The coefficient of `Δ_h(u)` in `eq:auxiliary-failure` (`auxiliary_failures`). -/
abbrev auxCoef (S : DirApproxSchedData) (h cv : ℝ) : ℝ :=
  Real.exp (3 / 2) * covTailCoef h (cv * S.tol h / 2) +
    Real.exp (3 / 2) * (4 * auxDelta S h / Real.sqrt (cv * S.tol h))

/-- **The probability of a virtual failure at one potential interval** (proof of `prop:virtual-failures`, pointwise in `(s,h)`):
the sum of the (V1) term `e^{-𝔏₁}`, the (V2) terms at the starting point and the Euler look-ahead point, the (V3) term and the
`2J³` terms of (V4). -/
theorem virtual_failure_prob_le (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞) {h : ℝ} (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) {cv : ℝ} (hcv0 : 0 < cv) (hcv1 : cv ≤ 1 / 32000) {s : ℝ}
    (hs : s ≤ -Real.log S.data.delta / 2)
    (hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar)
    (hδ : auxDelta S h ≤ h * Real.sqrt (cv * S.tol h) / 4) :
    (Channel.outputLaw prior s).real {z | ¬ VirtualCerts S h prior s z cv} ≤
      Real.exp (-S.L1) +
      covTailCoef h (cv * S.tol h) * mmseDecrement prior h s +
      Real.exp 1 * covTailCoef h (cv * S.tol h) * mmseDecrement prior h (s + 3 * h) +
      S.L2 / cv * (2560 * (3 * h) ^ 2 * S.data.dstar + 3 * (3 * h) *
        (mmseDecrement prior h s + mmseDecrement prior h (s + h) + mmseDecrement prior h (s + 2 * h))) +
      (2 * (S.J : ℝ) ^ 3) * auxCoef S h cv * mmseDecrement prior h (s + 3 * h) := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hL2 := S.L2_pos
  have hLpos := S.tol_pos h
  have hp : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have h3 := S.three_h_le_log_two hlo hhi
  set ν := Channel.outputLaw prior s with hν
  set L := S.tol h with hL
  have hdelta := S.data.delta_pos
  have hdstar : 0 ≤ S.data.dstar := (zero_le_one).trans S.data.one_le_dstar
  -- (V1)
  have hb1 : ν.real {z | ¬ PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)} ≤ Real.exp (-S.L1) := by
    have := nominalMoment_source_bad_real_le prior hdelta hs hd (p := S.L1) (by
      have := S.one_lt_L1; linarith)
    exact this
  -- (V2) at the starting point
  have hb2 : ν.real {z | cv * L < Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))} ≤
      covTailCoef h (cv * L) * mmseDecrement prior h s :=
    (mmse_increment prior s hh).2.2 (cv * L) (by positivity)
  -- (V2) at the Euler look-ahead point
  set G1 : Set (EuclideanSpace ℝ (Fin S.data.d)) := {z | PosteriorExpMoment prior s z (1 / 32) (16 * S.d1) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ cv * L} with hG1
  have hG1m : MeasurableSet G1 := by
    have hz : Measurable (id : EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) := measurable_id
    exact (measurableSet_posteriorExpMoment_general prior s (1 / 32) _ hz).inter
      (measurableSet_le (RetainedComparison.approxAsm_measurable_covFrob prior s hz) measurable_const)
  have hdomE := dirApproxR0_eulerMap_domination prior s h S.X.Cstar L S.L2 S.d1 (S.scale hlo hhi) h3 hprior G1 hG1m
    (fun x hx => ⟨hx.1, hx.2.trans (by nlinarith)⟩) ν le_rfl (3 * h) ⟨by positivity, le_rfl⟩
  set B' : Set (EuclideanSpace ℝ (Fin S.data.d)) := {x | cv * L < Real.sqrt (frobeniusSq
    (channelCovMat prior (s + 3 * h) x))} with hB'
  have hB'm : MeasurableSet B' :=
    measurableSet_lt measurable_const (RetainedComparison.approxAsm_measurable_covFrob prior (s + 3 * h)
      measurable_id)
  have hEm : Measurable (eulerMap prior s (3 * h)) := measurable_eulerMap prior hp s (3 * h)
  have hb3 : ν.real {z | (PosteriorExpMoment prior s z (1 / 32) (16 * S.d1) ∧
          Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ cv * L) ∧
        cv * L < Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
          (coarseTrajectoryEuler prior s h z)))} ≤
      Real.exp 1 * covTailCoef h (cv * L) * mmseDecrement prior h (s + 3 * h) := by
    have e : {z | (PosteriorExpMoment prior s z (1 / 32) (16 * S.d1) ∧
          Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ cv * L) ∧
        cv * L < Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
          (coarseTrajectoryEuler prior s h z)))} = eulerMap prior s (3 * h) ⁻¹' B' ∩ G1 := by
      ext z
      simp only [hB', hG1, mem_ofPred_eq, mem_inter_iff, mem_preimage, coarseTrajectoryEuler_eq_eulerMap]
      rw [and_comm]; rfl
    have h1 : ν ({z | (PosteriorExpMoment prior s z (1 / 32) (16 * S.d1) ∧
          Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ cv * L) ∧
        cv * L < Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
          (coarseTrajectoryEuler prior s h z)))}) ≤ ENNReal.ofReal (Real.exp 1) *
        (Channel.outputLaw prior (s + 3 * h)) B' := by
      rw [e, ← Measure.restrict_apply' hG1m, ← Measure.map_apply hEm hB'm]
      refine (hdomE B').trans ?_
      rw [Measure.smul_apply, smul_eq_mul]
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ B')) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
    have h3' := (mmse_increment prior (s + 3 * h) hh).2.2 (cv * L) (by positivity)
    calc _ ≤ _ := h2
      _ ≤ Real.exp 1 * (covTailCoef h (cv * L) * mmseDecrement prior h (s + 3 * h)) :=
          mul_le_mul_of_nonneg_left h3' (Real.exp_pos _).le
      _ = _ := by ring
  -- (V3)
  have hη : 0 < cv / S.L2 := by positivity
  have hb4 : ν.real {z | ¬ klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
          ENNReal.ofReal (cv / S.L2)} ≤
      S.L2 / cv * (2560 * (3 * h) ^ 2 * S.data.dstar + 3 * (3 * h) *
        (mmseDecrement prior h s + mmseDecrement prior h (s + h) + mmseDecrement prior h (s + 2 * h))) := by
    have hτ : 0 < 3 * h := by positivity
    have hτ1 : 3 * h ≤ 1 := h3.trans (by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith)
    have hint := euler_posterior_kl_le_intrinsic prior hp hτ hτ1 hdelta hs hd
    have hD3 := mmseDecrement_three_le prior hh s
    have hsub : {z | ¬ klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
          ENNReal.ofReal (cv / S.L2)} ⊆ {z | cv / S.L2 ≤ eulerPosteriorKL prior s (3 * h) z} := by
      intro z hz
      simp only [mem_ofPred_eq, not_le] at hz ⊢
      rw [coarseTrajectoryEuler_eq_eulerMap] at hz
      have hne := klDiv_posterior_pair_ne_top prior s (s + 3 * h) z (eulerMap prior s (3 * h) z)
      exact ((ENNReal.ofReal_lt_iff_lt_toReal hη.le hne).mp hz).le
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := ν)
      (Filter.Eventually.of_forall (eulerPosteriorKL_nonneg prior s (3 * h)))
      (integrable_eulerPosteriorKL_univ prior hp s (3 * h) hτ) (cv / S.L2)
    have h1 : cv / S.L2 * ν.real {z | cv / S.L2 ≤ eulerPosteriorKL prior s (3 * h) z} ≤
        2560 * (3 * h) ^ 2 * S.data.dstar + 3 * (3 * h) *
          (mmseDecrement prior h s + mmseDecrement prior h (s + h) + mmseDecrement prior h (s + 2 * h)) := by
      refine hmark.trans (hint.trans ?_)
      have : 3 * (3 * h) * mmseDecrement prior (3 * h) s ≤ 3 * (3 * h) * (mmseDecrement prior h s +
          mmseDecrement prior h (s + h) + mmseDecrement prior h (s + 2 * h)) :=
        mul_le_mul_of_nonneg_left hD3 (by positivity)
      linarith
    have h2 := measureReal_mono (μ := ν) hsub (measure_ne_top _ _)
    have h3' : ν.real {z | cv / S.L2 ≤ eulerPosteriorKL prior s (3 * h) z} ≤
        (2560 * (3 * h) ^ 2 * S.data.dstar + 3 * (3 * h) *
          (mmseDecrement prior h s + mmseDecrement prior h (s + h) + mmseDecrement prior h (s + 2 * h))) /
          (cv / S.L2) := by
      rw [le_div_iff₀ hη, mul_comm]; exact h1
    refine h2.trans (h3'.trans (le_of_eq ?_))
    field_simp
  -- (V4)
  have hb5 : ν.real (⋃ p : Fin S.J × Posterior.HullIndex S.J, {z | z ∈ virtualGamma S prior h cv s p.1.val ∧
        cv * L < secondMomentFrob S prior h s z p}) ≤
      (2 * (S.J : ℝ) ^ 3) * auxCoef S h cv * mmseDecrement prior h (s + 3 * h) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hterm : ∀ p : Fin S.J × Posterior.HullIndex S.J, ν.real {z | z ∈ virtualGamma S prior h cv s p.1.val ∧
        cv * L < secondMomentFrob S prior h s z p} ≤ auxCoef S h cv * mmseDecrement prior h (s + 3 * h) :=
      fun p => auxiliary_failures hprior hlo hhi hcv0 hcv1 s p.1 p.2 hδ
    refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    simp only [Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    nlinarith [le_refl (auxCoef S h cv * mmseDecrement prior h (s + 3 * h))]
  -- assemble
  refine (measureReal_mono (not_virtualCerts_subset h cv s) (measure_ne_top _ _)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hb1 hb2)) hb3)) hb4)) hb5).trans (le_of_eq ?_)
  ring

end Prob

end SqrtDiffusion.Complexity.V3Count
