import SqrtDiffusion.Algorithm.V3CorrectorRemainingDrift
import SqrtDiffusion.Algorithm.V3CorrectorRemainingDriftMain
import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedGuideEquation
import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedDrift

/-!
# `prop:remaining-drift` for the retarded v3 corrector (the program of the sampler/tilt chain)

The v3 corrector of `Algorithm.Execution.CorrectorV3` (`driftProgram`, `retardedGuide`, the actual
`auxiliaryTilt`, and the one-coin sampler bounds) uses the *retarded* guiding mean
`m̂^G_{s+τ} = e^{ητ} Ż^P(s + (1-η)τ)` and the guide `retardedGuide` solving
`Ż^G + ηZ^G = (1+η) m̂^G`, whereas Section 3.2 of the manuscript source uses `Z^G = Z^P - (1-e^{-ητ}) r̂`
(`Execution.correctorGuide`, treated in `V3CorrectorRemainingDriftMain`).  For the retarded guide the
remaining drift along the Gaussian reference is *exactly*

`(1+η)[ e^{-ητ} m_{s+τ}(x^q) - Ż^P(u_τ^-) ]`,  `x^q = (Z^P(u_τ^-) + aβ_τ + √a G)/b`,

so that the term `ηJ²Ω` of Step 5 does not occur: only the residual at `u_τ^-` and the Gaussian tilt
remain.  The anchor `β_τ = a⁻¹(b·Z^G(s+τ) - Z^P(u_τ^-))` satisfies
`β_τ - e^{(1-η)τ} m̂_s^cache = a⁻¹ ∫_0^τ [(1+η)e^{2ηv} - (1-η)] Ḟ(s+(1-η)v) dv`, hence
`‖β_τ - e^{(1-η)τ} m̂_s^cache‖ ≤ 3Ω`.
-/

set_option maxHeartbeats 1600000
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set Predictor
open SqrtDiffusion.Algorithm.Execution

universe u
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)

/-- The retarded mean of the coarse stored curve: `e^{ητ}(e^{(1-η)τ} m + Ḟ(s+(1-η)τ))`. -/
theorem retardedMean_coarse (m : EuclideanSpace ℝ ι) (stored : CoarseStored J ι) (τ : ℝ) :
    retardedMean hJ s h eta m (.inr stored) τ =
      Real.exp (eta * τ) • (Real.exp ((1 - eta) * τ) • m +
        coarseCorrectionDerivative hJ s h stored (s + (1 - eta) * τ)) := by
  simp only [retardedMean, correctorStoredDerivative, Sum.elim_inr,
    coarseStoredDerivative_eq_euler_add, add_sub_cancel_left]

theorem intervalIntegrable_coarseCorrectionDerivative (m : EuclideanSpace ℝ ι)
    (stored : CoarseStored J ι) (a b : ℝ) :
    IntervalIntegrable (fun v => coarseCorrectionDerivative hJ s h stored (s + v)) volume a b := by
  have hloc := locallyIntegrable_correctorStoredDerivative_comp hJ s h m (.inr stored)
    (q := fun v => s + v) (continuous_const.add continuous_id)
  have hE : Continuous (fun v : ℝ => Real.exp (s + v - s) • m) := by fun_prop
  have hdiff := hloc.sub hE.locallyIntegrable
  have : (fun v => coarseCorrectionDerivative hJ s h stored (s + v)) =
      fun v => correctorStoredDerivative hJ s h m (.inr stored) (s + v) - Real.exp (s + v - s) • m := by
    funext v
    simp only [correctorStoredDerivative, Sum.elim_inr, coarseStoredDerivative_eq_euler_add,
      add_sub_cancel_left]
  rw [this]
  exact (intervalIntegrable_iff').mpr (hdiff.integrableOn_isCompact isCompact_uIcc)


theorem intervalIntegrable_coarseCorrectionDerivative_id (m : EuclideanSpace ℝ ι)
    (stored : CoarseStored J ι) (a b : ℝ) :
    IntervalIntegrable (fun u => coarseCorrectionDerivative hJ s h stored u) volume a b := by
  have h0 := intervalIntegrable_coarseCorrectionDerivative hJ s h m stored (a - s) (b - s)
  have := h0.comp_add_left (-s)
  simpa using this

variable {h}

/-- FTC for the Picard correction: `F(s+t) = ∫_0^t Ḟ(s+w) dw` for `0 ≤ t ≤ h`. -/
theorem coarseCorrection_eq_integral (hh : 0 < h) (z m : EuclideanSpace ℝ ι)
    (stored : CoarseStored J ι) {t : ℝ} (ht0 : 0 ≤ t) (hth : t ≤ h) :
    coarseCorrection hJ s h z m stored (s + t) =
      ∫ w in (0 : ℝ)..t, coarseCorrectionDerivative hJ s h stored (s + w) := by
  have hF := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (a := s) (b := s + t)
    (f := coarseCorrection hJ s h z m stored) (f' := coarseCorrectionDerivative hJ s h stored)
    (by linarith) (continuous_coarseCorrection hJ s z m stored).continuousOn
    (fun x hx => (hasDerivWithinAt_Ici_coarseCorrection hJ s hh z m stored
      ⟨hx.1.le, by linarith [hx.2]⟩).mono Ioi_subset_Ici_self)
    (intervalIntegrable_coarseCorrectionDerivative_id hJ s h m stored s (s + t))
  rw [coarseCorrection_self hJ s hh, sub_zero] at hF
  rw [← hF]
  simp

/-- The lagged Picard correction as an integral over the stretched time: `F(s+λτ) = λ ∫_0^τ Ḟ(s+λv) dv`. -/
theorem coarseCorrection_lag_eq_integral (hh : 0 < h) (z m : EuclideanSpace ℝ ι)
    (stored : CoarseStored J ι) {c τ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hτ0 : 0 ≤ τ) (hτh : τ ≤ h) :
    coarseCorrection hJ s h z m stored (s + c * τ) =
      c • ∫ v in (0 : ℝ)..τ, coarseCorrectionDerivative hJ s h stored (s + c * v) := by
  have e := coarseCorrection_eq_integral hJ s hh z m stored (t := c * τ) (by positivity)
    (by nlinarith)
  rw [e]
  simp


theorem integral_exp_mul_zero_to (c τ : ℝ) (hc : c ≠ 0) :
    ∫ v in (0 : ℝ)..τ, Real.exp (c * v) = (Real.exp (c * τ) - 1) / c := by
  have hd : ∀ v ∈ uIcc (0 : ℝ) τ, HasDerivAt (fun v => Real.exp (c * v) / c) (Real.exp (c * v)) v := by
    intro v _
    have := ((hasDerivAt_id v).const_mul c).exp.div_const c
    simpa [hc] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp [sub_div]

/-- The retarded guide of the coarse stored curve: Euler part plus the Picard correction convolved with
`e^{2ηv}`. -/
theorem retardedGuide_coarse (hη : 0 < eta) (hη1 : eta ≠ 1) (z m : EuclideanSpace ℝ ι)
    (stored : CoarseStored J ι) (τ : ℝ) :
    retardedGuide hJ s h eta z m (.inr stored) τ =
      Real.exp (-eta * τ) • (z + (Real.exp ((1 + eta) * τ) - 1) • m +
        (1 + eta) • ∫ v in (0 : ℝ)..τ, Real.exp (2 * eta * v) •
          coarseCorrectionDerivative hJ s h stored (s + (1 - eta) * v)) := by
  have hc : (1 + eta) ≠ 0 := by positivity
  have hlam : (1 - eta) ≠ 0 := sub_ne_zero.mpr (Ne.symm hη1)
  rw [retardedGuide_integratingFactor]
  have hpt : ∀ v : ℝ, Real.exp (eta * v) • retardedMean hJ s h eta m (.inr stored) v =
      Real.exp ((1 + eta) * v) • m + Real.exp (2 * eta * v) •
        coarseCorrectionDerivative hJ s h stored (s + (1 - eta) * v) := by
    intro v
    rw [retardedMean_coarse]
    simp only [smul_add, smul_smul, ← Real.exp_add]
    congr 3 <;> ring
  have hFd : IntervalIntegrable (fun v => coarseCorrectionDerivative hJ s h stored
      (s + (1 - eta) * v)) volume 0 τ := by
    have h0 := (intervalIntegrable_coarseCorrectionDerivative hJ s h m stored
      ((1 - eta) * 0) ((1 - eta) * τ)).comp_mul_left (c := 1 - eta)
    simpa [mul_div_cancel_left₀ _ hlam] using h0
  have hi1 : IntervalIntegrable (fun v : ℝ => Real.exp ((1 + eta) * v) • m) volume 0 τ :=
    (by fun_prop : Continuous (fun v : ℝ => Real.exp ((1 + eta) * v) • m)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun v : ℝ => Real.exp (2 * eta * v) •
      coarseCorrectionDerivative hJ s h stored (s + (1 - eta) * v)) volume 0 τ :=
    hFd.continuousOn_smul (by fun_prop)
  simp only [hpt]
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul_const,
    integral_exp_mul_zero_to _ _ hc]
  congr 1
  simp only [smul_add, smul_smul]
  rw [mul_div_cancel₀ _ hc]
  abel


variable (h)

/-- The unclipped normalized remaining drift `(1+η)[m_{s+τ}(x) - m̂^G_{s+τ}]` of the corrector
along the *unlagged* guiding trajectory `correctorGuide` (`eq:guiding-trajectory`): the vector
clipped by `driftReply`, before the damping factor `e^{-ητ}`. -/
def retardedRemainingDrift (prior : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure prior]
    (z m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (1 + eta) • (Channel.posteriorMean prior (correctorQueryTime s eta σ)
    (queryPoint hJ s h eta z m stored σ x) -
    correctorGuidingMean hJ s h eta z m stored (correctorQueryTime s eta σ))

/-- The physical remaining drift is the normalized one with the damping factor undone. -/
theorem retardedRemainingDrift_eq_smul (prior : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure prior] (z m : EuclideanSpace ℝ ι) (stored : CorrectorStored J ι)
    (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    retardedRemainingDrift hJ s h eta prior z m stored σ x =
      Real.exp (eta * correctorInverseClock eta σ) •
        correctorUnclippedDrift hJ s h eta z m stored prior σ x := by
  unfold retardedRemainingDrift correctorUnclippedDrift
  rw [smul_smul, ← Real.exp_add,
    show eta * correctorInverseClock eta σ + -eta * correctorInverseClock eta σ = 0 from by ring,
    Real.exp_zero, one_smul]
  rfl

section Coarse

variable {h}

/-- The radius constant for the retarded corrector: `R² ≥ C_R(κ)(K₀ + ε²)` implies both
`8C(K₀+(Ω₀+ε)²)/c ≤ R²` and `(3+C)Ω₀ + A₁ ≤ R`. -/
def retardedRadiusConst (κ : ℝ) : ℝ :=
  max (8 * Posterior.forwardMomentsConst κ * (1 + 2 * (remainingDriftOmegaConst κ + 1) ^ 2) /
      Posterior.forwardMomentsExp κ)
    (2 * ((3 + Posterior.forwardMomentsConst κ) * remainingDriftOmegaConst κ + 3 +
      Posterior.forwardMomentsConst κ) ^ 2)

theorem retarded_radius {κ K0 ε R : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hε : 0 ≤ ε) (hR : 1 ≤ R)
    (hrad : retardedRadiusConst κ * (K0 + ε ^ 2) ≤ R ^ 2) :
    8 * (Posterior.forwardMomentsConst κ * (K0 + (picardOmega κ K0 ε + ε) ^ 2)) /
        Posterior.forwardMomentsExp κ ≤ R ^ 2 ∧
      (3 + Posterior.forwardMomentsConst κ) * picardOmega κ K0 ε + picardA1 κ K0 ε ≤ R := by
  set C := Posterior.forwardMomentsConst κ with hC
  set c := Posterior.forwardMomentsExp κ with hc
  set A := remainingDriftOmegaConst κ with hA
  have hC0 : 0 < C := Posterior.forwardMomentsConst_pos κ
  have hc0 : 0 < c := Posterior.forwardMomentsExp_pos hκ
  have hA0 : 0 ≤ A := by
    have := (Real.exp_pos C).le
    rw [hA, remainingDriftOmegaConst]; positivity
  have hs := Real.sqrt_nonneg K0
  have hsq := Real.sq_sqrt hK0
  have hΩ := picardOmega_le_const (κ := κ) (K0 := K0) (ε := ε)
  have hΩ0 := picardOmega_nonneg (κ := κ) (K0 := K0) hε
  have hxy : (Real.sqrt K0 + ε) ^ 2 ≤ 2 * (K0 + ε ^ 2) := by nlinarith [sq_nonneg (Real.sqrt K0 - ε)]
  have hmax1 : 8 * C * (1 + 2 * (A + 1) ^ 2) / c ≤ retardedRadiusConst κ := le_max_left _ _
  have hmax2 : 2 * ((3 + C) * A + 3 + C) ^ 2 ≤ retardedRadiusConst κ := le_max_right _ _
  have hK : 0 ≤ K0 + ε ^ 2 := by positivity
  constructor
  · rw [div_le_iff₀ hc0]
    have h1 : picardOmega κ K0 ε + ε ≤ (A + 1) * (Real.sqrt K0 + ε) := by nlinarith
    have h2 : (picardOmega κ K0 ε + ε) ^ 2 ≤ (A + 1) ^ 2 * (2 * (K0 + ε ^ 2)) := by
      calc _ ≤ ((A + 1) * (Real.sqrt K0 + ε)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (A + 1) ^ 2 * (Real.sqrt K0 + ε) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hxy (by positivity)
    have h3 : K0 + (picardOmega κ K0 ε + ε) ^ 2 ≤ (1 + 2 * (A + 1) ^ 2) * (K0 + ε ^ 2) := by
      nlinarith [sq_nonneg ε]
    have h4 : 8 * C * (1 + 2 * (A + 1) ^ 2) / c * (K0 + ε ^ 2) ≤ R ^ 2 :=
      (mul_le_mul_of_nonneg_right hmax1 hK).trans hrad
    calc 8 * (C * (K0 + (picardOmega κ K0 ε + ε) ^ 2)) =
        8 * C * (K0 + (picardOmega κ K0 ε + ε) ^ 2) := by ring
      _ ≤ 8 * C * ((1 + 2 * (A + 1) ^ 2) * (K0 + ε ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 8 * C * (1 + 2 * (A + 1) ^ 2) / c * (K0 + ε ^ 2) * c := by field_simp
      _ ≤ R ^ 2 * c := mul_le_mul_of_nonneg_right h4 hc0.le
  · have h1 : (3 + C) * picardOmega κ K0 ε + picardA1 κ K0 ε ≤
        ((3 + C) * A + 3 + C) * (Real.sqrt K0 + ε) := by
      have : picardA1 κ K0 ε ≤ (3 + C) * (Real.sqrt K0 + ε) := by
        unfold picardA1; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hΩ (by positivity : (0 : ℝ) ≤ 3 + C)]
    refine h1.trans ?_
    have hB : 0 ≤ ((3 + C) * A + 3 + C) * (Real.sqrt K0 + ε) := by positivity
    have : (((3 + C) * A + 3 + C) * (Real.sqrt K0 + ε)) ^ 2 ≤ R ^ 2 := by
      calc _ = ((3 + C) * A + 3 + C) ^ 2 * (Real.sqrt K0 + ε) ^ 2 := by ring
        _ ≤ ((3 + C) * A + 3 + C) ^ 2 * (2 * (K0 + ε ^ 2)) :=
            mul_le_mul_of_nonneg_left hxy (by positivity)
        _ = 2 * ((3 + C) * A + 3 + C) ^ 2 * (K0 + ε ^ 2) := by ring
        _ ≤ retardedRadiusConst κ * (K0 + ε ^ 2) := mul_le_mul_of_nonneg_right hmax2 hK
        _ ≤ R ^ 2 := hrad
    exact le_of_sq_le_sq this (by linarith)



/-- `remainingDriftRadiusConst ≤ retardedRadiusConst`: the anchor requirement of the unlagged
guide is the weaker of the two. -/
theorem remainingDriftRadiusConst_le (κ : ℝ) :
    remainingDriftRadiusConst κ ≤ retardedRadiusConst κ := by
  set C := Posterior.forwardMomentsConst κ with hC
  set A := remainingDriftOmegaConst κ with hA
  have hC0 : 0 < C := Posterior.forwardMomentsConst_pos κ
  have hA0 : 0 ≤ A := by
    have := (Real.exp_pos C).le
    rw [hA, remainingDriftOmegaConst]; positivity
  unfold remainingDriftRadiusConst retardedRadiusConst
  refine max_le_max le_rfl ?_
  have h1 : (0 : ℝ) ≤ (1 + C) * A + 3 + C := by positivity
  have h2 : (1 + C) * A + 3 + C ≤ (3 + C) * A + 3 + C := by nlinarith
  nlinarith

/-- `e^{1/2} ≤ 17/10`. -/
theorem exp_half_le : Real.exp (1 / 2 : ℝ) ≤ 17 / 10 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := (Real.exp_pos (1 / 2 : ℝ)).le
  nlinarith

open ProbabilityTheory in
/-- **`prop:remaining-drift` for the corrector along the unlagged guiding trajectory, final
form.**  For `0 < τ ≤ h` the physical remaining drift `(1+η)[m_{s+τ}(Z̃^G) - m̂^G_{s+τ}]` at the
Gaussian reference query is in `L^p(γ_d)` with norm at most
`384(1+1/c)(ε + √(ηhp) L) + C_rd(κ) η J² W`, where `W` dominates the Picard correction through
`Ω ≤ remainingDriftOmegaConst κ · W` (take `W = √K₀+ε` on a coarse interval by Step 1, and
`Ω = W = 0` on a boundary interval, where `F ≡ 0`).  The second summand is the lag term
`η J² Ω` of the unlagged guide; the first is the bound the retarded construction already had. -/
theorem retardedRemainingDrift_lp_bound_doc (hJ : 2 ≤ J) (s h eta : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hη0 : 0 < eta) (hη1 : eta ≤ 1 / 2) (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (z m : EuclideanSpace ℝ ι) (stored : CoarseStored J ι)
    {κ K0 ε Ω W L R p : ℝ} (hκ : 0 < κ) (hK0 : 1 ≤ K0) (hε : 0 ≤ ε) (hp : 8 ≤ p) (hL : 1 ≤ L)
    (hR : 1 ≤ R) (hhτ : h ≤ Posterior.forwardMomentsTauStar κ)
    (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε)
    (hres : PicardResidual hJ s h prior z m stored ε)
    (hΩsel : ∀ u ∈ Icc s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ Ω)
    (hΩpanel : ∀ values, stored = some values → ∀ i : Fin J, ∀ y ∈ directCoarsePanel J s h i,
      ‖picardPiece hJ s h values i y‖ ≤ Ω)
    (hW : 0 ≤ W) (hΩW : Ω ≤ remainingDriftOmegaConst κ * W)
    (hcov : ∀ u ∈ Icc s (s + h), Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior u (coarseStoredEval hJ s h z m stored u))) ≤ L)
    (hR2 : 8 * (Posterior.forwardMomentsConst κ * (K0 + (Ω + ε) ^ 2)) /
      Posterior.forwardMomentsExp κ ≤ R ^ 2)
    (hRa : (1 + Posterior.forwardMomentsConst κ) * Ω + picardA1 κ K0 ε ≤ R)
    (hprec : eta * h * p * R ^ 2 ≤ 1 / 16) {τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) :
    MemLp (fun g => retardedRemainingDrift hJ s h eta prior z m (.inr stored)
      (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g))
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (fun g => retardedRemainingDrift hJ s h eta prior z m (.inr stored)
      (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g))
      (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (384 * (1 + 1 / Posterior.forwardMomentsExp κ) *
          (ε + Real.sqrt (eta * h * p) * L) +
        remainingDriftConst κ * eta * (J : ℝ) ^ 2 * W) := by
  obtain ⟨hmem, hnorm⟩ := remainingDrift_lp_bound hJ s h eta hh hh1 hη0 hη1 prior z m stored hκ hK0
    hε hp hL hR hhτ hm hcache hres hΩsel hΩpanel hcov hR2 hRa hprec hτ hτh
  have heq : (fun g => retardedRemainingDrift hJ s h eta prior z m (.inr stored)
      (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g)) =
      Real.exp (eta * τ) • (fun g => correctorUnclippedDrift hJ s h eta z m (.inr stored) prior
        (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g)) := by
    funext g
    rw [retardedRemainingDrift_eq_smul hJ s h eta prior z m (.inr stored),
      correctorInverseClock_clock hη0]
    rfl
  rw [heq]
  refine ⟨hmem.const_smul _, ?_⟩
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.exp_pos _).le]
  set c := Posterior.forwardMomentsExp κ with hcdef
  set A := remainingDriftOmegaConst κ with hAdef
  set X := Real.sqrt (eta * h * p) with hXdef
  set S := Real.sqrt (correctorReferencePrecision eta τ * p) with hSdef
  set P := 1 + 1 / c with hPdef
  have hc0 : 0 < c := Posterior.forwardMomentsExp_pos hκ
  have hP : (1 : ℝ) ≤ P := by rw [hPdef]; have : 0 < 1 / c := by positivity
                              linarith
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have hA0 : 0 ≤ A := by
    have := (Real.exp_pos (Posterior.forwardMomentsConst κ)).le
    have := (Posterior.forwardMomentsConst_pos κ).le
    rw [hAdef, remainingDriftOmegaConst]; positivity
  have hΩ0 : 0 ≤ Ω := (norm_nonneg _).trans (hΩsel s ⟨le_rfl, by linarith⟩)
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hX0 : (0 : ℝ) ≤ X := Real.sqrt_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Real.sqrt_nonneg _
  have hτ1 : τ ≤ 1 := hτh.trans hh1
  have hap : correctorReferencePrecision eta τ * p ≤ (2 * X) ^ 2 := by
    have h2 : 2 * eta * τ ≤ 1 := by nlinarith
    have ha := correctorReferencePrecision_le_v3 hη0 hτ.le h2
    rw [mul_pow, hXdef, Real.sq_sqrt (by positivity)]
    have h3 : 4 * eta * τ ≤ 4 * eta * h := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (ha.trans h3) (by linarith : (0 : ℝ) ≤ p)]
  have hS : S ≤ 2 * X := Real.sqrt_le_iff.mpr ⟨by positivity, hap⟩
  have hE : Real.exp (eta * τ) ≤ 17 / 10 :=
    (Real.exp_le_exp.mpr (by nlinarith : eta * τ ≤ 1 / 2)).trans exp_half_le
  have hE0 : (0 : ℝ) < Real.exp (eta * τ) := Real.exp_pos _
  have hEη : Real.exp (eta * τ) * (1 + eta) ≤ 51 / 20 := by nlinarith
  have hEη0 : (0 : ℝ) ≤ Real.exp (eta * τ) * (1 + eta) := by positivity
  have hJ2 : (4 : ℝ) ≤ (J : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    nlinarith
  have he_lo : (2718 : ℝ) / 1000 ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  set EJ := Real.exp 1 * (J : ℝ) ^ 2 with hEJdef
  have hκJ : picardMarkovConst J ≤ 6 * EJ := by
    have := picardMarkovConst_le J hJ; rw [hEJdef]; linarith [this]
  have hκJ0 : (0 : ℝ) ≤ picardMarkovConst J := (picardMarkovConst_pos J hJ).le
  set K := 24 * EJ + 3 / 4 * (J : ℝ) ^ 2 with hKdef
  have hcoef : 4 * picardMarkovConst J + 3 ≤ K := by rw [hKdef]; linarith
  have hK0 : (0 : ℝ) ≤ K := by linarith
  set G := eta * Ω with hGdef
  set GW := eta * (A * W) with hGWdef
  have hG0 : (0 : ℝ) ≤ G := by rw [hGdef]; positivity
  have hGW0 : (0 : ℝ) ≤ GW := by rw [hGWdef]; positivity
  have hG : G ≤ GW := by
    rw [hGdef, hGWdef]; exact mul_le_mul_of_nonneg_left hΩW hη0.le
  set Z := eta * ((J : ℝ) ^ 2 * W) with hZdef
  have hZ0 : (0 : ℝ) ≤ Z := by rw [hZdef]; positivity
  -- the three pieces
  have hT1 : (0 : ℝ) ≤ 64 * P * S * L := by positivity
  have hPXL : (0 : ℝ) ≤ P * (X * L) := by positivity
  have hb1 : Real.exp (eta * τ) * (1 + eta) * (64 * P * S * L) ≤ 384 * P * (X * L) := by
    have e1 := mul_le_mul_of_nonneg_right hEη hT1
    have e2 : 64 * P * S * L ≤ 64 * P * (2 * X) * L := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 64 * P)
      nlinarith
    nlinarith
  have hb2 : Real.exp (eta * τ) * (1 + eta) * (3 * ε) ≤ 384 * P * ε := by
    have e1 := mul_le_mul_of_nonneg_right hEη (by positivity : (0 : ℝ) ≤ 3 * ε)
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hP)]
  have hb3 : Real.exp (eta * τ) * (1 + eta) * ((4 * picardMarkovConst J + 3) * G) ≤
      remainingDriftConst κ * Z := by
    have e0 : (4 * picardMarkovConst J + 3) * G ≤ K * GW :=
      mul_le_mul hcoef hG hG0 hK0
    have e1 : Real.exp (eta * τ) * (1 + eta) * ((4 * picardMarkovConst J + 3) * G) ≤
        51 / 20 * (K * GW) := by
      have := mul_le_mul_of_nonneg_left e0 hEη0
      nlinarith [mul_nonneg hK0 hGW0]
    refine e1.trans ?_
    have hKGW : 51 / 20 * (K * GW) = (51 / 20 * (24 * Real.exp 1 + 3 / 4) * A) * Z := by
      rw [hKdef, hGWdef, hZdef, hEJdef]; ring
    rw [hKGW]
    have hfinal : 51 / 20 * (24 * Real.exp 1 + 3 / 4) * A ≤ remainingDriftConst κ := by
      have hrd : remainingDriftConst κ = 192 * P + 5 + 66 * Real.exp 1 * A := by
        rw [hPdef, hAdef, hcdef]; unfold remainingDriftConst; ring
      rw [hrd]
      nlinarith [mul_nonneg hA0 (sub_nonneg.mpr he_lo)]
    exact mul_le_mul_of_nonneg_right hfinal hZ0
  have key : Real.exp (eta * τ) * ((1 + eta) * (64 * P * S * L + (3 * ε +
      (4 * picardMarkovConst J + 3) * eta * Ω))) ≤
      384 * P * (ε + X * L) + remainingDriftConst κ * eta * (J : ℝ) ^ 2 * W := by
    have hexp : Real.exp (eta * τ) * ((1 + eta) * (64 * P * S * L + (3 * ε +
        (4 * picardMarkovConst J + 3) * eta * Ω))) =
        Real.exp (eta * τ) * (1 + eta) * (64 * P * S * L) +
        Real.exp (eta * τ) * (1 + eta) * (3 * ε) +
        Real.exp (eta * τ) * (1 + eta) * ((4 * picardMarkovConst J + 3) * G) := by
      rw [hGdef]; ring
    have hrhs : 384 * P * (ε + X * L) + remainingDriftConst κ * eta * (J : ℝ) ^ 2 * W =
        384 * P * (X * L) + 384 * P * ε + remainingDriftConst κ * Z := by
      rw [hZdef]; ring
    rw [hexp, hrhs]
    linarith
  calc
    _ ≤ ENNReal.ofReal (Real.exp (eta * τ)) *
        ENNReal.ofReal ((1 + eta) * (64 * P * S * L +
          (3 * ε + (4 * picardMarkovConst J + 3) * eta * Ω))) := by
      gcongr
    _ = ENNReal.ofReal (Real.exp (eta * τ) * ((1 + eta) * (64 * P * S * L +
          (3 * ε + (4 * picardMarkovConst J + 3) * eta * Ω)))) := by
      rw [← ENNReal.ofReal_mul hE0.le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal key

end Coarse

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
