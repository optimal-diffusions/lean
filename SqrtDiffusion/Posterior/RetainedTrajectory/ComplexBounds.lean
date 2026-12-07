import SqrtDiffusion.Posterior.RetainedTrajectory.ComplexMoment
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.Predictor.ChebyshevAnalytic

/-!
# Complex-time bounds of `eq:trajectory-bounds` on the retained ellipses (N3c, part 3)

Retained analogues of `CoarseHullBounds` and `CoarseHullDirectional` on `E_ρ(I_ι)`,
`1 ≤ ρ ≤ 21/20` (so `ρ_J` and `ρ_*`), for the continuation of the retained hull
(`retainedTrajCCovariance`, `retainedTrajCField`, `retainedTrajCDensity`):

* `retainedTrajC_scale_le_two`: `|e^{u-s}| ≤ 2`;
* `retainedTrajCCovariance_norm_le`: `|C_u(Z_u)|_F ≤ 632 L` (complex bilinear covariance, Frobenius);
* `retainedTrajCField_norm_le`: `‖ζ_u‖ ≤ 2 √(128 C(2) Q L)`, and the directional form
  `|⟨e, ζ_u⟩|² ≤ 512 C(2) Q ⟨e, C_s e⟩` (real and imaginary parts: `(Re ζ)(Re ζ)ᵀ, (Im ζ)(Im ζ)ᵀ`
  are controlled by the same bound, since `|Re w|, |Im w| ≤ |w|` for the complex projection);
* `retainedTrajC_L2_time`: `‖H_u - 1‖²_{L²(ν_{s,z})} ≤ (32 C(2)/3)(|u-s|/h) Q +
  3584 (17 |u-s| h B/(1/80))²`, the time-resolved form of `‖H_u-1‖² ≲ |u-s|/(h 𝔏₂)`;
* `retainedTrajC_exp_moment`: the weighted exponential moment of `|H_u| ν_{s,z}` at complex times;
* `analyticOnBernsteinEllipse_retainedTrajCField` (and the directional version): the field is
  `AnalyticOnBernsteinEllipse` on `E_ρ(I_ι)` with explicit bound.

The hypotheses are the genuine posterior tests `PositiveTrajectoryTested` of the `2J` auxiliary
points and the guard `hc` with the constant `18 h²`; `heps` is the explicit guard
`3584 (18 h² B/(1/80))² ≤ 32 C(2) Q` (`C_{eps}` of the real-time chain) making the Euler-offset part of
the remainder at most the KL part.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ} {s h Cstar ρ : ℝ} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)
variable {z : EuclideanSpace ℝ ι} {g : Fin (N + 1) → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
variable (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar)
variable (i : Fin M)
variable (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
  (retainedHullAuxPoint prior s h Cstar ρ z g) L D Q δ)
variable (hc : 64 * (18 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
  Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)

include hm hh h3 hρ hρ' in
/-- The channel scale is at most two on the whole filled ellipse. -/
theorem retainedTrajC_scale_le_two {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖Complex.exp (u - (s : ℂ))‖ ≤ 2 := by
  have hus := retainedTrajC_norm_sub_le hm hρ hρ' i hu
  exact (Predictor.norm_hullScale_le hh hus).trans
    ((Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num)))

include hm hh h3 hρ hρ' hC hT hc in
/-- Exact `v²` covariance scaling of the continuation, with all integrability and centering
hypotheses discharged. -/
theorem retainedTrajCCovariance_eq_centered {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    retainedTrajCCovariance prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g u =
      fun p q => Complex.exp (u - (s : ℂ)) ^ 2 *
        complexCenteredSecondMoment (Channel.posterior prior s z)
          (hullLikelihood prior s z (hullTestedTime s h)
            (retainedHullAuxPoint prior s h Cstar ρ z g)
            (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u)
            (Predictor.hullEulerOffset s h u))
          (Channel.posteriorFluctuation prior s z) p q := by
  obtain ⟨-, -, -, -, hσ, -, -⟩ := retainedTrajC_ellipse_facts (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have hc' := retainedTrajC_point_tilt_small prior hm hh h3 hρ hρ' hC i hu hT hc
  have ha := panelEllipse_subset_retainedTrajCOpen prior hm hh h3 hρ hρ' hC i hT hc hu
  change retainedTrajCCoeff N s h Cstar ρ (x i.castSucc) (x i.succ) u ∈
    actualHullOpen prior s z _ _ at ha
  rw [retainedTrajCCoeff_eq] at ha
  funext p q
  unfold retainedTrajCCovariance retainedTrajCCenteredMean
  rw [retainedTrajCCoeff_eq]
  congr 1
  exact positiveTrajectory_covariance_eq prior hT hσ hc' ha.1 p q

include hm hh h3 hρ hρ' hC hT hc in
/-- **`|C_u(Z_u)|_F ≤ 632 L` on the filled ellipse** (dimension-free, complex bilinear covariance). -/
theorem retainedTrajCCovariance_norm_le {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    complexFrobeniusNorm
        (retainedTrajCCovariance prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g u) ≤
      632 * L := by
  obtain ⟨-, -, -, -, hσ, -, -⟩ := retainedTrajC_ellipse_facts (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have hc' := retainedTrajC_point_tilt_small prior hm hh h3 hρ hρ' hC i hu hT hc
  have hb := (positiveTrajectory_hull_control hT hσ hc').2.2.2.1.1
  have hv := retainedTrajC_scale_le_two hm hh h3 hρ hρ' i hu
  have hv2 : ‖Complex.exp (u - (s : ℂ)) ^ 2‖ ≤ 4 := by
    rw [norm_pow]; nlinarith [norm_nonneg (Complex.exp (u - (s : ℂ)))]
  rw [retainedTrajCCovariance_eq_centered prior hm hh h3 hρ hρ' hC i hT hc hu,
    complexFrobeniusNorm_const_mul]
  exact (mul_le_mul hv2 hb (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

include hm hh h3 hρ hρ' hC hT in
/-- The Euler-offset guard `heps` follows from `‖c_u‖ ≤ 18 h²`. -/
theorem retainedTrajC_heps_point
    (heps : 3584 * (18 * h ^ 2 * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    3584 * (‖Predictor.hullEulerOffset s h u‖ * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q := by
  obtain ⟨-, -, -, -, -, hnorm, -⟩ := retainedTrajC_ellipse_facts (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have hD : 0 ≤ positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  refine le_trans ?_ heps
  gcongr

include hm hh h3 hρ hρ' hC hT hc in
/-- **`‖ζ_u‖ ≤ 2 √(128 C(2) Q L)` on the filled ellipse.**  The scalar guard `heps` makes the
Euler-offset part of the `L²` budget at most the KL part. -/
theorem retainedTrajCField_norm_le
    (heps : 3584 * (18 * h ^ 2 * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖retainedTrajCField prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g u‖ ≤
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) := by
  obtain ⟨-, -, -, -, hσ, -, -⟩ := retainedTrajC_ellipse_facts (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have hc' := retainedTrajC_point_tilt_small prior hm hh h3 hρ hρ' hC i hu hT hc
  have ha := panelEllipse_subset_retainedTrajCOpen prior hm hh h3 hρ hρ' hC i hT hc hu
  change retainedTrajCCoeff N s h Cstar ρ (x i.castSucc) (x i.succ) u ∈
    actualHullOpen prior s z _ _ at ha
  rw [retainedTrajCCoeff_eq] at ha
  have heps' := retainedTrajC_heps_point prior hm hh h3 hρ hρ' hC i hT heps hu
  have hb := positiveTrajectory_mean_norm_sq prior hT hσ hc' ha.1
  have hM := positiveHullL2Budget_le prior hT hσ heps'
  have hb' : ‖retainedTrajCCenteredMean prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g u‖ ^ 2 ≤
      128 * interpolationRemainderConstant 2 * Q * L := by
    unfold retainedTrajCCenteredMean
    rw [retainedTrajCCoeff_eq]
    exact hb.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM (by norm_num)) hT.scale_pos.le).trans_eq (by ring))
  rw [retainedTrajCField, norm_smul]
  exact mul_le_mul (retainedTrajC_scale_le_two hm hh h3 hρ hρ' i hu)
    (Real.le_sqrt_of_sq_le hb') (norm_nonneg _) (by norm_num)

include hm hh h3 hρ hρ' hC hT hc in
/-- **Directional form of the mean offset on the ellipse**: for every real direction `e`,
`|⟨e, ζ_u⟩|² ≤ 512 C(2) Q ⟨e, C_s e⟩` (zero starting variance included, no division). -/
theorem retainedTrajCField_directional_sq_le
    (heps : 3584 * (18 * h ^ 2 * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q) (e : EuclideanSpace ℝ ι) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖complexDirectionalProjection e
        (retainedTrajCField prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g u)‖ ^ 2 ≤
      512 * interpolationRemainderConstant 2 * Q *
        ⟪e, Channel.posteriorCovariance prior s z e⟫ := by
  obtain ⟨-, -, -, -, hσ, -, -⟩ := retainedTrajC_ellipse_facts (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have hc' := retainedTrajC_point_tilt_small prior hm hh h3 hρ hρ' hC i hu hT hc
  have ha := panelEllipse_subset_retainedTrajCOpen prior hm hh h3 hρ hρ' hC i hT hc hu
  change retainedTrajCCoeff N s h Cstar ρ (x i.castSucc) (x i.succ) u ∈
    actualHullOpen prior s z _ _ at ha
  rw [retainedTrajCCoeff_eq] at ha
  have heps' := retainedTrajC_heps_point prior hm hh h3 hρ hρ' hC i hT heps hu
  have hb := positiveTrajectory_directional_mean_sq_le prior hT hσ hc' ha.1 heps' e
  have hb' : ‖complexDirectionalProjection e
      (retainedTrajCCenteredMean prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g u)‖ ^ 2 ≤
      128 * interpolationRemainderConstant 2 * Q * ⟪e, Channel.posteriorCovariance prior s z e⟫ := by
    unfold retainedTrajCCenteredMean
    rw [retainedTrajCCoeff_eq]
    exact hb
  have hv := retainedTrajC_scale_le_two hm hh h3 hρ hρ' i hu
  have hv2 : ‖Complex.exp (u - (s : ℂ))‖ ^ 2 ≤ 4 := by
    nlinarith only [hv, norm_nonneg (Complex.exp (u - (s : ℂ)))]
  calc
    _ = ‖Complex.exp (u - (s : ℂ))‖ ^ 2 *
        ‖complexDirectionalProjection e
          (retainedTrajCCenteredMean prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g u)‖ ^ 2 := by
      rw [retainedTrajCField, map_smul, norm_smul, mul_pow]
    _ ≤ 4 * (128 * interpolationRemainderConstant 2 * Q *
        ⟪e, Channel.posteriorCovariance prior s z e⟫) :=
      mul_le_mul hv2 hb' (sq_nonneg _) (by norm_num)
    _ = _ := by ring

include hm hh h3 hρ hρ' hC hT hc in
/-- **The field is `AnalyticOnBernsteinEllipse`**, with the explicit bound of
`retainedTrajCField_norm_le`, on `E_ρ(I_ι)`. -/
theorem analyticOnBernsteinEllipse_retainedTrajCField
    (heps : 3584 * (18 * h ^ 2 * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q) :
    Predictor.AnalyticOnBernsteinEllipse (x i.castSucc) (x i.succ) ρ
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L))
      (retainedTrajCField prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g) := by
  apply Predictor.AnalyticOnBernsteinEllipse.of_filled_bound hρ
    (isOpen_retainedTrajCOpen prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g hT.exp_start)
    (differentiableOn_retainedTrajCField prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g
      hT.exp_start)
  · rw [Predictor.joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_retainedTrajCOpen prior hm hh h3 hρ hρ' hC i hT hc
  · intro u hu
    rw [Predictor.joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact retainedTrajCField_norm_le prior hm hh h3 hρ hρ' hC i hT hc heps hu

include hm hh h3 hρ hρ' hC hT hc in
/-- The directional (complex-linear scalar projection) version of the analytic bound. -/
theorem analyticOnBernsteinEllipse_retainedTrajCFieldDirectional
    (heps : 3584 * (18 * h ^ 2 * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q) (e : EuclideanSpace ℝ ι) :
    Predictor.AnalyticOnBernsteinEllipse (x i.castSucc) (x i.succ) ρ
      (Real.sqrt (512 * interpolationRemainderConstant 2 * Q *
        ⟪e, Channel.posteriorCovariance prior s z e⟫))
      (fun u => complexDirectionalProjection e
        (retainedTrajCField prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g u)) := by
  apply Predictor.AnalyticOnBernsteinEllipse.of_filled_bound hρ
    (isOpen_retainedTrajCOpen prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g hT.exp_start)
    ((complexDirectionalProjection e).differentiable.comp_differentiableOn
      (differentiableOn_retainedTrajCField prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g
        hT.exp_start))
  · rw [Predictor.joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_retainedTrajCOpen prior hm hh h3 hρ hρ' hC i hT hc
  · intro u hu
    rw [Predictor.joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact Real.le_sqrt_of_sq_le
      (retainedTrajCField_directional_sq_le prior hm hh h3 hρ hρ' hC i hT hc heps e hu)

include hm hh h3 hρ hρ' hC hT hc in
/-- **Complex-time `L²` bound of `H_u - 1`, time-resolved.**  On the filled ellipse the hull likelihood
`H_u` has unit mass, `H_u - 1 ∈ L²(ν_{s,z})`,
`‖H_u - 1‖²_{L²} ≤ (32 C(2)/3)(|u-s|/h) Q + 3584 (17 |u-s| h B/(1/80))²`
(`ς(u) ≲ |u-s|/h`, the manuscript's `|u-s|/(h 𝔏₂)` bound), and the weighted exponential moment
`E_s[|H_u| e^{θ'' Θ}] ≤ 4 e^B` holds for `θ'' + |c_u| ≤ 1/80` (`B = positiveTrajectoryBudget L D Q δ`),
with `Θ = |U|² + |r_s·U|` (`channelExpMomentStatistic`). -/
theorem retainedTrajC_L2_time {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    let μ := Channel.posterior prior s z
    let H := hullLikelihood prior s z (hullTestedTime s h)
      (retainedHullAuxPoint prior s h Cstar ρ z g)
      (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u)
      (Predictor.hullEulerOffset s h u)
    (∫ y, H y ∂μ) = 1 ∧ MemLp (fun y => H y - 1) 2 μ ∧
      (∫ y, ‖H y - 1‖ ^ 2 ∂μ) ≤ (32 * interpolationRemainderConstant 2 / 3) *
          (‖u - (s : ℂ)‖ / h) * Q +
        3584 * (17 * ‖u - (s : ℂ)‖ * h * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ∧
      (∀ θ'' : ℝ, θ'' + ‖Predictor.hullEulerOffset s h u‖ ≤ 1 / 80 →
        Integrable (fun y => ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y)) μ ∧
        (∫ y, ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y) ∂μ) ≤
          4 * Real.exp (positiveTrajectoryBudget L D Q δ)) := by
  intro μ H
  obtain ⟨-, -, hsum, hcoef⟩ := retainedHull_coefficients_on_mesh (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  obtain ⟨-, -, -, -, -, -, hςn⟩ := retainedTrajC_ellipse_facts (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have hc' := retainedTrajC_point_tilt_small prior hm hh h3 hρ hρ' hC i hu hT hc
  have hctl := positiveTrajectory_hull_control hT hcoef hc'
  have hQ := hT.sum_kl_toReal_le prior
  have hB0 : 0 ≤ positiveTrajectoryBudget L D Q δ := le_trans (by norm_num) hT.one_le_budget
  have hC2 : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hmass : ∑ k, (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k).re ≤
      ‖u - (s : ℂ)‖ / (3 * h) := by
    have : ∑ k, (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k).re =
        (Predictor.hullTotalWeight s h u).re := by rw [← Complex.re_sum, hsum]
    rw [this]
    exact (Complex.re_le_norm _).trans hςn
  have hmass0 : 0 ≤ ∑ k, (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k).re :=
    Finset.sum_nonneg fun k _ => hcoef.re_nonneg k
  have hKL0 : 0 ≤ ∑ k, (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (hullTestedTime s h k)
        (retainedHullAuxPoint prior s h Cstar ρ z g k))).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨⟨hm1, -⟩, ⟨hL2, hL2b⟩, hexp, -, -⟩ := hctl
  refine ⟨hm1, hL2, hL2b.trans ?_, hexp⟩
  have hn : ‖u - (s : ℂ)‖ ≥ 0 := norm_nonneg _
  have h1 : 32 * interpolationRemainderConstant 2 *
      (∑ k, (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k).re) *
        (∑ k, (InformationTheory.klDiv (Channel.posterior prior s z)
          (Channel.posterior prior (hullTestedTime s h k)
            (retainedHullAuxPoint prior s h Cstar ρ z g k))).toReal) ≤
      32 * interpolationRemainderConstant 2 * (‖u - (s : ℂ)‖ / (3 * h)) * Q := by
    gcongr
  have h2 : ‖Predictor.hullEulerOffset s h u‖ * positiveTrajectoryBudget L D Q δ / (1 / 80) ≤
      17 * ‖u - (s : ℂ)‖ * h * positiveTrajectoryBudget L D Q δ / (1 / 80) := by
    gcongr
    exact hcoef.c_le
  have h3' : 3584 * (‖Predictor.hullEulerOffset s h u‖ * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 ≤
      3584 * (17 * ‖u - (s : ℂ)‖ * h * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2 := by
    gcongr
  have e : 32 * interpolationRemainderConstant 2 * (‖u - (s : ℂ)‖ / (3 * h)) * Q =
      (32 * interpolationRemainderConstant 2 / 3) * (‖u - (s : ℂ)‖ / h) * Q := by
    field_simp
  linarith

end SqrtDiffusion.Posterior
