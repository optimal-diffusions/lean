import SqrtDiffusion.Posterior.DirectComputedCacheHolomorphic

/-!
# Bounds of the computed mean offset on the ellipse (T5 item 3, part 6)

`lem:computed-neighborhood`, the bound on `ζ_u` of `eq:trajectory-bounds` on `E_ρ(I_q)` along the computed
candidate of the direct coarse panel `q` (computed cache `m̂`, computed auxiliary points).  The hypotheses are
the genuine posterior tests `PositiveTrajectoryTested` of the computed family, the cache error
`‖m̂ - m_s(z)‖ ≤ E_c`, the tilt guard with the constant `18 h²` and the computed budget
`B̂ = B + E_c²/240` (exponent `1/120`), and the scalar guard making the Euler-offset part of the remainder
at most the KL part.  The Bernstein ellipse parameter `ρ ∈ [1, 21/20]` is arbitrary (`ρ_J` is an instance).

* `directComputedField_norm_le`: `‖ζ_u‖ ≤ 2 √(128 C(2) Q L)` on `E_ρ(I_q)` (the exact-cache bound persists with no
  loss: the cache enters only through the allowance `B̂`);
* `directComputedFieldHat_norm_le`: `‖ζ̂_u‖ ≤ 2 √(128 C(2) Q L) + 2 E_c`;
* `analyticOnBernsteinEllipse_directComputedField`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

open Predictor in
/-- The channel scale is at most two on the complete filled panel ellipse (general `ρ ≤ 21/20`). -/
theorem directComputed_scale_le_two {J : ℕ} {s h ρ : ℝ} (q : Fin J) (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20)
    {u : ℂ} (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) : ‖Complex.exp (u - (s : ℂ))‖ ≤ 2 := by
  obtain ⟨_, _, _, _, _, _, hus, _⟩ := hullTotalWeight_on_ellipse s hh h3 hρ hρ' q hu
  exact (norm_hullScale_le hh hus).trans
    ((Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num)))

open Predictor in
/-- On `E_ρ(I_q)` the Euler offset coefficient is at most `34 h²` (the guard constant of
`directComputed_point_tilt_small`). -/
theorem directComputed_norm_eulerOffset_le {J : ℕ} {s h ρ : ℝ} (q : Fin J) (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) :
    ‖Predictor.hullEulerOffset s h u‖ ≤ 34 * h ^ 2 := by
  obtain ⟨_, _, _, _, _, _, hus, _⟩ := hullTotalWeight_on_ellipse s hh h3 hρ hρ' q hu
  have h1 := norm_hullEulerOffset_le hh h3 hus
  nlinarith [mul_le_mul_of_nonneg_right hus hh.le, sq_nonneg h]

section Ellipse

open Predictor
variable (prior)
variable {J : ℕ} {s h Cstar ρ : ℝ} (hJ : J ≠ 0) (q : Fin J)
variable {z mhat : EuclideanSpace ℝ ι} {d : Fin J → Fin J → EuclideanSpace ℝ ι}
  {L D Q δ Ec : ℝ}
variable (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 32 ≤ Cstar)
variable (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
  (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
variable (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
variable (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget L D Q δ Ec +
  Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120)

include hJ hh h3 hρ hρ' hC hT hmhat hc in
/-- **`‖ζ_u‖ ≤ 2 √(128 C(2) Q L)` on the filled ellipse, along the computed iterate.**  The scalar
guard `heps` (the form of `eq:eps` for the computed budget `B̂`) makes the Euler-offset part of the
`L²` budget at most the KL part. -/
theorem directComputedField_norm_le
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget L D Q δ Ec / (1 / 120)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ) ρ) :
    ‖directComputedField prior J s h Cstar ρ z mhat d q u‖ ≤
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) := by
  obtain ⟨-, -, -, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hcn := directComputed_norm_eulerOffset_le q hh h3 hρ hρ' hu
  have hc' := directComputed_point_tilt_small prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hc hu
  have ha := panelEllipse_subset_directComputedOpen prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hmhat hc hu
  obtain ⟨-, hς, -, -⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  change directComputedCoeff J s h Cstar ρ q u ∈ retainedTrajCCDom prior s z (z - mhat) _ _ _ at ha
  rw [directComputedCoeff_eq hς] at ha
  have hexp := directComputed_start_integrable prior s z mhat hT.exp_start
  have hcontrol := retainedTrajCC_hull_control hT hmhat hσ hc'
  have hB0 : 0 ≤ retainedTrajCCBudget L D Q δ Ec :=
    le_trans (by norm_num) (one_le_retainedTrajCCBudget (Ec := Ec) hT)
  have hC2 : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  -- the L² budget is at most `64 C(2) Q`
  have hM : 32 * interpolationRemainderConstant 2 * (∑ k, (hullWeightsAt J s h Cstar ρ q u k).re) *
        (∑ k, (InformationTheory.klDiv (Channel.posterior prior s z)
          (Channel.posterior prior (hullTestedTime s h k)
            (directComputedAuxPoint J h Cstar ρ z mhat d k))).toReal) +
      3584 * (‖Predictor.hullEulerOffset s h u‖ * retainedTrajCCBudget L D Q δ Ec / (1 / 120)) ^ 2
      ≤ 64 * interpolationRemainderConstant 2 * Q := by
    have hs : ∑ k, (hullWeightsAt J s h Cstar ρ q u k).re ≤ 1 :=
      hσ.sum_re_le.trans (by norm_num)
    have hs0 : 0 ≤ ∑ k, (hullWeightsAt J s h Cstar ρ q u k).re :=
      Finset.sum_nonneg fun k _ => hσ.re_nonneg k
    have hk0 : 0 ≤ ∑ k, (InformationTheory.klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (hullTestedTime s h k)
          (directComputedAuxPoint J h Cstar ρ z mhat d k))).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hkl := hT.sum_kl_toReal_le prior
    have h1 := mul_le_mul hs hkl hk0 (by norm_num : (0 : ℝ) ≤ 1)
    have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hC2)
    have h2 : 3584 * (‖Predictor.hullEulerOffset s h u‖ * retainedTrajCCBudget L D Q δ Ec /
        (1 / 120)) ^ 2 ≤ 32 * interpolationRemainderConstant 2 * Q := by
      refine le_trans ?_ heps
      gcongr
    nlinarith
  -- the mean is the actual weighted mean; directional bound
  have hmeanapply := retainedTrajCCMoment_apply prior s z (z - mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d) hexp ha.1
  obtain ⟨-, ⟨-, hL2b⟩, -, -, hmean⟩ := hcontrol
  have hMn : 0 ≤ 32 * interpolationRemainderConstant 2 * (∑ k, (hullWeightsAt J s h Cstar ρ q u k).re) *
        (∑ k, (InformationTheory.klDiv (Channel.posterior prior s z)
          (Channel.posterior prior (hullTestedTime s h k)
            (directComputedAuxPoint J h Cstar ρ z mhat d k))).toReal) +
      3584 * (‖Predictor.hullEulerOffset s h u‖ * retainedTrajCCBudget L D Q δ Ec / (1 / 120)) ^ 2 :=
    (integral_nonneg (fun y => sq_nonneg _)).trans hL2b
  have hbound (v : EuclideanSpace ℝ ι) :=
    integral_sq_inner_fluctuation_le_covariance prior s z v hT.cov_start
  have hb := complex_norm_sq_le_of_directional
    (normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
      (retainedTrajCCStat prior s z (z - mhat) (hullTestedTime s h)
        (directComputedAuxPoint J h Cstar ρ z mhat d))
      (trajCoeff (hullWeightsAt J s h Cstar ρ q u)
        (Predictor.hullEulerOffset s h u)))
    (mul_nonneg hMn hT.scale_pos.le)
    (fun v => by
      simp_rw [hmeanapply]
      exact ((hmean v).2.1).trans ((mul_le_mul_of_nonneg_left (hbound v) hMn).trans_eq
        (by ring)))
    (fun v => by
      simp_rw [hmeanapply]
      exact ((hmean v).2.2).trans ((mul_le_mul_of_nonneg_left (hbound v) hMn).trans_eq
        (by ring)))
  have hb' : ‖directComputedMeanOffset prior J s h Cstar ρ z mhat d q
      u‖ ^ 2 ≤ 128 * interpolationRemainderConstant 2 * Q * L := by
    unfold directComputedMeanOffset
    rw [directComputedCoeff_eq hς]
    refine hb.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hM hT.scale_pos.le]
  rw [directComputedField, norm_smul]
  exact mul_le_mul (directComputed_scale_le_two q hh h3 hρ hρ' hu)
    (Real.le_sqrt_of_sq_le hb') (norm_nonneg _) (by norm_num)

include hJ hh h3 hρ hρ' hC hT hmhat hc in
/-- **`‖ζ̂_u‖ ≤ 2 √(128 C(2) Q L) + 2 E_c`**, `ζ̂_u = ζ_u - v_u (m̂ - m_s)` the continuation of
`m_u(Z_u) - v_u m̂`. -/
theorem directComputedFieldHat_norm_le
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget L D Q δ Ec / (1 / 120)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ) ρ) :
    ‖directComputedFieldHat prior J s h Cstar ρ z mhat d q u‖ ≤
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) + 2 * Ec := by
  unfold directComputedFieldHat
  refine (norm_sub_le _ _).trans (add_le_add
    (directComputedField_norm_le prior hJ q hh h3 hρ hρ' hC hT hmhat hc heps hu) ?_)
  rw [norm_smul, LinearIsometry.norm_map]
  exact mul_le_mul (directComputed_scale_le_two q hh h3 hρ hρ' hu) hmhat (norm_nonneg _)
    (by norm_num)

include hJ hh h3 hρ hρ' hC hT hmhat hc in
/-- **The computed field is `AnalyticOnBernsteinEllipse`** on `E_ρ(I_ι)`, with the explicit bound of
`directComputedField_norm_le`. -/
theorem analyticOnBernsteinEllipse_directComputedField
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget L D Q δ Ec / (1 / 120)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q) :
    Predictor.AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc) (directCoarseEndpoint J s h q.succ) ρ
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L))
      (directComputedField prior J s h Cstar ρ z mhat d q) := by
  apply Predictor.AnalyticOnBernsteinEllipse.of_filled_bound hρ
    (isOpen_directComputedOpen prior J s h Cstar ρ z mhat d q hT.exp_start)
    (differentiableOn_directComputedField prior J s h Cstar ρ z mhat d q
      hT.exp_start)
  · rw [Predictor.joukowskiFilledEllipse_eq_panelEllipse]
    exact panelEllipse_subset_directComputedOpen prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hmhat hc
  · intro u hu
    rw [Predictor.joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact directComputedField_norm_le prior hJ q hh h3 hρ hρ' hC hT hmhat hc heps hu

end Ellipse

end SqrtDiffusion.Posterior
