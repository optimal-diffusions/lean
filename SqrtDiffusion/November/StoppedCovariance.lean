import SqrtDiffusion.November.CovarianceContraction
import SqrtDiffusion.November.OccupationWeight

open MeasureTheory Set Real

namespace SqrtDiffusion.November

/-- The closed occupation sublevel is an initial interval on each continuous
nonnegative path. Its last point can be selected inside the deterministic
proof; no measurability of a pathwise choice of stopping time is required. -/
theorem occupation_sublevel_prefix (f : ℝ → ℝ) (hf : Continuous f) {t rate q : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ rate) (hq : 0 ≤ q) (hp : ∀ u ∈ Icc 0 t, 0 ≤ f u) :
    ∃ r ∈ Icc 0 t, rate*(∫ u in 0..r, f u) ≤ 2*q ∧
      ∀ Y : ℝ → ℝ, (∫ u in 0..t, if rate*(∫ v in 0..u, f v) ≤ 2*q then Y u else 0) =
        ∫ u in 0..r, Y u := by
  let A := fun u : ℝ ↦ rate*(∫ v in 0..u, f v)
  have ca : Continuous A := continuous_const.mul
    (intervalIntegral.differentiable_integral_of_continuous (a := (0:ℝ)) hf).continuous
  let E := {u | A u ≤ 2*q}
  have ce : IsClosed E := isClosed_le ca continuous_const
  have ne : (Icc 0 t ∩ E).Nonempty := ⟨0,⟨le_rfl,ht⟩,by simp [E,A,hq]⟩
  obtain ⟨r,hm,hmax⟩ := (isCompact_Icc.inter_right ce).exists_isMaxOn ne continuous_id.continuousOn
  have eqSet : Ioc 0 t ∩ E = Ioc 0 r := by
    ext u
    constructor
    · intro hu
      exact ⟨hu.1.1,hmax (show u ∈ Icc 0 t ∩ E from ⟨⟨hu.1.1.le,hu.1.2⟩,hu.2⟩)⟩
    · intro hu
      have mono : A u ≤ A r := mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl hu.1.le hu.2
          ((ae_restrict_mem measurableSet_Ioc).mono (fun v hv ↦ hp v ⟨hv.1.le,hv.2.trans hm.1.2⟩))
          (hf.intervalIntegrable 0 r)) hr
      exact ⟨⟨hu.1,hu.2.trans hm.1.2⟩,mono.trans hm.2⟩
  refine ⟨r,hm.1,hm.2,?_⟩
  intro Y
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le hm.1.1]
  change (∫ u in Ioc 0 t, E.indicator Y u) = _
  rw [setIntegral_indicator ce.measurableSet,eqSet]

/-- Pathwise domination of the stopped reverse-flow energy by a test against
the terminal weight, and the exact cap on the tested covariance integral. -/
theorem stopped_energy_path (f Q Γ : ℝ → ℝ) {t rate q : ℝ} (ht : 0 ≤ t) (hr : 0 < rate)
    (hq : 0 ≤ q) (hf : Continuous f) (hp : ∀ u ∈ Icc 0 t, 0 ≤ f u)
    (cq : Continuous Q) (hQ : ∀ u ∈ Icc 0 t, 0 ≤ Q u)
    (hprefix : ∀ r ∈ Icc 0 t, (∫ u in 0..r, Q u) ≤ ∫ u in 0..r, Γ u) :
    let A := fun u : ℝ ↦ rate*(∫ v in 0..u, f v)
    let w := occupationWeight f rate q
    let mark := fun u : ℝ ↦ if A u ≤ 2*q then w t else 0
    (∫ u in 0..t, (if A u < 2*q then rate^2*w u else 0)*Q u) ≤
      rate^2*(∫ u in 0..t, mark u*Γ u) ∧
    (∫ u in 0..t, mark u*f u) ≤ w t*(2*q/rate) := by
  intro A w mark
  have ca : Continuous A := continuous_const.mul
    (intervalIntegral.differentiable_integral_of_continuous (a := (0:ℝ)) hf).continuous
  have cw := continuous_occupationWeight f hf rate q
  have pm : ∀ᵐ u ∂volume.restrict (Ioc 0 t), 0 ≤ f u :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun u hu ↦ hp u ⟨hu.1.le,hu.2⟩)
  obtain ⟨r,hmem,hrcap,heq⟩ := occupation_sublevel_prefix f hf ht hr.le hq hp
  have test (Y : ℝ → ℝ) : (∫ u in 0..t, mark u*Y u) = w t*(∫ u in 0..r, Y u) := by
    calc
      _ = ∫ u in 0..t, if A u ≤ 2*q then w t*Y u else 0 := by
        apply intervalIntegral.integral_congr
        intro u _
        dsimp [mark]
        split <;> simp
      _ = ∫ u in 0..r, w t*Y u := heq _
      _ = _ := intervalIntegral.integral_const_mul ..
  have wt : 0 ≤ w t := (exp_pos _).le
  refine ⟨?_,?_⟩
  · let RHS := fun u ↦ if A u ≤ 2*q then rate^2*w t*Q u else 0
    let LHS := fun u ↦ if A u < 2*q then rate^2*w u*Q u else 0
    have rightInt : IntervalIntegrable RHS volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact ((continuous_const.mul cq).integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator
        (isClosed_le ca continuous_const).measurableSet
    have leftInt : IntervalIntegrable LHS volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact (((continuous_const.mul cw).mul cq).integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator
        (isOpen_lt ca continuous_const).measurableSet
    have cmp := intervalIntegral.integral_mono_on ht leftInt rightInt (fun u hu ↦ by
      dsimp [LHS,RHS]
      by_cases hl : A u < 2*q
      · simp only [hl,hl.le,ite_true]
        have mono : A u ≤ A t := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
          le_rfl hu.1 hu.2 pm (hf.intervalIntegrable 0 t)) hr.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (min_le_min_right _ mono)) (sq_nonneg rate)) (hQ u hu)
      · simp only [hl,ite_false]; split <;> first | positivity | exact le_rfl | exact mul_nonneg (mul_nonneg (sq_nonneg rate) wt) (hQ u hu))
    have leftEq : (∫ u in 0..t, (if A u < 2*q then rate^2*w u else 0)*Q u) =
        ∫ u in 0..t, LHS u := by
      apply intervalIntegral.integral_congr
      intro u _; dsimp [LHS]; split <;> simp
    rw [leftEq,test]
    apply cmp.trans
    change (∫ u in 0..t, if A u ≤ 2*q then rate^2*w t*Q u else 0) ≤ _
    rw [heq (fun u ↦ rate^2*w t*Q u),intervalIntegral.integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (hprefix r hmem) (mul_nonneg (sq_nonneg rate) wt)]
  · rw [test]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr (by linarith only [hrcap])) wt

end SqrtDiffusion.November
