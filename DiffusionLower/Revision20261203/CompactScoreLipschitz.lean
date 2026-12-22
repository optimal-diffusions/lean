import DiffusionLower.Revision20261203.CompactGaussianCovariance
import DiffusionLower.Revision20261203.CompactGaussianScale
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual compact mixture score has posterior variance minus one as
its spatial derivative.  All bounds here hold uniformly in the observation. -/

open MeasureTheory Set Filter
open scoped Interval Topology

namespace DiffusionLower.Revision20261203

noncomputable def compactTailMoment2 (a B b z : ℝ) : ℝ :=
  b * ∫ u in a..B, u * compactNormal (z-u)

theorem compactTailMoment_hasDerivAt {a B b : ℝ} (hab : a ≤ B) (x : ℝ) :
    HasDerivAt (compactTailMoment a B b)
      (-x * compactTailMoment a B b x + compactTailMoment2 a B b x) x := by
  let kp := fun z : ℝ => -z * compactNormal z
  have hkp : Continuous kp := continuous_id.neg.mul compactNormal_continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := x-1-B) (b := x+1-a)).exists_bound_of_continuousOn
    hkp.continuousOn
  have hN : Ioo (x-1) (x+1) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hA (z : ℝ) : Continuous (fun y : ℝ => compactNormal (z-y)) :=
    compactNormal_continuous.comp (continuous_const.sub continuous_id)
  have hD : IntervalIntegrable (fun y => kp (x-y)) volume a B ∧
      HasDerivAt (fun z : ℝ => ∫ y in a..B, compactNormal (z-y))
        (∫ y in a..B, kp (x-y)) x :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := fun z y => compactNormal (z-y)) (F' := fun z y => kp (z-y))
      (bound := fun _ => C) hN
      (Eventually.of_forall (fun z => (hA z).aestronglyMeasurable))
      ((hA x).intervalIntegrable _ _)
      ((hkp.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall (fun y hy z hz => by
        rw [uIoc_of_le hab] at hy
        exact hC _ ⟨by linarith [hz.1, hy.2], by linarith [hz.2, hy.1]⟩))
      intervalIntegrable_const
      (Eventually.of_forall (fun y _ z _ => by
        rw [show (fun x => compactNormal (x-y)) = compactNormal ∘ (fun x => x-y) by rfl]
        have hz' : HasDerivAt (fun x : ℝ => x-y) 1 z := (hasDerivAt_id z).sub_const y
        convert (compactNormal_hasDerivAt (z-y)).comp z hz' using 1
        simp [kp]
        ring))
  apply (hD.2.const_mul b).congr_deriv
  unfold compactTailMoment compactTailMoment2
  have hEq :
      (∫ y in a..B, kp (x-y)) =
      ∫ y in a..B, (-x) * compactNormal (x-y) + y * compactNormal (x-y) := by
    apply intervalIntegral.integral_congr
    intro y _
    unfold kp
    ring
  have hI := (hA x).intervalIntegrable (μ := volume) a B
  have hII : IntervalIntegrable (fun y => y * compactNormal (x-y)) volume a B :=
    (continuous_id.mul (hA x)).intervalIntegrable a B
  rw [hEq, intervalIntegral.integral_add (hI.const_mul _) hII,
    intervalIntegral.integral_const_mul]
  ring

noncomputable def compactPosteriorVariance (a B b β z : ℝ) : ℝ :=
  compactTailMoment2 a B b z / compactBase a B b β z -
    (compactPosteriorMean a B b β z)^2

theorem compact_base_score_eq {a B b β : ℝ} (ha : 0 < a) (hab : a ≤ B)
    (hb : 0 ≤ b) (hβ1 : β < 1) (z : ℝ) :
    deriv (fun x => Real.log (compactBase a B b β x)) z =
      -z + compactPosteriorMean a B b β z := by
  have hg := (compactBase_pos ha hab hb hβ1 z).ne'
  rw [((compactBase_hasDerivAt ha hab z).log hg).deriv]
  unfold compactPosteriorMean
  field_simp

theorem compact_base_score_hasDerivAt {a B b β : ℝ} (ha : 0 < a) (hab : a ≤ B)
    (hb : 0 ≤ b) (hβ1 : β < 1) (z : ℝ) :
    HasDerivAt (fun x => deriv (fun y => Real.log (compactBase a B b β y)) x)
      (compactPosteriorVariance a B b β z - 1) z := by
  rw [show (fun x => deriv (fun y => Real.log (compactBase a B b β y)) x) =
    (fun x => -x + compactPosteriorMean a B b β x) from
    funext (compact_base_score_eq ha hab hb hβ1)]
  let G := compactBase a B b β
  let M := compactTailMoment a B b
  let N := compactTailMoment2 a B b
  have hg := (compactBase_pos ha hab hb hβ1 z).ne'
  have hQ : HasDerivAt (compactPosteriorMean a B b β)
      (((-z * M z + N z) * G z - M z * (-z * G z + M z)) / (G z)^2) z :=
    (compactTailMoment_hasDerivAt hab z).div (compactBase_hasDerivAt ha hab z) hg
  apply ((hasDerivAt_id z).neg.fun_add hQ).congr_deriv
  change -1 + ((-z * M z + N z) * G z - M z * (-z * G z + M z)) / (G z)^2 =
    N z / G z - (M z / G z)^2 - 1
  have hG : G z ≠ 0 := hg
  field_simp
  ring

/-- Weighted squared radius about an arbitrary prediction equals the
actual posterior variance plus the squared difference of the means. -/
theorem compact_posterior_bias_variance {a B b β z q : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hβ1 : β < 1) :
    (1-compactPosterior a B b β z)*q^2 + (b/compactBase a B b β z) *
      (∫ u in a..B, (u-q)^2 * compactNormal (z-u) / u) =
    compactPosteriorVariance a B b β z + (q-compactPosteriorMean a B b β z)^2 := by
  let f := fun u : ℝ => compactNormal (z-u)
  have hf : Continuous f := compactNormal_continuous.comp (continuous_const.sub continuous_id)
  have hA : IntervalIntegrable (fun u => f u/u) volume a B :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hf.continuousOn.div continuousOn_id (fun _ hu => (ha.trans_le hu.1).ne'))
  have hM := hf.intervalIntegrable (μ := volume) a B
  have hN : IntervalIntegrable (fun u => u*f u) volume a B :=
    (continuous_id.mul hf).intervalIntegrable a B
  have hEq :
      (∫ u in a..B, (u-q)^2 * f u/u) =
      ∫ u in a..B, (u*f u + (-2*q)*f u) + q^2 * (f u/u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    field_simp [(ha.trans_le hu.1).ne']
    ring
  change (1-compactPosterior a B b β z)*q^2 + (b/compactBase a B b β z) *
    (∫ u in a..B, (u-q)^2 * f u/u) = _
  rw [hEq, intervalIntegral.integral_add (hN.add (hM.const_mul _)) (hA.const_mul _),
    intervalIntegral.integral_add hN (hM.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold compactPosteriorVariance compactPosteriorMean compactTailMoment compactTailMoment2
    compactPosterior compactTail logUniformTail f
  have hg := (compactBase_pos ha hab hb hβ1 z).ne'
  field_simp
  ring

theorem compact_posterior_variance_bounds {a B b β z k : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hk : 0 ≤ k) (hb : Real.exp (-k) ≤ b) :
    0 ≤ compactPosteriorVariance a B b β z ∧
      compactPosteriorVariance a B b β z ≤ 8*Real.log (2*B/a)+32+4*a^2+8*k := by
  have hb0 := (Real.exp_pos _).le.trans hb
  let m := compactPosteriorMean a B b β z
  let p := compactPosterior a B b β z
  let v := compactCutCenter a B z
  have hEq := compact_posterior_bias_variance (z := z) (q := m) ha hab hb0 hβ1
  have hNon : 0 ≤ (∫ u in a..B, (u-m)^2 * compactNormal (z-u) / u) :=
    intervalIntegral.integral_nonneg hab (fun u hu =>
      div_nonneg (mul_nonneg (sq_nonneg _) (compactNormal_pos _).le) (ha.trans_le hu.1).le)
  have hG := (compactBase_pos ha hab hb0 hβ1 z).le
  have hp := (compactPosterior_bounds ha hab hb0 hβ1 z).2
  have hZero : 0 ≤ compactPosteriorVariance a B b β z := by
    have H := add_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg m))
      (mul_nonneg (div_nonneg hb0 hG) hNon)
    rw [hEq] at H
    simpa [m] using H
  have hH := compact_posterior_square_prediction (z := z) ha hab hβ0 hβ1 hk hb
  change (1-p)*(p*v)^2 + (b/compactBase a B b β z) *
    (∫ u in a..B, (u-p*v)^2 * compactNormal (z-u) / u) ≤ _ at hH
  rw [compact_posterior_bias_variance ha hab hb0 hβ1] at hH
  exact ⟨hZero, (le_add_of_nonneg_right (sq_nonneg _)).trans hH⟩

/-- Common physical score of the base and exact physical score of the
changed law obey the same O(k/t) bound, with explicit constants. -/
theorem compact_pair_physical_score_lipschitz {a B b β h t k : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hh : 0 ≤ h)
    (ht : 0 < t) (hk : 512 ≤ k) (hb : Real.exp (-k) ≤ b)
    (ha2 : a^2 ≤ 2*k) (hSpan : Real.log (B/a) ≤ k/4) :
    let p := compactDilateDensity (compactBase a B b β) (Real.sqrt t)
    let q := compactDilateDensity (compactChanged a B b β h) (Real.sqrt t)
    let C := Real.toNNReal (19*k/t)
    LipschitzWith C (fun x => deriv (fun y => Real.log (p y)) x) ∧
    LipschitzWith C (fun x => deriv (fun y => Real.log (q y)) x) := by
  let C := Real.toNNReal (19*k/t)
  let s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s^2 = t := Real.sq_sqrt ht.le
  have hk0 : 0 ≤ k := by linarith
  have hC0 : 0 ≤ 19*k/t := by positivity
  have hb0 := (Real.exp_pos _).le.trans hb
  have hb' : Real.exp (-k) ≤ (1+h)*b := by
    have hn := mul_nonneg hh hb0
    linarith
  have H (b' : ℝ) (hb' : Real.exp (-k) ≤ b') :
      LipschitzWith C (fun x => deriv (fun y => Real.log
        (compactDilateDensity (compactBase a B b' β) s y)) x) := by
    have hb'0 := (Real.exp_pos _).le.trans hb'
    let F := fun z => deriv (fun y => Real.log (compactBase a B b' β y)) z
    let G := fun x => deriv (fun y => Real.log
        (compactDilateDensity (compactBase a B b' β) s y)) x
    have he : G = fun x => F (x/s)/s := funext (fun x => compact_dilated_log_score
      hs (compactBase_pos ha hab hb'0 hβ1)
      (fun z => (compactBase_hasDerivAt ha hab z).differentiableAt) x)
    let D := fun x => (compactPosteriorVariance a B b' β (x/s)-1)/t
    have hd (x : ℝ) : HasDerivAt G (D x) x := by
      have hx : HasDerivAt (fun y => y/s) (1/s) x := (hasDerivAt_id x).div_const s
      have hg := (((compact_base_score_hasDerivAt ha hab hb'0 hβ1 (x/s)).comp x hx).div_const s)
      rw [he]
      apply hg.congr_deriv
      unfold D
      rw [← hs2]
      field_simp [hs.ne']
    change LipschitzWith C G
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    change ‖D x‖ ≤ (C : ℝ)
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ hC0]
    have hv := compact_posterior_variance_bounds (z := x/s) ha hab hβ0 hβ1 hk0 hb'
    have hLog₂ : Real.log (2 : ℝ) ≤ 1 := by
      have hv := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
      linarith
    have hLog : Real.log (2*B/a) ≤ 1+k/4 := by
      have haB : 0 < B/a := div_pos (ha.trans_le hab) ha
      rw [mul_div_assoc, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) haB.ne']
      linarith
    unfold D
    rw [abs_div, abs_of_pos ht]
    apply div_le_div_of_nonneg_right _ ht.le
    apply abs_le.2
    constructor <;> linarith [hv.1, hv.2]
  have hBase' (z : ℝ) : compactChanged a B b β h z =
      compactBase a B ((1+h)*b) β z / (1+h*β) := by
    unfold compactChanged compactBase compactTail logUniformTail
    ring
  have hq : (fun y => Real.log (compactDilateDensity (compactChanged a B b β h) s y)) =
      fun y => Real.log (compactDilateDensity (compactBase a B ((1+h)*b) β) s y) -
        Real.log (1+h*β) := by
    funext y
    have hb'0 := (Real.exp_pos _).le.trans hb'
    have hd : compactDilateDensity (compactChanged a B b β h) s y =
        compactDilateDensity (compactBase a B ((1+h)*b) β) s y / (1+h*β) := by
      unfold compactDilateDensity
      rw [hBase']
      ring
    have hp : 0 < compactDilateDensity (compactBase a B ((1+h)*b) β) s y :=
      div_pos (compactBase_pos ha hab hb'0 hβ1 (y/s)) hs
    rw [hd, Real.log_div hp.ne' (show 0 < 1+h*β by positivity).ne']
  have hEq : (fun x => deriv (fun y => Real.log
      (compactDilateDensity (compactChanged a B b β h) s y)) x) =
    fun x => deriv (fun y => Real.log
      (compactDilateDensity (compactBase a B ((1+h)*b) β) s y)) x := by
    funext x
    rw [hq]
    exact deriv_sub_const _
  exact ⟨H b hb, hEq.symm ▸ H _ hb'⟩

end DiffusionLower.Revision20261203
