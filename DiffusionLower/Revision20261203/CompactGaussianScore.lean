import DiffusionLower.Revision20261203.LogUniformKernel
import DiffusionLower.Revision20261203.LogUniformEnergy
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The concrete compact tail's Gaussian score identity

The measures in Lemma 5.2 have the two scalar densities displayed below
after standardizing the observation. This module proves the actual
derivative, posterior and integrated score claims for those densities.
Terminal separation, covering dimension and the uniform posterior
covariance estimate are separate obligations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace DiffusionLower.Revision20261203

/-- Standard normal Lebesgue density in the manuscript's z units. -/
noncomputable def compactNormal (z : ℝ) : ℝ := gaussianPDFReal 0 1 z

theorem compactNormal_pos (z : ℝ) : 0 < compactNormal z :=
  gaussianPDFReal_pos 0 1 z one_ne_zero

theorem compactNormal_hasDerivAt (z : ℝ) :
    HasDerivAt compactNormal (-z * compactNormal z) z := by
  have he : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-z) z := by
    convert (((hasDerivAt_id z).pow 2).neg.div_const (2 : ℝ)) using 1
    · funext x
      simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      norm_num
      ring
  have h := he.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  · ext x
    simp [compactNormal, gaussianPDFReal]
  · simp [compactNormal, gaussianPDFReal]
    ring

theorem compactNormal_continuous : Continuous compactNormal :=
  continuous_iff_continuousAt.2 (fun z => (compactNormal_hasDerivAt z).continuousAt)

theorem compactNormal_integrable : Integrable compactNormal :=
  integrable_gaussianPDFReal 0 1

theorem compactNormal_integral : (∫ z, compactNormal z) = 1 :=
  integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- Smoothed tail (mass β before normalizing the changed mixture) and its
first-moment numerator, in standardized positive interval [a,B]. -/
noncomputable def compactTail (a B b z : ℝ) : ℝ := logUniformTail compactNormal a B b z

noncomputable def compactTailMoment (a B b z : ℝ) : ℝ :=
  b * ∫ u in a..B, compactNormal (z-u)

/-- These are the actual base and heavier-tail density formulas. -/
noncomputable def compactBase (a B b β z : ℝ) : ℝ :=
  (1 - β) * compactNormal z + compactTail a B b z

noncomputable def compactChanged (a B b β h z : ℝ) : ℝ :=
  ((1 - β) * compactNormal z + (1 + h) * compactTail a B b z) / (1 + h * β)

noncomputable def compactPosterior (a B b β z : ℝ) : ℝ :=
  compactTail a B b z / compactBase a B b β z

noncomputable def compactPosteriorMean (a B b β z : ℝ) : ℝ :=
  compactTailMoment a B b z / compactBase a B b β z

theorem compactTail_nonneg {a B b : ℝ} (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (z : ℝ) :
    0 ≤ compactTail a B b z :=
  logUniformTail_nonneg ha hab hb (fun x => (compactNormal_pos x).le)

theorem compactTailMoment_bounds {a B b : ℝ} (hab : a ≤ B) (hb : 0 ≤ b) (z : ℝ) :
    0 ≤ compactTailMoment a B b z ∧ compactTailMoment a B b z ≤ b := by
  unfold compactTailMoment
  have h := logUniform_shift_integral_le_one hab compactNormal_integrable
    (fun x => (compactNormal_pos x).le) compactNormal_integral z
  exact ⟨mul_nonneg hb (intervalIntegral.integral_nonneg hab
      (fun x _ => (compactNormal_pos _).le)),
    (mul_le_mul_of_nonneg_left h hb).trans_eq (mul_one _)⟩

/-- Concrete log-uniform identity: the factor u in the Gaussian derivative
exactly cancels the density factor 1/u in the tail. -/
theorem compactTail_hasDerivAt {a B b : ℝ} (ha : 0 < a) (hab : a ≤ B) (z : ℝ) :
    HasDerivAt (compactTail a B b)
      (-z * compactTail a B b z + compactTailMoment a B b z) z := by
  have hC : Continuous (fun x => -x * compactNormal x) :=
    continuous_id.neg.mul compactNormal_continuous
  have h := logUniformTail_hasDerivAt ha hab compactNormal_hasDerivAt hC z (b := b)
  change HasDerivAt (logUniformTail compactNormal a B b)
    (-z * compactTail a B b z + compactTailMoment a B b z) z
  convert h using 1
  unfold compactTail compactTailMoment logUniformTail
  have hi := logUniform_intervalIntegrable ha hab compactNormal_continuous z
  have hj : IntervalIntegrable (fun u => compactNormal (z-u)) volume a B :=
    (compactNormal_continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hc :
      (∫ u in a..B, -(z-u) * compactNormal (z-u) / u) =
      ∫ u in a..B, (-z) * (compactNormal (z-u) / u) + compactNormal (z-u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    have hu0 := (ha.trans_le hu.1).ne'
    field_simp [hu0]
    ring
  rw [hc, intervalIntegral.integral_add (hi.const_mul (-z)) hj,
    intervalIntegral.integral_const_mul]
  ring

theorem compactTail_continuous {a B b : ℝ} (ha : 0 < a) (hab : a ≤ B) :
    Continuous (compactTail a B b) :=
  continuous_iff_continuousAt.2 (fun z => (compactTail_hasDerivAt ha hab z).continuousAt)

theorem compactBase_pos {a B b β : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hβ1 : β < 1) (z : ℝ) :
    0 < compactBase a B b β z := by
  unfold compactBase
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hβ1) (compactNormal_pos z))
    (compactTail_nonneg ha hab hb z)

theorem compactPosterior_bounds {a B b β : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hβ1 : β < 1) (z : ℝ) :
    0 ≤ compactPosterior a B b β z ∧ compactPosterior a B b β z ≤ 1 := by
  have hg := compactBase_pos ha hab hb hβ1 z
  unfold compactPosterior
  refine ⟨div_nonneg (compactTail_nonneg ha hab hb z) hg.le, (div_le_iff₀ hg).2 ?_⟩
  unfold compactBase
  have hx : 0 ≤ (1 - β) * compactNormal z :=
    mul_nonneg (sub_nonneg.mpr hβ1.le) (compactNormal_pos z).le
  linarith

/-- The actual Gaussian posterior derivative in Lemma 5.2. -/
theorem compactPosterior_hasDerivAt {a B b β : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hβ1 : β < 1) (z : ℝ) :
    HasDerivAt (compactPosterior a B b β)
      ((1 - compactPosterior a B b β z) * compactPosteriorMean a B b β z) z := by
  have hp := compactBase_pos ha hab hb hβ1 z
  have hF := compactTail_hasDerivAt (b := b) ha hab z
  have hK := compactNormal_hasDerivAt z
  have h := posterior_hasDerivAt hF hK (show (1 - β) * compactNormal z +
    compactTail a B b z ≠ 0 from hp.ne')
  change HasDerivAt
    (fun x => compactTail a B b x / ((1 - β) * compactNormal x + compactTail a B b x))
    ((1 - compactPosterior a B b β z) * compactPosteriorMean a B b β z) z
  convert h using 1
  simp only [compactPosterior, compactPosteriorMean, compactBase]
  have hg : (1 - β) * compactNormal z + compactTail a B b z ≠ 0 := hp.ne'
  field_simp [hg]
  ring

/-- The exact observed denominator ratio, including the extra 1+hβ. -/
theorem compactChanged_ratio {a B b β h : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hβ1 : β < 1) (z : ℝ) :
    compactChanged a B b β h z =
      compactBase a B b β z * ((1 + h * compactPosterior a B b β z) / (1 + h * β)) := by
  have hg := (compactBase_pos ha hab hb hβ1 z).ne'
  unfold compactChanged compactPosterior
  rw [← mul_div_assoc]
  congr 1
  have H : compactBase a B b β z * (1 + h * (compactTail a B b z /
      compactBase a B b β z)) = compactBase a B b β z + h * compactTail a B b z := by
    field_simp [hg]
  rw [H]
  unfold compactBase
  ring

/-- Continuity of the actual unnormalized posterior first moment. -/
theorem compactTailMoment_continuous (a B b : ℝ) : Continuous (compactTailMoment a B b) := by
  have h : Continuous (Function.uncurry (fun z u : ℝ => compactNormal (z-u))) :=
    compactNormal_continuous.comp (continuous_fst.sub continuous_snd)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h a B).const_mul b

theorem compactBase_hasDerivAt {a B b β : ℝ} (ha : 0 < a) (hab : a ≤ B) (z : ℝ) :
    HasDerivAt (compactBase a B b β) (-z * compactBase a B b β z + compactTailMoment a B b z) z := by
  have h := ((compactNormal_hasDerivAt z).const_mul (1 - β)).fun_add
    (compactTail_hasDerivAt (b := b) ha hab z)
  exact h.congr_deriv (by unfold compactBase; ring)

/-- The deviation of the exact Gaussian scores equals the logarithmic
derivative of the actual changed posterior weight, with no assumed
score-identity hypothesis. -/
theorem compact_score_difference {a B b β h : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hh : 0 ≤ h) (z : ℝ) :
    deriv (fun x => Real.log (compactChanged a B b β h x)) z -
      deriv (fun x => Real.log (compactBase a B b β x)) z =
        h * ((1 - compactPosterior a B b β z) * compactPosteriorMean a B b β z) /
          (1 + h * compactPosterior a B b β z) := by
  let g := compactBase a B b β
  let m := compactPosterior a B b β
  let mp := fun x => (1 - m x) * compactPosteriorMean a B b β x
  let u := fun x => 1 + h * m x
  let v := 1 + h * β
  have hu (x : ℝ) : 0 < u x := by
    have hm0 := (compactPosterior_bounds ha hab hb hβ1 x).1
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hh hm0)
  have hv : 0 < v := by unfold v; positivity
  have hg (x : ℝ) : 0 < g x := compactBase_pos ha hab hb hβ1 x
  have hEq : (fun x => Real.log (compactChanged a B b β h x)) =
      fun x => Real.log (g x) + Real.log (u x) - Real.log v := by
    funext x
    rw [compactChanged_ratio ha hab hb hβ1]
    change Real.log (g x * (u x / v)) = _
    rw [Real.log_mul (hg x).ne' (div_pos (hu x) hv).ne',
      Real.log_div (hu x).ne' hv.ne']
    ring
  have hgD := (compactBase_hasDerivAt (b := b) (β := β) ha hab z).log (hg z).ne'
  have hmD : HasDerivAt m (mp z) z := compactPosterior_hasDerivAt ha hab hb hβ1 z
  have huD : HasDerivAt u (h * mp z) z := (hmD.const_mul h).const_add 1
  have hlogUD := huD.log (hu z).ne'
  have hlogD := (hgD.fun_add hlogUD).sub_const (Real.log v)
  rw [hEq, hlogD.deriv, hgD.deriv]
  change _ = h * mp z / u z
  ring

/-- The exact score loss of the changed compact Gaussian mixture, in the
standardized observation units of Lemma 5.2. -/
theorem compact_gaussian_integrated_score {a B b β h : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hh : 0 ≤ h) :
    let energy := fun z => compactChanged a B b β h z *
      (deriv (fun x => Real.log (compactChanged a B b β h x)) z -
        deriv (fun x => Real.log (compactBase a B b β x)) z) ^ 2
    Integrable energy ∧ (∫ z, energy z) ≤ h ^ 2 * b := by
  let g := compactBase a B b β
  let m := compactPosterior a B b β
  let center := compactPosteriorMean a B b β
  let mp := fun z => (1 - m z) * center z
  have hg (z : ℝ) : 0 < g z := compactBase_pos ha hab hb hβ1 z
  have hm (z : ℝ) : 0 ≤ m z ∧ m z ≤ 1 := compactPosterior_bounds ha hab hb hβ1 z
  have hgC : Continuous g :=
    continuous_iff_continuousAt.2 (fun z => (compactBase_hasDerivAt ha hab z).continuousAt)
  have hmD (z : ℝ) : HasDerivAt m (mp z) z := compactPosterior_hasDerivAt ha hab hb hβ1 z
  have hmC : Continuous m := continuous_iff_continuousAt.2 (fun z => (hmD z).continuousAt)
  have hcC : Continuous center :=
    (compactTailMoment_continuous a B b).div hgC (fun z => (hg z).ne')
  have hmpC : Continuous mp := (continuous_const.sub hmC).mul hcC
  have hc0 (z : ℝ) : 0 ≤ center z :=
    div_nonneg (compactTailMoment_bounds hab hb z).1 (hg z).le
  have hgm (z : ℝ) : g z * center z ≤ b := calc
    _ = compactTailMoment a B b z := by
      change g z * (compactTailMoment a B b z / g z) = _
      field_simp [(hg z).ne']
    _ ≤ b := (compactTailMoment_bounds hab hb z).2
  have H := compact_changed_mass_integrated_score hb hβ0 hh (fun z => (hg z).le)
    (fun z => (hm z).1) (fun z => (hm z).2) hmD hc0 hgm
    (fun _ => rfl) hgC.aestronglyMeasurable hmpC.aestronglyMeasurable
  obtain ⟨hI, hE⟩ := H
  have he : (fun z => compactChanged a B b β h z *
      (deriv (fun x => Real.log (compactChanged a B b β h x)) z -
        deriv (fun x => Real.log (compactBase a B b β x)) z) ^ 2) =
      fun z => g z * ((1 + h * m z) / (1 + h * β)) * (h * mp z / (1 + h * m z)) ^ 2 := by
    funext z
    rw [compact_score_difference ha hab hb hβ0 hβ1 hh, compactChanged_ratio ha hab hb hβ1]
  dsimp only
  rw [he]
  exact ⟨hI, hE⟩

end DiffusionLower.Revision20261203
