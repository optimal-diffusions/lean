import DiffusionLower.Revision20261203.CompactGaussianScore
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Centered conditional variance on the compact log-uniform tail

The conditional law is the actual truncated Gaussian reweighted by 1/u.
A contraction of its integration interval gives the same logarithmic
second-moment estimate as the manuscript's integrated Gaussian tail bounds.
-/

open MeasureTheory Set
open scoped Interval

namespace DiffusionLower.Revision20261203

noncomputable def compactCutCenter (a B z : ℝ) : ℝ := min B (max a z)

theorem compactCutCenter_mem {a B z : ℝ} (hab : a ≤ B) :
    compactCutCenter a B z ∈ Icc a B :=
  ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩

theorem compactCutCenter_cross_nonneg {a B z u : ℝ}
    (hab : a ≤ B) (hu : u ∈ Icc a B) :
    0 ≤ (compactCutCenter a B z - z) * (u - compactCutCenter a B z) := by
  unfold compactCutCenter
  rcases le_or_gt z a with hza | haz
  · rw [max_eq_left hza, min_eq_right hab]
    exact mul_nonneg (sub_nonneg.mpr hza) (sub_nonneg.mpr hu.1)
  · rw [max_eq_right haz.le]
    rcases le_or_gt z B with hzB | hBz
    · simp [min_eq_right hzB]
    · rw [min_eq_left hBz.le]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hBz.le) (sub_nonpos.mpr hu.2)

private theorem normal_contraction_bound {v z u : ℝ} (hc : 0 ≤ (v-z)*(u-v)) :
    Real.exp ((u-v)^2 / 4) * compactNormal (z-u) ≤
      compactNormal (z - ((1/2) * u + v/2)) := by
  unfold compactNormal ProbabilityTheory.gaussianPDFReal
  norm_num only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm, ← Real.exp_add]
  gcongr
  nlinarith [sq_nonneg (u-v)]

private theorem weighted_interval_integrable {f : ℝ → ℝ} (hF : Continuous f)
    {a B : ℝ} (ha : 0 < a) (hab : a ≤ B) :
    IntervalIntegrable (fun u => f u / u) volume a B :=
  ContinuousOn.intervalIntegrable_of_Icc hab
    (hF.continuousOn.div continuousOn_id (fun _ hu => (ha.trans_le hu.1).ne'))

/-- Exponential moment of the actual reweighted conditional Gaussian; the
ratio of the reweighting factors contributes B/a. No interval length,
normalizing constant, or dependence on the observation is hidden. -/
theorem compact_tail_centered_exp_moment {a B z : ℝ} (ha : 0 < a) (hab : a ≤ B) :
    let v := compactCutCenter a B z
    (∫ u in a..B, Real.exp ((u-v)^2/4) * compactNormal (z-u) / u) ≤
      (2*B/a) * ∫ u in a..B, compactNormal (z-u) / u := by
  let v := compactCutCenter a B z
  let f := fun u : ℝ => compactNormal (z-u)
  have hv := compactCutCenter_mem (z := z) hab
  have hB : 0 < B := ha.trans_le hab
  have hf : Continuous f := compactNormal_continuous.comp (continuous_const.sub continuous_id)
  have hfI := hf.intervalIntegrable (μ := volume) a B
  have he : Continuous (fun u : ℝ => Real.exp ((u-v)^2/4) * f u) := by fun_prop
  have hC : Continuous (fun u : ℝ => f ((1/2)*u+v/2)) := by fun_prop
  have hC' := (hC.const_mul (1/a)).intervalIntegrable (μ := volume) a B
  have hraw : (∫ u in a..B, Real.exp ((u-v)^2/4) * f u / u) ≤
      ∫ u in a..B, (1/a) * f ((1/2)*u+v/2) := by
    apply intervalIntegral.integral_mono_on hab (weighted_interval_integrable he ha hab) hC'
    intro u hu
    have hu0 : 0 < u := ha.trans_le hu.1
    have hCnon : 0 ≤ f ((1/2)*u+v/2) := (compactNormal_pos _).le
    calc
      _ ≤ f ((1/2)*u+v/2) / u :=
        div_le_div_of_nonneg_right
          (normal_contraction_bound (compactCutCenter_cross_nonneg hab hu)) hu0.le
      _ ≤ f ((1/2)*u+v/2) / a := div_le_div_of_nonneg_left hCnon ha hu.1
      _ = _ := by ring
  have hInner : (∫ u in (1/2)*a+v/2..(1/2)*B+v/2, f u) ≤ ∫ u in a..B, f u :=
    intervalIntegral.integral_mono_interval
      (by linarith [hv.1]) (by linarith) (by linarith [hv.2])
      (Filter.Eventually.of_forall (fun u => (compactNormal_pos _).le)) hfI
  have hLower : (∫ u in a..B, f u) ≤ B * ∫ u in a..B, f u / u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hfI
      ((weighted_interval_integrable hf ha hab).const_mul B)
    intro u hu
    have hu0 : 0 < u := ha.trans_le hu.1
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hu0).2 (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu.2 (compactNormal_pos _).le)
  calc
    _ ≤ ∫ u in a..B, (1/a) * f ((1/2)*u+v/2) := hraw
    _ = (2/a) * ∫ u in (1/2)*a+v/2..(1/2)*B+v/2, f u := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_add f (show (1:ℝ)/2 ≠ 0 by norm_num)]
      simp [smul_eq_mul]
      ring
    _ ≤ (2/a) * ∫ u in a..B, f u := mul_le_mul_of_nonneg_left hInner (by positivity)
    _ ≤ (2/a) * (B * ∫ u in a..B, f u / u) := mul_le_mul_of_nonneg_left hLower (by positivity)
    _ = _ := by ring

/-- The manuscript's logarithmic bound on the conditional tail's second
moment about the projection of the observation, in unnormalized integral
form. It uses exp(x) ≥ 1+x rather than an extra Jensen hypothesis. -/
theorem compact_tail_centered_second_moment {a B z : ℝ} (ha : 0 < a) (hab : a ≤ B) :
    let v := compactCutCenter a B z
    (∫ u in a..B, (u-v)^2 * compactNormal (z-u) / u) ≤
      4 * Real.log (2*B/a) * ∫ u in a..B, compactNormal (z-u) / u := by
  let v := compactCutCenter a B z
  let q := 2*B/a
  let f := fun u : ℝ => compactNormal (z-u) / u
  have hB : 0 < B := ha.trans_le hab
  have hq : 0 < q := by unfold q; positivity
  have hk : Continuous (fun u : ℝ => compactNormal (z-u)) :=
    compactNormal_continuous.comp (continuous_const.sub continuous_id)
  have hf : IntervalIntegrable f volume a B := weighted_interval_integrable hk ha hab
  have hF : Continuous (fun u : ℝ => (u-v)^2 * compactNormal (z-u)) := by fun_prop
  have hE : Continuous (fun u : ℝ => Real.exp ((u-v)^2/4) * compactNormal (z-u)) := by fun_prop
  have hfi := weighted_interval_integrable hF ha hab
  have hei := weighted_interval_integrable hE ha hab
  let C := 4*(Real.log q - 1)
  let A := ∫ u in a..B, f u
  let E := ∫ u in a..B, Real.exp ((u-v)^2/4) * compactNormal (z-u) / u
  have hPoint (u : ℝ) : (u-v)^2 ≤ C + (4/q) * Real.exp ((u-v)^2/4) := by
    have he := Real.add_one_le_exp ((u-v)^2/4 - Real.log q)
    rw [Real.exp_sub, Real.exp_log hq] at he
    unfold C
    rw [show 4 / q * Real.exp ((u-v)^2/4) = 4 * (Real.exp ((u-v)^2/4) / q) by ring]
    linarith
  have hMon : (∫ u in a..B, (u-v)^2 * compactNormal (z-u) / u) ≤ C*A + (4/q)*E := by
    unfold A E
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hf.const_mul C) (hei.const_mul (4/q))]
    refine intervalIntegral.integral_mono_on hab hfi ((hf.const_mul C).add (hei.const_mul (4/q)))
      (fun u hu => ?_)
    have hf0 : 0 ≤ f u := div_nonneg (compactNormal_pos _).le (ha.trans_le hu.1).le
    have hP := mul_le_mul_of_nonneg_right (hPoint u) hf0
    simpa only [f, add_mul, mul_div_assoc, mul_assoc] using hP
  have hqE : E ≤ q*A := compact_tail_centered_exp_moment ha hab
  calc
    _ ≤ C*A + (4/q)*E := hMon
    _ ≤ C*A + (4/q)*(q*A) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hqE (by positivity))
    _ = _ := by
      unfold C q A f at *
      field_simp
      ring

private theorem compactNormal_likelihood (z u : ℝ) :
    compactNormal (z-u) = compactNormal z * Real.exp (z*u-u^2/2) := by
  unfold compactNormal ProbabilityTheory.gaussianPDFReal
  norm_num only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The genuine one-dimensional Gaussian likelihood of the actual compact
tail dominates the atom likelihood when the projected observation is large. -/
theorem compact_tail_likelihood_lower {a B b z : ℝ} (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b)
    (hv_a : 2*a < compactCutCenter a B z) :
    compactNormal z * (b/4) * Real.exp ((compactCutCenter a B z)^2/4) ≤
      compactTail a B b z := by
  let v := compactCutCenter a B z
  have hV : v ∈ Icc a B := compactCutCenter_mem hab
  have hv0 : 0 < v := ha.trans_le hV.1
  have hz : v ≤ z := by
    have haz : a < z := by
      by_contra! haz
      have he : v = a := by simp [v, compactCutCenter, max_eq_left haz, min_eq_right hab]
      linarith
    exact (min_le_right B (max a z)).trans_eq (max_eq_right haz.le)
  let kernel := fun u : ℝ => compactNormal (z-u) / u
  have hc : Continuous fun u : ℝ => compactNormal (z-u) :=
    compactNormal_continuous.comp (continuous_const.sub continuous_id)
  have hFI : IntervalIntegrable kernel volume a B := weighted_interval_integrable hc ha hab
  have hSub : (∫ u in v/2..3*v/4, kernel u) ≤ ∫ u in a..B, kernel u := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith [hV.2]) ?_ hFI
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact Filter.Eventually.of_forall fun u hu =>
      div_nonneg (compactNormal_pos _).le (ha.trans hu.1).le
  let L := compactNormal z * Real.exp (v^2/4) / v
  have hSmall : L * (v/4) ≤ ∫ u in v/2..3*v/4, kernel u := by
    have hd : v/2 ≤ 3*v/4 := by linarith
    have ha' : 0 < v/2 := by positivity
    have H : (∫ _ in v/2..3*v/4, L) ≤ ∫ u in v/2..3*v/4, kernel u := by
      refine intervalIntegral.integral_mono_on hd intervalIntegrable_const
        (weighted_interval_integrable hc ha' hd) ?_
      intro u hu
      have hu0 : 0 < u := ha'.trans_le hu.1
      have huv : u ≤ v := by linarith [hu.2]
      have hAlg : v ^ 2 / 4 ≤ z*u-u^2/2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hz) hu0.le,
          mul_nonneg (sub_nonneg.mpr hu.1) (show 0 ≤ v-u/2 by linarith),
          mul_nonneg hv0.le (show 0 ≤ v-u by linarith)]
      have hm : compactNormal z * Real.exp (v^2/4) ≤ compactNormal (z-u) := by
        rw [compactNormal_likelihood]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hAlg) (compactNormal_pos _).le
      calc
        L ≤ (compactNormal z * Real.exp (v^2/4)) / u :=
          div_le_div_of_nonneg_left (mul_nonneg (compactNormal_pos _).le (Real.exp_pos _).le) hu0 huv
        _ ≤ _ := div_le_div_of_nonneg_right hm hu0.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at H
    have hEq : (3*v/4-v/2)*L = L*(v/4) := by ring
    rwa [hEq] at H
  have hL : L*(v/4) = compactNormal z * Real.exp (v^2/4) / 4 := by
    unfold L
    field_simp [hv0.ne']
  rw [hL] at hSmall
  change _ ≤ b * ∫ u in a..B, kernel u
  have h := mul_le_mul_of_nonneg_left (hSmall.trans hSub) hb
  convert h using 1
  ring

/-- Atom–tail cross term in the true posterior: beyond twice the left
cutoff the odd likelihood estimate makes the atom exponentially unlikely. -/
theorem compact_posterior_cross {a B b β z k : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hk : 0 ≤ k) (hb : Real.exp (-k) ≤ b) :
    let v := compactCutCenter a B z
    let p := compactPosterior a B b β z
    (1-p)*v^2 ≤ 32 + 4*a^2 + 8*k := by
  let v := compactCutCenter a B z
  let p := compactPosterior a B b β z
  have hb0 : 0 ≤ b := (Real.exp_pos _).le.trans hb
  have hp := compactPosterior_bounds ha hab hb0 hβ1 z
  have hV : v ∈ Icc a B := compactCutCenter_mem hab
  have hv0 : 0 ≤ v := (ha.trans_le hV.1).le
  have hS : (1-p)*v^2 ≤ v^2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show 1-p ≤ 1 by linarith [hp.1]) (sq_nonneg v)
  rcases le_or_gt v (2*a) with hva | hav
  · have hs : v^2 ≤ (2*a)^2 := (sq_le_sq₀ hv0 (by positivity)).2 hva
    linarith [hS, hs]
  rcases lt_or_ge (v^2) (8*k) with hvk | hkv
  · nlinarith [hS, hvk, sq_nonneg a]
  have hL := compact_tail_likelihood_lower ha hab hb0 hav
  let g := compactBase a B b β z
  let F := compactTail a B b z
  have hg : 0 < g := compactBase_pos ha hab hb0 hβ1 z
  have hA : 1-p = ((1-β)*compactNormal z)/g := by
    change 1-F/g = _
    field_simp [hg.ne']
    unfold g F compactBase
    ring
  have hcoef : 0 ≤ (b/4)*Real.exp (v^2/4) := by positivity
  have hOdds : (1-p)*((b/4)*Real.exp (v^2/4)) ≤ p := by
    rw [hA, div_mul_eq_mul_div]
    change ((1-β)*compactNormal z) * ((b/4)*Real.exp (v^2/4)) / g ≤ F/g
    apply div_le_div_of_nonneg_right _ hg.le
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 1-β ≤ 1 by linarith) (compactNormal_pos z).le) hcoef
    calc
      _ ≤ (1*compactNormal z) * ((b/4)*Real.exp (v^2/4)) := hw
      _ ≤ _ := by simpa only [one_mul, mul_assoc] using hL
  have hH : (1-p) * (Real.exp (v^2/4-k)/4) ≤ 1 := by
    calc
      _ ≤ (1-p)*((b/4)*Real.exp (v^2/4)) := by
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp.2)
        rw [sub_eq_add_neg, Real.exp_add]
        have H := mul_le_mul_of_nonneg_left hb (Real.exp_pos (v^2/4)).le
        linarith
      _ ≤ 1 := hOdds.trans hp.2
  have hH' : 1-p ≤ 4 * Real.exp (-(v^2/4-k)) := by
    have hpos : 0 < Real.exp (v^2/4-k)/4 := by positivity
    have H := (le_div_iff₀ hpos).2 hH
    rw [Real.exp_neg]
    convert H using 1
    field_simp
  have hH'' : 1-p ≤ 4*Real.exp (-(v^2/8)) := hH'.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  have hExp : v^2 * Real.exp (-(v^2/8)) ≤ 8 := by
    have he := Real.add_one_le_exp (v^2/8)
    -- Bound x e^{-x} by one using x ≤ e^x.
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hl := mul_le_mul_of_nonneg_right hH'' (sq_nonneg v)
  nlinarith [hl, hExp, sq_nonneg a]

/-- The actual posterior mean-square prediction loss about p*v, for the
posterior mixture of the atom at zero and the reweighted Gaussian compact
tail. In particular the posterior variance is no larger than this bound. -/
theorem compact_posterior_square_prediction {a B b β z k : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hk : 0 ≤ k) (hb : Real.exp (-k) ≤ b) :
    let v := compactCutCenter a B z
    let p := compactPosterior a B b β z
    (1-p)*(p*v)^2 + (b / compactBase a B b β z) *
      (∫ u in a..B, (u-p*v)^2 * compactNormal (z-u) / u) ≤
      8 * Real.log (2*B/a) + 32 + 4*a^2 + 8*k := by
  let v := compactCutCenter a B z
  let p := compactPosterior a B b β z
  let g := compactBase a B b β z
  let kernel := fun u : ℝ => compactNormal (z-u) / u
  let A := ∫ u in a..B, kernel u
  let L := 4 * Real.log (2*B/a)
  let Q := ∫ u in a..B, (u-v)^2 * compactNormal (z-u) / u
  let W := ∫ u in a..B, (u-p*v)^2 * compactNormal (z-u) / u
  have hb0 : 0 ≤ b := (Real.exp_pos _).le.trans hb
  have hg : 0 < g := compactBase_pos ha hab hb0 hβ1 z
  have hp : 0 ≤ p ∧ p ≤ 1 := compactPosterior_bounds ha hab hb0 hβ1 z
  have hPnorm : (b/g)*A = p := by
    change (b/g)*A = (b*A)/g
    ring
  have hL0 : 0 ≤ L := by
    have hR : 1 ≤ 2*B/a := (le_div_iff₀ ha).2 (by linarith)
    exact mul_nonneg (by norm_num) (Real.log_nonneg hR)
  have hK : Continuous (fun u : ℝ => compactNormal (z-u)) :=
    compactNormal_continuous.comp (continuous_const.sub continuous_id)
  have hA := weighted_interval_integrable hK ha hab
  have hQ : IntervalIntegrable (fun u => (u-v)^2 * compactNormal (z-u) / u)
     volume a B := weighted_interval_integrable (by fun_prop) ha hab
  have hW : IntervalIntegrable (fun u => (u-p*v)^2 * compactNormal (z-u) / u)
     volume a B := weighted_interval_integrable (by fun_prop) ha hab
  have H : W ≤ 2*Q + 2*((1-p)*v)^2*A := by
    unfold W Q A
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hQ.const_mul 2) (hA.const_mul _)]
    refine intervalIntegral.integral_mono_on hab hW ((hQ.const_mul 2).add (hA.const_mul _)) ?_
    intro u hu
    have hI : (u-p*v)^2 ≤ 2*(u-v)^2 + 2*((1-p)*v)^2 := by
      nlinarith [sq_nonneg ((u-v)-(1-p)*v)]
    have hz : 0 ≤ kernel u := div_nonneg (compactNormal_pos _).le (ha.trans_le hu.1).le
    simpa only [kernel, add_mul, mul_div_assoc, mul_assoc] using
      mul_le_mul_of_nonneg_right hI hz
  have hQb : Q ≤ L*A := compact_tail_centered_second_moment ha hab
  have hWB : (b/g)*W ≤ 2*p*L + 2*((1-p)*v)^2*p := by
    have hw := mul_le_mul_of_nonneg_left
      (H.trans (add_le_add (mul_le_mul_of_nonneg_left hQb (by norm_num : 0 ≤ (2:ℝ))) le_rfl))
      (div_nonneg hb0 hg.le)
    calc
      _ ≤ (b/g)*(2*(L*A) + 2*((1-p)*v)^2*A) := hw
      _ = 2*((b/g)*A)*L + 2*((1-p)*v)^2*((b/g)*A) := by ring
      _ = _ := by rw [hPnorm]
  have hCross : (1-p)*v^2 ≤ 32 + 4*a^2 + 8*k :=
    compact_posterior_cross ha hab hβ0 hβ1 hk hb
  have hC : (1-p)*(p*v)^2 + 2*((1-p)*v)^2*p ≤ (1-p)*v^2 := by
    have ha' : 2*p-p^2 ≤ 1 := by nlinarith [sq_nonneg (p-1)]
    calc
      _ = ((1-p)*v^2)*(2*p-p^2) := by ring
      _ ≤ ((1-p)*v^2)*1 := mul_le_mul_of_nonneg_left ha'
        (mul_nonneg (sub_nonneg.mpr hp.2) (sq_nonneg _))
      _ = _ := mul_one _
  have hLP : 2*p*L ≤ 2*L := by
    nlinarith [mul_le_mul_of_nonneg_right hp.2 hL0]
  change (1-p)*(p*v)^2 + (b/g)*W ≤ _
  nlinarith [hWB, hCross, hC, hLP]

end DiffusionLower.Revision20261203
