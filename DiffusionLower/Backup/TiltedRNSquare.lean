import DiffusionLower.Backup.BoundedTilt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The actual RN square under a common bounded tilt

The exact G1 statement and weighted variance proof were independently reviewed
by `backup_source` and released by the coordinator on 2026-10-17; see
`BACKUP-GAUSSIAN-TILT-CONTRACT.md`. All finite real conversions below follow
proved integrability; the RN derivative is the actual Mathlib derivative.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {Ω : Type*} [MeasurableSpace Ω]

def rnSquare (p q : Measure Ω) : ℝ≥0∞ := ∫⁻ x, (p.rnDeriv q x)^2 ∂q

theorem integrable_rnReal_sq (p q : Measure Ω) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hfin : rnSquare p q ≠ ∞) :
    Integrable (fun x => (p.rnDeriv q x).toReal^2) q := by
  simpa only [ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top
    ((Measure.measurable_rnDeriv p q).pow_const 2).aemeasurable hfin

theorem integral_rnReal_sq (p q : Measure Ω) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] :
    (∫ x, (p.rnDeriv q x).toReal^2 ∂q) = (rnSquare p q).toReal := by
  have ht : ∀ᵐ x ∂q, (p.rnDeriv q x)^2 < ∞ := by
    filter_upwards [p.rnDeriv_lt_top q] with x hx
    exact ENNReal.pow_lt_top hx
  simpa only [rnSquare, ENNReal.toReal_pow] using integral_toReal
    ((Measure.measurable_rnDeriv p q).pow_const 2).aemeasurable ht

theorem rnSquare_ne_top_of_integrable (p q : Measure Ω) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hi : Integrable (fun x => (p.rnDeriv q x).toReal^2) q) :
    rnSquare p q ≠ ∞ := by
  apply (integrable_toReal_iff ((Measure.measurable_rnDeriv p q).pow_const 2).aemeasurable
    (by filter_upwards [p.rnDeriv_lt_top q] with x hx; exact (ENNReal.pow_lt_top hx).ne)).mp
  simpa only [ENNReal.toReal_pow] using hi

theorem bounded_exp_normalizer (p : Measure Ω) [IsProbabilityMeasure p]
    {h : Ω → ℝ} (hh : Measurable h) {B : ℝ} (hb : ∀ x, |h x| ≤ B) :
    Real.exp (-B) ≤ (∫ x, Real.exp (h x) ∂p) ∧
      (∫ x, Real.exp (h x) ∂p) ≤ Real.exp B := by
  have hi := integrable_exp_of_abs_bounded p hh hb
  constructor
  · simpa using integral_mono (integrable_const (Real.exp (-B))) hi
      (fun x => Real.exp_le_exp.mpr (abs_le.mp (hb x)).1)
  · simpa using integral_mono hi (integrable_const (Real.exp B))
      (fun x => Real.exp_le_exp.mpr (abs_le.mp (hb x)).2)

theorem toReal_rnDeriv_common_tilt (p q : Measure Ω) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {h : Ω → ℝ} (hh : Measurable h)
    (hp : Integrable (fun x => Real.exp (h x)) p)
    (hq : Integrable (fun x => Real.exp (h x)) q) :
    (fun x => ((p.tilted h).rnDeriv (q.tilted h) x).toReal) =ᵐ[q]
      fun x => ((∫ x, Real.exp (h x) ∂q)/(∫ x, Real.exp (h x) ∂p))*
        (p.rnDeriv q x).toReal := by
  have _ := hp
  let := isProbabilityMeasure_tilted hq
  filter_upwards [toReal_rnDeriv_tilted_right (p.tilted h) q hq,
    toReal_rnDeriv_tilted_left p hh.aemeasurable] with x hx hy
  rw [hx,hy,Real.exp_neg]
  field_simp

/-- The same bounded potential preserves the vanishing RN-square discrepancy. -/
theorem rnSquare_common_tilt (p q : Measure Ω) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hpq : p ≪ q) (_hqp : q ≪ p)
    {h : Ω → ℝ} (hh : Measurable h) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, |h x| ≤ B) (hfin : rnSquare p q ≠ ∞) :
    p.tilted h ≪ q.tilted h ∧ rnSquare (p.tilted h) (q.tilted h) ≠ ∞ ∧
      (rnSquare (p.tilted h) (q.tilted h)).toReal ≤
        1+Real.exp (4*B)*((rnSquare p q).toReal-1) := by
  have hp := integrable_exp_of_abs_bounded p hh hb
  have hq := integrable_exp_of_abs_bounded q hh hb
  let := isProbabilityMeasure_tilted hp
  let := isProbabilityMeasure_tilted hq
  have hac : p.tilted h ≪ q.tilted h :=
    (tilted_absolutelyContinuous p h).trans (hpq.trans (absolutelyContinuous_tilted hq))
  let r : Ω → ℝ := fun x => (p.rnDeriv q x).toReal
  let w : Ω → ℝ := fun x => Real.exp (h x)
  let Zp : ℝ := ∫ x, w x ∂p
  let Zq : ℝ := ∫ x, w x ∂q
  have hZp : 0 < Zp := integral_exp_pos hp
  have hZq : 0 < Zq := integral_exp_pos hq
  have _ := hB
  have hr : Integrable r q := Measure.integrable_toReal_rnDeriv
  have hr2 : Integrable (fun x => r x^2) q := integrable_rnReal_sq p q hfin
  have hw : AEStronglyMeasurable w q := hh.exp.aestronglyMeasurable
  have hwbound : ∀ᵐ x ∂q, ‖w x‖ ≤ Real.exp B := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hb x)).2
  have hwr := hr.bdd_mul hw hwbound
  have hwr2 := hr2.bdd_mul hw hwbound
  have hwrint : (∫ x, w x*r x ∂q)=Zp := by
    have := integral_toReal_rnDeriv_mul hpq (f := w)
    simpa only [mul_comm] using this
  have hrint : (∫ x, r x ∂q)=1 := by simpa using Measure.integral_toReal_rnDeriv hpq
  have hsq : Integrable (fun x => (r x-1)^2) q := by
    convert (hr2.sub (hr.const_mul 2)).add (integrable_const 1) using 1
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hwsq := hsq.bdd_mul hw hwbound
  have hI : (∫ x, w x*(r x-1)^2 ∂q) =
      (∫ x, w x*r x^2 ∂q)-2*Zp+Zq := by
    have he : (fun x => w x*(r x-1)^2) =
        fun x => w x*r x^2-2*(w x*r x)+w x := by funext x; ring
    rw [he]
    have hiw : Integrable w q := hq
    have his : Integrable (fun x => w x*r x^2-2*(w x*r x)) q := hwr2.sub (hwr.const_mul 2)
    rw [integral_add his hiw, integral_sub hwr2 (hwr.const_mul 2),integral_const_mul,hwrint]
  have hR : (∫ x, (r x-1)^2 ∂q)=(rnSquare p q).toReal-1 := by
    have he : (fun x => (r x-1)^2) = fun x => r x^2-2*r x+1 := by funext x; ring
    rw [he]
    have his : Integrable (fun x => r x^2-2*r x) q := hr2.sub (hr.const_mul 2)
    rw [integral_add his (integrable_const 1),
      integral_sub hr2 (hr.const_mul 2),integral_const_mul,hrint]
    simp only [integral_const,probReal_univ,one_smul]
    rw [show (∫ x, r x^2 ∂q)=(rnSquare p q).toReal from integral_rnReal_sq p q]
    ring
  have hM : 0 ≤ (rnSquare p q).toReal-1 := by
    rw [← hR]; exact integral_nonneg fun x => sq_nonneg _
  have hweight : (∫ x, w x*r x^2 ∂q)-2*Zp+Zq ≤
      Real.exp B*((rnSquare p q).toReal-1) := by
    rw [← hI,← hR,← integral_const_mul]
    apply integral_mono hwsq (hsq.const_mul _)
    intro x
    change w x*(r x-1)^2 ≤ Real.exp B*(r x-1)^2
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hb x)).2) (sq_nonneg _)
  have hratio := toReal_rnDeriv_common_tilt p q hh hp hq
  have hratio' : (fun x => ((p.tilted h).rnDeriv (q.tilted h) x).toReal) =ᵐ[q.tilted h]
      (fun x => Zq/Zp*r x) := (tilted_absolutelyContinuous q h).ae_le hratio
  have hit : Integrable (fun x => ((p.tilted h).rnDeriv (q.tilted h) x).toReal^2)
      (q.tilted h) := by
    have hi : Integrable (fun x => (Zq/Zp*r x)^2) (q.tilted h) := by
      apply (integrable_tilted_iff hq _).mpr
      convert hwr2.const_mul ((Zq/Zp)^2) using 1
      ext x
      simp only [smul_eq_mul]
      ring
    exact hi.congr (hratio'.fun_comp fun a : ℝ => a^2).symm
  have htfin := rnSquare_ne_top_of_integrable (p.tilted h) (q.tilted h) hit
  have htval : (rnSquare (p.tilted h) (q.tilted h)).toReal =
      (Zq/Zp^2)*(∫ x, w x*r x^2 ∂q) := by
    rw [← integral_rnReal_sq]
    have heq : (fun x => ((p.tilted h).rnDeriv (q.tilted h) x).toReal^2) =ᵐ[q.tilted h]
        (fun x => (Zq/Zp*r x)^2) := by
      filter_upwards [hratio'] with x hx
      rw [hx]
    rw [integral_congr_ae heq,integral_tilted]
    simp only [smul_eq_mul]
    have he : (fun x => w x/Zq*(Zq/Zp*r x)^2) =
        fun x => (Zq/Zp^2)*(w x*r x^2) := by
      funext x
      field_simp
    change (∫ x, w x/Zq*(Zq/Zp*r x)^2 ∂q)=_
    rw [he,integral_const_mul]
  have hnp := bounded_exp_normalizer p hh hb
  have hnq := bounded_exp_normalizer q hh hb
  have hc : Zq/Zp^2 ≤ Real.exp (3*B) := by
    have hden : Real.exp (-B)^2 ≤ Zp^2 := sq_le_sq₀ (Real.exp_pos _).le hZp.le |>.mpr hnp.1
    have he : Real.exp B/(Real.exp (-B)^2)=Real.exp (3*B) := by
      rw [← Real.exp_nat_mul,← Real.exp_sub]; congr 1; norm_num; ring
    rw [← he]
    exact div_le_div₀ (Real.exp_pos B).le hnq.2 (by positivity) hden
  refine ⟨hac,htfin,?_⟩
  rw [htval]
  have hv : (∫ x, w x*r x^2 ∂q)-Zp^2/Zq ≤
      (∫ x, w x*r x^2 ∂q)-2*Zp+Zq := by
    have hs := sq_nonneg (Zp-Zq)
    have hd := (le_div_iff₀ hZq).mpr (show (2*Zp-Zq)*Zq ≤ Zp^2 by nlinarith)
    linarith
  have hc0 : 0 ≤ Zq/Zp^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hv.trans hweight) hc0
  have hlast := mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos B).le hM)
  have he : Real.exp (3*B)*Real.exp B=Real.exp (4*B) := by rw [← Real.exp_add]; congr 1; ring
  have hcancel : (Zq/Zp^2)*(Zp^2/Zq)=1 := by field_simp
  have hlast' : (Zq/Zp^2)*(Real.exp B*((rnSquare p q).toReal-1)) ≤
      Real.exp (4*B)*((rnSquare p q).toReal-1) := by
    calc
      _ ≤ Real.exp (3*B)*(Real.exp B*((rnSquare p q).toReal-1)) := hlast
      _ = _ := by rw [← mul_assoc,he]
  nlinarith

theorem one_add_mul_exp_sub_le {c A : ℝ} (hc : 1 ≤ c) (_hA : 0 ≤ A) :
    1+c*(Real.exp A-1) ≤ Real.exp (c*A) := by
  have hh := one_add_mul_self_le_rpow_one_add
    (s := Real.exp A-1) (by linarith [Real.exp_pos A]) hc
  simp only [add_sub_cancel] at hh
  rw [← Real.exp_mul] at hh
  simpa only [mul_comm A c] using hh

/-- Exponential RN-square budgets remain exponential, with no additive floor. -/
theorem rnSquare_common_tilt_le_exp (p q : Measure Ω) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hpq : p ≪ q) (hqp : q ≪ p)
    {h : Ω → ℝ} (hh : Measurable h) {B A : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, |h x| ≤ B) (hA : 0 ≤ A)
    (hR : rnSquare p q ≤ ENNReal.ofReal (Real.exp A)) :
    p.tilted h ≪ q.tilted h ∧
      rnSquare (p.tilted h) (q.tilted h) ≤
        ENNReal.ofReal (Real.exp (Real.exp (4*B)*A)) := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
  obtain ⟨hac,htfin,ht⟩ := rnSquare_common_tilt p q hpq hqp hh hB hb hfin
  have hp := integrable_exp_of_abs_bounded p hh hb
  have hq := integrable_exp_of_abs_bounded q hh hb
  let := isProbabilityMeasure_tilted hp
  let := isProbabilityMeasure_tilted hq
  refine ⟨hac,(ENNReal.toReal_le_toReal htfin ENNReal.ofReal_ne_top).mp ?_⟩
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  have hc : 1 ≤ Real.exp (4*B) := Real.one_le_exp_iff.mpr (by positivity)
  exact ht.trans ((by nlinarith [Real.exp_pos (4*B)] :
    1+Real.exp (4*B)*((rnSquare p q).toReal-1) ≤
      1+Real.exp (4*B)*(Real.exp A-1)).trans (one_add_mul_exp_sub_le hc hA))

end DiffusionLower.Backup
