import SqrtDiffusion.Oracle.EstimateLikelihood
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Literal radial clipping in the November path-law layer. The variational
and nonexpansiveness proofs are factored from the prior CorrectorV3
comparison, without importing the older executable algorithm. -/

open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def radialClip (R : ℝ) (v : E) : E :=
  if ‖v‖ ≤ R then v else (R/‖v‖) • v

@[simp] theorem radialClip_of_norm_le {R : ℝ} {v : E} (hv : ‖v‖ ≤ R) :
    radialClip R v = v := ite_eq_left hv

theorem radialClip_of_norm_gt {R : ℝ} {v : E} (hv : R < ‖v‖) :
    radialClip R v = (R/‖v‖) • v := ite_eq_right (not_le.mpr hv)

theorem norm_radialClip_le {R : ℝ} (hR : 0 ≤ R) (v : E) : ‖radialClip R v‖ ≤ R := by
  by_cases hv : ‖v‖ ≤ R
  · simpa only [radialClip_of_norm_le hv] using hv
  · rw [radialClip,ite_eq_right hv,norm_smul_of_nonneg (div_nonneg hR (norm_nonneg v))]
    exact (div_mul_cancel₀ _ (ne_of_gt (lt_of_le_of_lt hR (lt_of_not_ge hv)))).le

theorem norm_sub_radialClip {R : ℝ} (hR : 0 ≤ R) (v : E) :
    ‖v-radialClip R v‖ = max (‖v‖-R) 0 := by
  by_cases hv : ‖v‖ ≤ R
  · rw [radialClip_of_norm_le hv,sub_self,norm_zero,max_eq_right (sub_nonpos.mpr hv)]
  · have hlt := lt_of_not_ge hv
    have hpos := hR.trans_lt hlt
    have hh : 0 ≤ 1-R/‖v‖ := sub_nonneg.mpr ((div_le_one hpos).mpr hlt.le)
    rw [radialClip_of_norm_gt hlt,show v-(R/‖v‖) • v = (1-R/‖v‖) • v by
      rw [sub_smul,one_smul], norm_smul_of_nonneg hh, max_eq_left (sub_nonneg.mpr hlt.le),
      sub_mul,one_mul,div_mul_cancel₀ _ hpos.ne']

theorem measurable_radialClip {A : Type*} [MeasurableSpace A] {R : A → ℝ} {v : A → E}
    (hR : Measurable R) (hv : Measurable v) :
    Measurable (fun w => radialClip (R w) (v w)) :=
  hv.ite (measurableSet_le hv.norm hR) ((hR.div hv.norm).smul hv)

/-- Variational characterization proved for the literal radial clipping formula. -/
theorem radialClip_variational {R : ℝ} (hR : 0 ≤ R) (v q : E) (hq : ‖q‖ ≤ R) :
    ⟪v - radialClip R v, q - radialClip R v⟫_ℝ ≤ 0 := by
  by_cases hv : ‖v‖ ≤ R
  · simp [radialClip_of_norm_le hv]
  have hn : 0 < ‖v‖ := lt_of_le_of_lt hR (lt_of_not_ge hv)
  have ha : 0 ≤ 1 - R / ‖v‖ := by
    apply sub_nonneg.mpr
    exact (div_le_one hn).mpr (le_of_not_ge hv)
  have hc : ⟪v, q⟫_ℝ ≤ ‖v‖ * R :=
    (real_inner_le_norm v q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg v))
  have he : (R / ‖v‖) * ‖v‖ ^ 2 = ‖v‖ * R := by
    field_simp
  rw [radialClip_of_norm_gt (lt_of_not_ge hv)]
  calc
    _ = (1 - R / ‖v‖) * (⟪v, q⟫_ℝ - R / ‖v‖ * ‖v‖ ^ 2) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (by rw [he]; linarith)

/-- Sharp nonexpansivity, with no assumption on either input. -/
theorem norm_radialClip_sub_le {R : ℝ} (hR : 0 ≤ R) (v w : E) :
    ‖radialClip R v - radialClip R w‖ ≤ ‖v - w‖ := by
  let p := radialClip R v
  let q := radialClip R w
  have h1 := radialClip_variational hR v q (norm_radialClip_le hR w)
  have h2 := radialClip_variational hR w p (norm_radialClip_le hR v)
  have hp : 0 ≤ ⟪v-p, p-q⟫_ℝ := by
    have he : q-p = -(p-q) := by abel
    change ⟪v-p, q-p⟫_ℝ ≤ 0 at h1
    rw [he, inner_neg_right] at h1
    linarith
  have hm : ‖p-q‖^2 ≤ ⟪v-w,p-q⟫_ℝ := by
    have he : v-w = (v-p)+(p-q)-(w-q) := by abel
    rw [he, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
    change ⟪w-q,p-q⟫_ℝ ≤ 0 at h2
    linarith
  have hc := real_inner_le_norm (v-w) (p-q)
  have hn := norm_nonneg (p-q)
  have hw := norm_nonneg (v-w)
  change ‖p-q‖ ≤ ‖v-w‖
  nlinarith

theorem norm_radialClip_sub_le_two_mul {R : ℝ} (hR : 0 ≤ R) (v w : E) :
    ‖radialClip R v - radialClip R w‖ ≤ 2*R := by
  exact (norm_sub_le _ _).trans ((add_le_add
    (norm_radialClip_le hR v) (norm_radialClip_le hR w)).trans_eq (by ring))

end SqrtDiffusion.Corrector.November
