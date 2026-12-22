import SqrtDiffusion.Corrector.NovemberOverflowMoment
import SqrtDiffusion.CurrentUpper.ClippingPathMoment
import SqrtDiffusion.Corrector.NovemberGaussianResidual

/-! Exact fourth overflow moment from the proved source Lp drift bound. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Corrector.November
open scoped ENNReal

theorem fourthOverflow_le_rpow {R r p : ℝ} (hR : 0<R) (hr : 0≤r) (hp : 4≤p) :
    (max (r-R) 0)^4≤r^p/R^(p-4) := by
  by_cases h : r≤R
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact (by norm_num : (0:ℝ)^4=0).trans_le (div_nonneg (Real.rpow_nonneg hr _) (Real.rpow_nonneg hR.le _))
  · have hlt:=lt_of_not_ge h
    have hrp:=lt_trans hR hlt
    have hPow : 0<R^(p-4):=Real.rpow_pos_of_pos hR _
    rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    apply (le_div_iff₀ hPow).mpr
    have ha : (r-R)^4≤r^4:=pow_le_pow_left₀ (sub_nonneg.mpr hlt.le) (sub_le_self _ hR.le) 4
    have hb : R^(p-4)≤r^(p-4):=Real.rpow_le_rpow hR.le hlt.le (sub_nonneg.mpr hp)
    calc
      _≤r^4*r^(p-4):=mul_le_mul ha hb hPow.le (by positivity)
      _=r^p := by rw [← Real.rpow_natCast r 4,← Real.rpow_add hrp]; congr 1; ring

theorem fourthOverflow_scale_sixteen {R p : ℝ} (hR : 0<R) :
    (R/16)^p/R^(p-4)=R^4*(16:ℝ)^(-p) := by
  rw [Real.div_rpow hR.le (by norm_num),Real.rpow_sub hR,Real.rpow_ofNat R 4,
    Real.rpow_neg (by norm_num)]
  have h1:=(Real.rpow_pos_of_pos hR p).ne'
  have h2:=(Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<16) p).ne'
  field_simp

theorem fourthOverflow_moment {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {R p : ℝ} (hR : 0<R) (hp : 4≤p)
    (g : Ω → V) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hb : lpNorm g (ENNReal.ofReal p) μ≤R/16) :
    Integrable (fun w => (max (‖g w‖-R) 0)^4) μ ∧
      (∫ w,(max (‖g w‖-R) 0)^4 ∂μ)≤R^4*(16:ℝ)^(-p) := by
  have hmoment:=moment_of_lpNorm_le μ (by linarith only [hp] : 0<p) g hg hb
  have hm : AEStronglyMeasurable (fun w => (max (‖g w‖-R) 0)^4) μ:=
    (((hg.aestronglyMeasurable.norm.aemeasurable.sub_const R).max aemeasurable_const).pow_const 4).aestronglyMeasurable
  have hu : Integrable (fun w => ‖g w‖^p/R^(p-4)) μ:=hmoment.1.div_const _
  have hpt (w : Ω) : (max (‖g w‖-R) 0)^4≤‖g w‖^p/R^(p-4):=
    fourthOverflow_le_rpow hR (norm_nonneg _) hp
  have hi : Integrable (fun w => (max (‖g w‖-R) 0)^4) μ:=
    hu.mono' hm (.of_forall fun w => by rw [Real.norm_of_nonneg (by positivity : 0≤(max (‖g w‖-R) 0)^4)]; exact hpt w)
  refine ⟨hi,?_⟩
  calc
    _≤∫ w,‖g w‖^p/R^(p-4) ∂μ:=integral_mono hi hu hpt
    _≤(R/16)^p/R^(p-4) := by
      rw [integral_div]
      exact div_le_div_of_nonneg_right hmoment.2 (Real.rpow_nonneg hR.le _)
    _=R^4*(16:ℝ)^(-p):=fourthOverflow_scale_sixteen hR

end SqrtDiffusion.CurrentUpper
