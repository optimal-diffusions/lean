import SqrtDiffusion.November.CorrectedDriverFullNoiseTail
import SqrtDiffusion.November.RebuiltPathData

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η δ d q t : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

theorem extended_channel_marginal (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (hab : a≤b) (r : ℝ) (hr : r∈Icc a b) :
    ((outputLaw π₀ a).prod (vectorPathLaw hab ι)).map
      (fun ω => forcingExtension hab (reverseSolutionPath π₀ hD hm ep.le hab ω) r)=outputLaw π₀ r := by
  simp only [forcingExtension_of_mem hab _ hr]
  exact physical_channel_marginal π₀ hD hm ep hab ⟨r,hr⟩

/-- Joint L¹ of the physical stopped weight times squared covariance speed,
by the same calibrated intrinsic envelope that bounds the generator. -/
theorem integrable_weighted_speed_squared (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (e1 : η≤1) (hab : a<b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 2≤q) (ht : t∈Icc 0 (b-a)) :
    let f := rebuiltPhysicalFields π₀ hD hm ep.le hab.le (sqrt (1-1/64))
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let rate := rebuiltRate (b-a) d q
    Integrable (fun y : ℝ×Ω => f.weight rate q y.1 y.2*(f.speed y.1 y.2)^2) ((volume.restrict (Ioc 0 t)).prod P) := by
  intro f P rate
  let cut := 4096*(d+q)
  let W := f.weight rate q
  let X := fun u ω => W u ω*(f.envelope u ω+(f.envelope u ω)^2/cut)
  let Y := fun u ω => W u ω*(f.speed u ω)^2
  have sc := rebuilt_frozen_side_conditions π₀ hab hδ endTime hd hq ht
  have cp : 0<cut := by linarith only [sc.1]
  have hs := sqrt_pos.mpr (by norm_num : (0:ℝ)<1-1/64)
  have prec := sq_sqrt (by norm_num : (0:ℝ)≤1-1/64)
  have dat := rebuilt_path_data π₀ hD hm ep.le e1 hab.le hs prec
  let S := fun u ω => ∫ v in 0..u,f.speed v ω
  have cs ω : Continuous (fun u => S u ω) := (intervalIntegral.differentiable_integral_of_continuous (a:=(0:ℝ)) (dat.2.1 ω)).continuous
  have ms := measurable_uncurry_of_continuous_of_measurable cs (fun u => measurable_covariance_occupation f.speed dat.1 u)
  have mw : Measurable W.uncurry := ((ms.const_mul rate).min measurable_const).exp
  have my : Measurable Y.uncurry := mw.mul (dat.1.pow_const 2)
  have wp u ω : 0≤W u ω := (exp_pos _).le
  have pos u ω : 0≤Y u ω := mul_nonneg (wp u ω) (sq_nonneg _)
  have dom u ω : Y u ω≤cut*X u ω := by
    obtain ⟨sp,sh,ap,bnd,-,-⟩ := dat.2.2.2 u ω
    change 0≤f.speed u ω at sp
    change f.speed u ω≤f.trace u ω at sh
    change 0≤f.tilted u ω at ap
    change f.trace u ω+|f.potential u ω|+f.tilted u ω≤f.envelope u ω at bnd
    have sb : f.speed u ω≤f.envelope u ω := by linarith only [sh,ap,bnd,abs_nonneg (f.potential u ω)]
    have bp := sp.trans sb
    have eq : cut*(f.envelope u ω+(f.envelope u ω)^2/cut)=cut*f.envelope u ω+(f.envelope u ω)^2 := by field_simp
    have bd := (pow_le_pow_left₀ sp sb 2).trans (le_add_of_nonneg_left (mul_nonneg cp.le bp))
    rw [←eq] at bd
    exact (mul_le_mul_of_nonneg_left bd (wp u ω)).trans_eq (by dsimp only [X];ring)
  let K := cut*(7*cut*exp (2*q))
  apply (rebuilt_spacetime_budget P t ht.1 Y my (fun _ => K) intervalIntegrable_const (fun r _ => pos r) ?_).1
  intro r hr
  have mem : r∈Icc 0 (b-a) := ⟨hr.1,hr.2.trans ht.2⟩
  have law := extended_channel_marginal π₀ hD hm ep hab.le (a+r) (show a+r∈Icc a b by constructor <;> linarith only [mem.1,mem.2])
  have row := rebuilt_path_budget π₀ hD hm ep.le e1 hab.le hs prec hδ endTime hd (by linarith only [hq]) sc.2.1.le r mem law
  have ix : Integrable (X r) P := row.1
  have fix : Measurable (fun ω : Ω => (r,ω)) := measurable_const.prodMk measurable_id
  have iy : Integrable (Y r) P := (ix.const_mul cut).mono' (my.comp fix).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (pos r ω)).le.trans (dom r ω))
  have bW ω : ‖W r ω‖≤exp (2*q) := (Real.norm_of_nonneg (wp r ω)).le.trans (exp_le_exp.mpr (min_le_right _ _))
  have iw : Integrable (W r) P := (integrable_const (exp (2*q))).mono' (mw.comp fix).aestronglyMeasurable (ae_of_all _ bW)
  have iw' : (∫ ω,W r ω ∂P)≤exp (2*q) := by
    simpa using integral_mono iw (integrable_const (exp (2*q))) (fun ω => (le_abs_self _).trans (bW ω))
  have upper := (integral_mono iy (ix.const_mul cut) (dom r))
  rw [integral_const_mul] at upper
  exact ⟨iy,upper.trans (mul_le_mul_of_nonneg_left (row.2.trans (mul_le_mul_of_nonneg_left iw' (by linarith only [cp] : 0≤7*cut))) cp.le)⟩

end SqrtDiffusion.November.CorrectedDriver
