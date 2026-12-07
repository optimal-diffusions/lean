import SqrtDiffusion.November.PersistenceExitCharge
import SqrtDiffusion.Channel.PosteriorTime
import SqrtDiffusion.November.OccupationPotentialSmooth
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 800000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι


private theorem positive_excess {l S : ℝ→ℝ} {cut v : ℝ} (hv : 0≤v) (hc : 0≤cut)
    (ml : Continuous l) (mS : Continuous S) (d : ∀ u∈Ioo 0 v,HasDerivAt l (S u) u) :
    exp (l v) ≤ exp (cut*v)*(exp (l 0)+∫ u in 0..v,exp (l u)*max (S u-cut) 0) := by
  let f := fun u => exp (l u-cut*u)
  have deriv u (hu : u∈Ioo 0 v) : HasDerivAt f (f u*(S u-cut)) u := by
    simpa only [f,Pi.sub_apply,id_eq,mul_one] using ((d u hu).sub ((hasDerivAt_id u).const_mul cut)).exp
  have est := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hv
    (g:=f) (g':=fun u => f u*(S u-cut)) (φ:=fun u => exp (l u)*max (S u-cut) 0)
    ((continuous_exp.comp (ml.sub (continuous_const.mul continuous_id))).continuousOn)
    (fun u hu => (deriv u hu).hasDerivWithinAt)
    (((continuous_exp.comp ml).mul ((mS.sub continuous_const).max continuous_const)).integrableOn_Icc)
    (fun u hu => by
      have small : f u≤exp (l u) := exp_le_exp.mpr (sub_le_self _ (mul_nonneg hc hu.1.le))
      exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right small (le_max_right _ 0)))
  have start : f 0=exp (l 0) := by simp [f]
  have finish : exp (cut*v)*f v=exp (l v) := by dsimp only [f];rw [←exp_add];congr 1;ring
  rw [start] at est
  rw [←finish]
  exact mul_le_mul_of_nonneg_left (by linarith only [est]) (exp_pos _).le

private theorem shifted_log_density (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    (s u : ℝ) (Z : ℝ→E) (x : E) (dz : HasDerivAt Z (posteriorMean π₀ (s+u) (Z u)) u) :
    HasDerivAt (fun t => posteriorLogDensity π₀ (s+t) (Z t) x) (persistenceFlowScore π₀ (s+u) (Z u) x) u := by
  let path := fun t => Z (t-s)
  have d1 : HasDerivAt Z (posteriorMean π₀ (s+u) (path (s+u))) (s+u-s) := by simpa only [path,add_sub_cancel_left]
  have d2 : HasDerivAt path (posteriorMean π₀ (s+u) (path (s+u))) (s+u) := by
    simpa only [path,Function.comp_def,id_eq,one_smul] using d1.scomp (s+u) ((hasDerivAt_id (s+u)).sub_const s)
  have d3 := (hasDerivAt_posteriorLogDensity_along_mean π₀ hπ d2 x).comp u ((hasDerivAt_id u).const_add s)
  simp only [Function.comp_def,path,add_sub_cancel_left,mul_one] at d3
  convert d3 using 1
  dsimp only [persistenceFlowScore,posteriorFluctuation]
  let Y := exp (s+u) • x
  let m := posteriorMean π₀ (s+u) (Z u)
  change ⟪Z u-Y,Y-m⟫_ℝ+_=⟪Z u-m,Y-m⟫_ℝ-(‖Y-m‖^2-_)
  simp only [←real_inner_self_eq_norm_sq,inner_sub_left];ring
private theorem cont_score_density (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    (s : ℝ) (Z : ℝ→E) (contZ : Continuous Z) (x : E) :
    Continuous (fun u => posteriorLogDensity π₀ (s+u) (Z u) x) ∧ Continuous (fun u => persistenceFlowScore π₀ (s+u) (Z u) x) := by
  have pair : Continuous (fun u => (s+u,Z u)) := (continuous_const.add continuous_id).prodMk contZ
  let l := fun u => posteriorLogDensity π₀ (s+u) (Z u) x
  let logn := fun p : ℝ×E => log (normalizer π₀ p.1 p.2)
  have cn : Continuous logn := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t,y⟩
    exact (differentiableAt_log_normalizer_joint π₀ hπ t y).continuousAt
  have ln := cn.comp pair
  have ml : Continuous l := by
    dsimp only [l,posteriorLogDensity]
    exact (((contZ.sub ((continuous_exp.comp (continuous_const.add continuous_id)).smul continuous_const)).norm.pow 2).neg.div_const 2).sub ln
  have mmean : Continuous (fun u => posteriorMean π₀ (s+u) (Z u)) := (contDiff_posteriorMean_joint π₀).continuous.comp pair
  have cov := (occupation_contDiff_covariance π₀ hπ).continuous
  have ct := Continuous.comp (f:=fun u : ℝ => (s+u,Z u)) (g:=fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2) cov pair
  have lin : Continuous (fun M : E→L[ℝ]E => operatorTrace M) := operatorTrace.continuous
  have tr := Continuous.comp (f:=(fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2) ∘ (fun u : ℝ => (s+u,Z u))) (g:=fun M : E→L[ℝ]E => operatorTrace M) lin ct
  have mS : Continuous (fun u => persistenceFlowScore π₀ (s+u) (Z u) x) := by
    dsimp only [persistenceFlowScore,posteriorFluctuation]
    have ex : Continuous (fun u : ℝ => exp (s+u) • x) := (continuous_exp.comp (continuous_const.add continuous_id)).smul continuous_const
    exact ((contZ.sub ex).inner (𝕜:=ℝ) (ex.sub mmean)).add tr
  exact ⟨ml,mS⟩

/-- One-sided variation of the true posterior density on the real probability
flow. The integrated error is nonnegative and is usable up to any exit time
by first specializing to the corresponding deterministic prefix. -/
theorem persistence_real_flow_density_excess (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v cut : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hv : v∈Icc 0 H) (hc : 0≤cut) (z x : E) :
    let Z := startFlow π₀ hD hm s H hH z
    let ρ := fun u => exp (posteriorLogDensity π₀ (s+u) (Z u) x)
    let S := fun u => persistenceFlowScore π₀ (s+u) (Z u) x
    ρ v ≤ exp (cut*v)*(ρ 0+∫ u in 0..v,ρ u*max (S u-cut) 0) := by
  intro Z ρ S
  have hπ := memLp_prior_of_nn_moment π₀ hm
  have contZ : Continuous Z := by
    let hab : s≤s+H := le_add_of_nonneg_right hH
    let path := reverseSolutionPath π₀ hD hm (eta:=0) le_rfl hab (z,0)
    exact (forcingExtension hab path).continuous.comp (continuous_const.add continuous_id)
  obtain ⟨ml,mS⟩ := cont_score_density π₀ hπ s Z contZ x
  apply positive_excess (l:=fun u => posteriorLogDensity π₀ (s+u) (Z u) x) (S:=S) hv.1 hc ml mS
  intro u hu
  have huH : u∈Ioo 0 H := ⟨hu.1,hu.2.trans_le hv.2⟩
  have dz := (startFlow_deriv π₀ hD hm s H hH z ⟨huH.1.le,huH.2.le⟩).hasDerivAt (Icc_mem_nhds huH.1 huH.2)
  exact shifted_log_density π₀ hπ s u Z x dz
end SqrtDiffusion.November
