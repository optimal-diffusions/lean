import SqrtDiffusion.November.CorrectedDriverPhysicalAdjoint
import SqrtDiffusion.November.PhysicalOccupationGamma

set_option warningAsError true
set_option maxHeartbeats 900000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" => VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0<η) (e1 : η≤1) (hab : a≤b)

/-- Frozen endpoint gradient at elapsed time, read on the original spatial path.
Outside the closed interval the endpoint is held fixed. -/
def pathCovector (u : ℝ) (x : Path) : E :=
  let t := projIcc a b hab (a+u)
  frozenPrefixCovector π₀ hD hm ep.le e1 t.2.1
    (x t,driverFromPath π₀ (memLp_prior_of_nn_moment π₀ hm) η t.2.1 (forcingRestriction le_rfl t.2.2 x))

theorem pathCovector_ode (x : Path) :
    let w := fun u => pathCovector π₀ hD hm ep e1 hab u x
    let z := fun u : ℝ => forcingExtension hab x (a+u)
    let g := fun u => physicalSpeedGradient π₀ (a+u) (z u)
    let A := fun u => spatialLinear π₀ η (a+u) (z u)
    Continuous w ∧ w 0=0 ∧ ∀ u∈Icc 0 (b-a),
      HasDerivWithinAt w (g u+A u (w u)) (Icc 0 (b-a)) u := by
  intro w z g A
  obtain ⟨v,cv,init,dv,eq⟩ := physical_covector_all_prefixes π₀ hD hm ep e1 hab x
  let t := fun u : ℝ => projIcc a b hab (a+u)
  have asPath (u : ℝ) : w u=v ((t u).val-a) := (eq (t u)).symm
  have atSite (u : ℝ) (hu : u∈Icc 0 (b-a)) : w u=v u := by
    have mem : a+u∈Icc a b := ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    rw [asPath];dsimp only [t];rw [projIcc_of_mem _ mem]
    simp
  have ct : Continuous t := continuous_projIcc.comp (continuous_const.add continuous_id)
  refine ⟨(cv.comp ((continuous_subtype_val.comp ct).sub continuous_const)).congr (fun u => (asPath u).symm),
    (atSite 0 (left_mem_Icc.mpr (sub_nonneg.mpr hab))).trans init,?_⟩
  intro u hu
  rw [atSite u hu]
  exact (dv u hu).congr_of_mem atSite hu

theorem pathCovector_measurable : Measurable (Function.uncurry (pathCovector π₀ hD hm ep e1 hab)) := by
  apply measurable_uncurry_of_continuous_of_measurable (fun x => (pathCovector_ode π₀ hD hm ep e1 hab x).1)
  intro u
  let t := projIcc a b hab (a+u)
  have mr : Measurable (fun x : Path => forcingRestriction le_rfl t.2.2 x) :=
    (continuous_forcingRestriction le_rfl t.2.2).measurable
  have md := (driverFromPath_measurable π₀ (memLp_prior_of_nn_moment π₀ hm) η t.2.1).comp mr
  exact (frozenPrefixCovector_measurable π₀ hD hm ep.le e1 t.2.1).comp ((ContinuousMap.measurable_eval t).prodMk md)

/-- Coefficient-scaled covariance energy is dominated by the actual integrated
posterior fourth-moment mark on every prefix of every spatial path. -/
theorem pathCovector_energy (x : Path) (r : ℝ) (hr : r∈Icc 0 (b-a)) :
    let w := fun u => pathCovector π₀ hD hm ep e1 hab u x
    let z := fun u : ℝ => forcingExtension hab x (a+u)
    let C := fun u => posteriorCovariance π₀ (a+u) (z u)
    (∫ u in (0:ℝ)..r, (1-η)^2*⟪w u,C u (w u)⟫_ℝ) ≤
      ∫ u in (0:ℝ)..r,physicalOccupationGamma π₀ (a+u) (z u) := by
  intro w z C
  let hπ := memLp_prior_of_nn_moment π₀ hm
  let g := fun u => physicalSpeedGradient π₀ (a+u) (z u)
  let G := fun u => physicalOccupationGamma π₀ (a+u) (z u)
  let Q := fun u => ⟪w u,C u (w u)⟫_ℝ
  let B := 1-η
  let f := fun u => g u-η • w u-B • C u (w u)
  let de := fun u => 2*⟪w u,f u⟫_ℝ
  obtain ⟨cw,zero,dw⟩ := pathCovector_ode π₀ hD hm ep e1 hab x
  have cs : Continuous (fun u : ℝ => a+u) := continuous_const.add continuous_id
  have cz : Continuous z := (forcingExtension hab x).continuous.comp cs
  have pairgeo : Continuous (fun u : ℝ => (a+u,z u)) := cs.prodMk cz
  have cg : Continuous g := by
    change Continuous ((fun p : ℝ×E => physicalSpeedGradient π₀ p.1 p.2) ∘ fun u : ℝ => (a+u,z u))
    exact (continuous_physicalSpeedGradient π₀ hπ).comp pairgeo
  have cc : Continuous C := by
    change Continuous ((fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2) ∘ fun u : ℝ => (a+u,z u))
    exact (occupation_contDiff_covariance π₀ hπ).continuous.comp pairgeo
  have cv : Continuous (fun u => C u (w u)) := cc.clm_apply cw
  have cq : Continuous Q := cw.inner cv
  have cf : Continuous f := (cg.sub (cw.const_smul η)).sub (cv.const_smul B)
  have ce : Continuous de := continuous_const.mul (cw.inner cf)
  have bb : 0≤B := sub_nonneg.mpr e1
  have cmp (u : ℝ) : B^2*Q u≤G u-B*de u := by
    have h := (physical_gamma_moments π₀ hπ).2.2 (a+u) (z u) (w u)
    have hs : (2*B*⟪w u,g u⟫_ℝ)^2≤(B^2*Q u+G u)^2 := by
      have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (2*B))
      change (2*B)^2*⟪w u,g u⟫_ℝ^2≤(2*B)^2*(Q u*G u) at hh
      nlinarith only [hh,sq_nonneg (B^2*Q u-G u)]
    have hQ : 0≤Q u := by
      change 0≤⟪w u,C u (w u)⟫_ℝ
      rw [real_inner_comm]
      exact posteriorCovariance_nonneg π₀ (a+u) (z u) (w u)
    have hp : 0≤G u := (physical_gamma_moments π₀ hπ).2.1 _ _ |>.1
    have pos : 0≤B^2*Q u+G u := by positivity
    have raw := (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg pos))
    dsimp only [de,f]
    simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    change _≤G u-B*(2*(⟪w u,g u⟫_ℝ-η*‖w u‖^2-B*Q u))
    nlinarith only [raw,mul_nonneg (mul_nonneg bb ep.le) (sq_nonneg ‖w u‖)]
  have iG : IntervalIntegrable G volume 0 r := by
    simpa only [sub_self,add_sub_cancel_left] using
      (physical_gamma_path_integrable π₀ hπ (forcingExtension hab x) (forcingExtension hab x).continuous a (a+r)).comp_add_left a
  have out := intervalIntegral.integral_mono_on hr.1 ((continuous_const.mul cq).intervalIntegrable 0 r)
    (iG.sub ((continuous_const.mul ce).intervalIntegrable 0 r)) (fun u _ => cmp u)
  have d (u : ℝ) (hu : u∈Icc 0 r) : HasDerivWithinAt (fun v => ‖w v‖^2) (de u) (Icc 0 r) u := by
    have hd := ((dw u ⟨hu.1,hu.2.trans hr.2⟩).mono (Icc_subset_Icc_right hr.2)).norm_sq
    apply hd.congr_deriv
    change 2*⟪w u,g u+spatialLinear π₀ η (a+u) (z u) (w u)⟫_ℝ=2*⟪w u,f u⟫_ℝ
    congr 2
    simp only [f,C,spatialLinear,B,smul_apply,sub_apply,ContinuousLinearMap.id_apply,neg_smul]
    abel
  have ftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1 (cw.norm.pow 2).continuousOn
    (fun u h => (hasDerivWithinAt_Ici_of_Icc ⟨h.1.le,h.2⟩ (d u ⟨h.1.le,h.2.le⟩)).mono Ioi_subset_Ici_self)
    (ce.intervalIntegrable 0 r)
  change (∫ u in (0:ℝ)..r,de u)=‖w r‖^2-‖w 0‖^2 at ftc
  change (∫ u in (0:ℝ)..r,B^2*Q u)≤∫ u in (0:ℝ)..r,G u-B*de u at out
  have iBD : IntervalIntegrable (fun u => B*de u) volume 0 r := (ce.intervalIntegrable 0 r).const_mul B
  rw [intervalIntegral.integral_sub iG iBD,intervalIntegral.integral_const_mul B,ftc] at out
  have wz : w 0=0 := zero
  rw [wz,norm_zero] at out
  change (∫ u in (0:ℝ)..r,B^2*Q u)≤∫ u in (0:ℝ)..r,G u
  nlinarith only [out,mul_nonneg bb (sq_nonneg ‖w r‖)]

end SqrtDiffusion.November.CorrectedDriver
