import SqrtDiffusion.November.CorrectedDriverPrefixAdjoint
import SqrtDiffusion.November.PhysicalSpeedGradient

set_option warningAsError true
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

def spatialLinear (η s : ℝ) (z : E) : E →L[ℝ] E :=
  (-η) • ContinuousLinearMap.id ℝ E-(1-η) • posteriorCovariance π₀ s z

theorem spatialLinear_symmetric (η s : ℝ) (z x y : E) :
    ⟪x,spatialLinear π₀ η s z y⟫_ℝ=⟪spatialLinear π₀ η s z x,y⟫_ℝ := by
  simp only [spatialLinear,sub_apply,smul_apply,ContinuousLinearMap.id_apply,inner_sub_right,inner_sub_left,
    real_inner_smul_right,real_inner_smul_left,posteriorCovariance_symmetric]

private theorem unitClock_integral (f : ℝ→ℝ) (mf : Integrable (fun r : I => f r) unitClockMeasure) :
    (∫ r : I,f r ∂unitClockMeasure)=∫ v in (0:ℝ)..1,f v := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ r : I,f r ∂(volume.restrict (Ioc (0:ℝ) 1)).map (projIcc 0 1 zero_le_one))=_
  rw [integral_map continuous_projIcc.measurable.aemeasurable mf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
  rw [projIcc_of_mem _ (show r∈Icc (0:ℝ) 1 from ⟨hr.1.le,hr.2⟩)]

variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0<η) (e1 : η≤1) (hab : a≤b)

/-- One increasing-time forced covector for every prefix of a single continuous
physical history. Its terminal values equal the frozen spatial derivatives
computed with the corrected driver extracted from those particular prefixes. -/
theorem physical_covector_all_prefixes (x : VectorPath a b ι) :
    let z := fun u : ℝ => forcingExtension hab x (a+u)
    let g := fun u => physicalSpeedGradient π₀ (a+u) (z u)
    let A := fun u => spatialLinear π₀ η (a+u) (z u)
    ∃ w : ℝ→E, Continuous w ∧ w 0=0 ∧
      (∀ u∈Icc 0 (b-a),HasDerivWithinAt w (g u+A u (w u)) (Icc 0 (b-a)) u) ∧
      ∀ t : Icc a b, w (t.val-a)=frozenPrefixCovector π₀ hD hm ep.le e1 t.2.1
        (x t,driverFromPath π₀ (memLp_prior_of_nn_moment π₀ hm) η t.2.1 (forcingRestriction le_rfl t.2.2 x)) := by
  intro z g A
  let hπ := memLp_prior_of_nn_moment π₀ hm
  have cs : Continuous (fun u : ℝ => a+u) := continuous_const.add continuous_id
  have cz : Continuous z := (forcingExtension hab x).continuous.comp cs
  have pairgeo : Continuous (fun u : ℝ => (a+u,z u)) := cs.prodMk cz
  have cg : Continuous g := by
    change Continuous ((fun p : ℝ×E => physicalSpeedGradient π₀ p.1 p.2) ∘ fun u : ℝ => (a+u,z u))
    exact (continuous_physicalSpeedGradient π₀ hπ).comp pairgeo
  have cC : Continuous (fun u : ℝ => posteriorCovariance π₀ (a+u) (z u)) :=
    by
      change Continuous ((fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2) ∘ fun u : ℝ => (a+u,z u))
      exact (occupation_contDiff_covariance π₀ hπ).continuous.comp pairgeo
  have ca : Continuous A := continuous_const.sub (cC.const_smul (1-η))
  obtain ⟨w,cw,init,dw⟩ := prefix_forced_equation g A (sub_nonneg.mpr hab) cg ca
  refine ⟨w,cw,init,dw,?_⟩
  intro t
  let T := t.val-a
  have tp : 0≤T := sub_nonneg.mpr t.2.1
  let cut := forcingRestriction le_rfl t.2.2 x
  let ξ := driverFromPath π₀ hπ η t.2.1 cut
  let Y := frozenCurve π₀ hD hm ep.le e1 t.2.1 ξ
  let V := frozenPrefixCovector π₀ hD hm ep.le e1 t.2.1 (x t,ξ)
  let s := fun r : ℝ => T-T*r
  have tm (r : ℝ) : a+s r=t.val-T*r := by dsimp only [s,T];ring
  have recovery : frozenSolve π₀ hD hm ep.le e1 t.2.1 (x t) ξ=cut.comp (reversedClock t.2.1) :=
    frozenSolve_recovers_path π₀ hD hm ep e1 t.2.1 cut
  have traj (r : ℝ) (hr : r∈Icc 0 1) : Y (x t) r=z (s r) := by
    change forcingExtension zero_le_one _ r=forcingExtension hab x (a+s r)
    rw [forcingExtension_of_mem _ _ hr,recovery,tm]
    let k := reversedClock t.2.1 ⟨r,hr⟩
    have hk : t.val-T*r∈Icc a b := ⟨k.2.1,k.2.2.trans t.2.2⟩
    rw [forcingExtension_of_mem _ _ hk]
    rfl
  obtain ⟨J,j0,jder,jspace⟩ := frozen_endpoint_jacobian π₀ hD hm ep.le e1 t.2.1 ξ (x t)
  let e := EuclideanSpace.basisFun ι ℝ
  apply e.repr.injective
  ext i
  change e.repr (w T) i=e.repr V i
  rw [e.repr_apply_apply,real_inner_comm (w T) (e i)]
  let v := fun r => J r (e i)
  have dj (r : ℝ) (hr : r∈Icc 0 1) : HasDerivWithinAt v (T • A (s r) (v r)) (Icc 0 1) r := by
    have m := (ContinuousLinearMap.apply ℝ E (e i)).hasFDerivAt.comp_hasDerivWithinAt r (jder r hr)
    dsimp only [v]
    change HasDerivWithinAt (fun r => J r (e i))
      (T • spatialLinear π₀ η (a+s r) (z (s r)) (J r (e i))) _ _
    rw [←traj r hr,tm]
    exact m
  have pair := prefix_adjoint_pairing g w v A tp cg.continuousOn init
    (fun u hu => (dw u ⟨hu.1,hu.2.trans (sub_le_sub_right t.2.2 a)⟩).mono
      (Icc_subset_Icc_right (sub_le_sub_right t.2.2 a))) dj (fun u _ => spatialLinear_symmetric π₀ η (a+u) (z u))
  have at0 : v 0=e i := by dsimp only [v];rw [j0];rfl
  rw [at0] at pair
  apply pair.trans
  let integrand := fun r : ℝ => ⟪g (s r),v r⟫_ℝ
  let d := fun r : I => occupationSpeedDirection π₀ (t.val-T*r.val) (Y (x t) r)
    (fderiv ℝ (fun y => Y y r) (x t) (e i))
  have eq (r : I) : integrand r=d r := by
    dsimp only [integrand,d,g]
    rw [physical_speed_gradient_pair,←traj r r.2,tm,(jspace r r.2).fderiv]
  have integ : Integrable d unitClockMeasure := (frozen_unitMass_direction π₀ hD hm ep.le e1 t.2.1 ξ (x t) (e i)).1
  have eqfun : (fun r : I => integrand r)=d := funext eq
  have id := unitClock_integral integrand (eqfun.symm ▸ integ)
  rw [eqfun] at id
  unfold V frozenPrefixCovector
  change T * (∫ r in (0:ℝ)..1,integrand r)=e.repr (e.repr.symm _) i
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (T*·) id.symm

end SqrtDiffusion.November.CorrectedDriver
