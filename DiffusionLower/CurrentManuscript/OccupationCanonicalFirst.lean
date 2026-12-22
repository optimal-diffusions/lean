import DiffusionLower.CurrentManuscript.OccupationStoppedFirst
import DiffusionLower.CurrentManuscript.OccupationStoppedSuppliers
import DiffusionLower.CurrentManuscript.OccupationCrossing
import SqrtDiffusion.November.CorrectedDriverChannelLaw

/-! The first G46 inequality on the actual reverse diffusion, retaining the stopped occupation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 850000

theorem occupation_canonical_stopped_first (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b t δ D q rate : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0<η) (hηHalf : η≤1/2) (hab : a≤b) (ht : t∈Icc 0 (b-a))
    (hδ : 0<δ) (hEnd : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D)
    (hq : 0≤q) (hr : 0<rate) :
    let hη1 : η≤1 := hηHalf.trans (by norm_num)
    let P := (outputLaw μ a).prod (vectorPathLaw hab ι)
    let X := reverseSolutionPath μ hD₀ hm hη.le hab
    let Z := fun u p => forcingExtension hab (X p) (a+u)
    let w := fun u p => pathCovector μ hD₀ hm hη hη1 hab u (X p)
    let Q := fun u p => ⟪w u p,posteriorCovariance μ (a+u) (Z u p) (w u p)⟫_ℝ
    let F := fun u p => sqrt (covarianceEnergy μ (a+u) (Z u p))
    let W := fun u p => occupationWeight (fun v => F v p) rate (3*q/2) u
    let slope := fun u p => if rate*(∫v in (0:ℝ)..u,F v p)<3*q then rate^2*W u p else 0
    Integrable (Function.uncurry (fun u p => slope u p*Q u p))
      ((volume.restrict (uIoc 0 t)).prod P) ∧
      (∫p,(∫u in (0:ℝ)..t,slope u p*Q u p) ∂P)≤
        4*rate^2*((67108864*(D+q))*(∫p,W t p*min (∫v in (0:ℝ)..t,F v p) (3*q/rate) ∂P)+t) := by
  intro hη1 P X Z w Q F W slope
  let Ω := E × VectorPath a b ι
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hμ := memLp_prior_of_nn_moment μ hm
  have cX : Continuous X := continuous_reverseSolutionPath μ hD₀ hm hη.le hab
  have cZ : Continuous (Function.uncurry Z) := by
    change Continuous (fun p : ℝ × Ω => X p.2 (projIcc a b hab (a+p.1)))
    exact (cX.comp continuous_snd).eval
      (continuous_projIcc.comp (continuous_const.add continuous_fst))
  have geo : Continuous (fun p : ℝ × Ω => (a+p.1,Z p.1 p.2)) :=
    (continuous_const.add continuous_fst).prodMk cZ
  let C := fun u p => posteriorCovariance μ (a+u) (Z u p)
  have cC : Continuous (Function.uncurry C) := by
    change Continuous ((fun p : ℝ × E => posteriorCovariance μ p.1 p.2) ∘ fun p : ℝ × Ω => (a+p.1,Z p.1 p.2))
    exact (occupation_contDiff_covariance μ hμ).continuous.comp geo
  have mw : Measurable (Function.uncurry w) := by
    change Measurable ((pathCovector μ hD₀ hm hη hη1 hab).uncurry ∘ fun p : ℝ × Ω => (p.1,X p.2))
    exact (pathCovector_measurable μ hD₀ hm hη hη1 hab).comp
      (measurable_fst.prodMk (cX.measurable.comp measurable_snd))
  have mCw : Measurable (fun p : ℝ × Ω => C p.1 p.2 (w p.1 p.2)) := by
    have ev : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    change Measurable ((fun p : (E →L[ℝ] E) × E => p.1 p.2) ∘ fun p : ℝ × Ω => (C p.1 p.2,w p.1 p.2))
    exact ev.measurable.comp (cC.measurable.prodMk mw)
  have mQ : Measurable (Function.uncurry Q) := by
    change Measurable (fun p : ℝ × Ω => ⟪w p.1 p.2,C p.1 p.2 (w p.1 p.2)⟫_ℝ)
    exact mw.inner mCw
  have cQ p : Continuous (fun u => Q u p) := by
    have cw := (pathCovector_ode μ hD₀ hm hη hη1 hab (X p)).1
    have cc : Continuous (fun u => C u p) := by
      change Continuous (C.uncurry ∘ fun u : ℝ => (u,p))
      exact cC.comp (continuous_id.prodMk continuous_const)
    change Continuous (fun u => ⟪w u p,C u p (w u p)⟫_ℝ)
    exact cw.inner (cc.clm_apply cw)
  have hQ u (_ : u∈Icc 0 t) p : 0≤Q u p := by
    change 0≤⟪w u p,posteriorCovariance μ (a+u) (Z u p) (w u p)⟫_ℝ
    rw [real_inner_comm]
    exact posteriorCovariance_nonneg μ _ _ _
  have laws u (hu : u∈Icc 0 t) : P.map (Z u)=outputLaw μ (a+u) := by
    have hu' : a+u∈Icc a b := ⟨by linarith only [hu.1],by linarith only [hu.2,ht.2]⟩
    have hEq : Z u=(fun p => X p ⟨a+u,hu'⟩) := by
      funext p
      exact forcingExtension_of_mem hab _ hu'
    rw [hEq]
    exact physical_channel_marginal μ hD₀ hm hη hab ⟨a+u,hu'⟩
  let G := fun u p => physicalOccupationGamma μ (a+u) (Z u p)
  have cF : Continuous (Function.uncurry F) := by
    change Continuous ((fun p : ℝ × E => sqrt (covarianceEnergy μ p.1 p.2)) ∘ fun p : ℝ × Ω => (a+p.1,Z p.1 p.2))
    exact (occupation_continuous_F μ hμ).comp geo
  have cFs p : Continuous (fun u => F u p) := by
    change Continuous (F.uncurry ∘ fun u : ℝ => (u,p))
    exact cF.comp (continuous_id.prodMk continuous_const)
  have sup := occupation_stopped_channel_suppliers P μ hμ ht.1 hδ (by linarith only [ht.2,hEnd]) hD hq Z cZ.measurable laws
  exact occupation_stopped_first_inequality P F Q G ht.1 hr hq cF.measurable cFs
    (fun _ _ _ => sqrt_nonneg _) mQ cQ hQ
    (fun p r hr' => occupation_actual_reverse_covector_energy μ hD₀ hm hη hηHalf hab (X p) r
      ⟨hr'.1,hr'.2.trans ht.2⟩) sup.1 sup.2.1 sup.2.2

end DiffusionLower.CurrentManuscript
