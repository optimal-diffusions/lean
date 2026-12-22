import DiffusionLower.CurrentManuscript.OccupationCanonicalStopped
import DiffusionLower.CurrentManuscript.OccupationFisherRow
import DiffusionLower.CurrentManuscript.OccupationFisherIntegral
import SqrtDiffusion.November.CorrectedDriverPrefix
import SqrtDiffusion.November.CorrectedDriverFisherIntegrability

/-! The unscaled, time-averaged Fisher estimate on the actual reverse history. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 950000

theorem occupation_canonical_integrated_fisher (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b t δ D q rate : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0<η) (hηHalf : η≤1/2) (hab : a≤b) (ht : t∈Icc 0 (b-a))
    (hδ : 0<δ) (hEnd : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D)
    (hq : 0≤q) (hr : 0<rate) (hSmall : rate*t≤q) :
    let P := (outputLaw μ a).prod (vectorPathLaw hab ι)
    let f := rebuiltPhysicalFields μ hD₀ hm hη.le hab (sqrt (1-1/64))
    let W := f.weight rate (3*q/2)
    let en := fun u p => W u p*(f.speed u p)^2
    let J := fun u p => W u p*f.fisher u p
    let T := volume.restrict (Ioc 0 t)
    Integrable (Function.uncurry en) (T.prod P) ∧
      (∫p,Function.uncurry en p ∂T.prod P)/2-
        (18*rate*q*(67108864*(D+q))*(∫p,W t p ∂P))/8≤
          ∫p,Function.uncurry J p ∂T.prod P := by
  intro P f W en J T
  have hη1 : η≤1 := hηHalf.trans (by norm_num)
  let Ω := EuclideanSpace ℝ ι × VectorPath a b ι
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let _ : IsFiniteMeasure T := by dsimp [T]; infer_instance
  let O := pathFisherSample μ hD₀ hm hη hη1 hab
  let B := fun u p => FisherSample.cost μ (a+u) 0 rate (3*q/2) (O u p)
  have hμ := memLp_prior_of_nn_moment μ hm
  have hs : 0<sqrt (1-(1/64:ℝ)) := sqrt_pos.2 (by norm_num)
  have hp : (sqrt (1-(1/64:ℝ)))^2=1-1/64 := sq_sqrt (by norm_num)
  have dat := rebuilt_path_data μ hD₀ hm hη.le hη1 hab hs hp
  have law := extended_channel_marginal μ hD₀ hm hη hab
  have iJ := (rebuilt_prefix_integrability μ hD₀ hm hη.le hη1 hab hs hp hδ hEnd hD
    (by positivity : 0≤3*q/2) hr.le ht law).1
  change Integrable (Function.uncurry J) (T.prod P) at iJ
  have hStop := occupation_canonical_stopped_energy μ hD₀ hm hη hηHalf hab ht hδ hEnd hD hq hr hSmall
  have hBEq : Function.uncurry B=(fun p : ℝ × Ω =>
      (if rate*(∫v in (0:ℝ)..p.1,f.speed v p.2)<3*q then rate^2*W p.1 p.2 else 0)*
        ⟪(O p.1 p.2).2.2,posteriorCovariance μ (a+p.1) (O p.1 p.2).1 ((O p.1 p.2).2.2)⟫_ℝ) := by
    funext p
    simp only [B,Function.uncurry,FisherSample.cost,sub_zero,one_pow,one_mul,
      show 2*(3*q/2)=3*q by ring]
    rfl
  have iB : Integrable (Function.uncurry B) (T.prod P) := by
    rw [hBEq]
    have hi := hStop.1
    rw [uIoc_of_le ht.1] at hi
    change Integrable (fun p : ℝ × Ω =>
      (if rate*(∫v in (0:ℝ)..p.1,f.speed v p.2)<3*q then rate^2*W p.1 p.2 else 0)*
        ⟪(O p.1 p.2).2.2,posteriorCovariance μ (a+p.1) (O p.1 p.2).1 ((O p.1 p.2).2.2)⟫_ℝ) (T.prod P) at hi
    exact hi
  have bBound : (∫p,Function.uncurry B p ∂T.prod P)≤
      18*rate*q*(67108864*(D+q))*(∫p,W t p ∂P) := by
    rw [integral_prod_symm _ iB]
    have hh := hStop.2
    change (∫p,(∫u in (0:ℝ)..t,
      (if rate*(∫v in (0:ℝ)..u,f.speed v p)<3*q then rate^2*W u p else 0)*
        ⟪(O u p).2.2,posteriorCovariance μ (a+u) (O u p).1 ((O u p).2.2)⟫_ℝ) ∂P)≤_ at hh
    have hPoint u p := congrFun hBEq (u,p)
    simp_rw [←hPoint] at hh
    simp_rw [intervalIntegral.integral_of_le ht.1] at hh
    exact hh
  have mw u : Measurable (W u) := ((measurable_const.mul
    (measurable_covariance_occupation f.speed dat.1 u)).min measurable_const).exp
  have mW : Measurable (Function.uncurry W) := measurable_uncurry_of_continuous_of_measurable
    (fun p => continuous_occupationWeight _ (dat.2.1 p) _ _) mw
  have mE : Measurable (Function.uncurry en) := mW.mul (dat.1.pow_const 2)
  have eNonneg u p : 0≤en u p := mul_nonneg (exp_pos _).le (sq_nonneg _)
  have iErow : ∀ᵐu∂T,Integrable (en u) P := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t))] with u hu
    have hu' : a+u∈Icc a b := ⟨by linarith only [hu.1],by linarith only [hu.2,ht.2]⟩
    let Z := fun p => forcingExtension hab (reverseSolutionPath μ hD₀ hm hη.le hab p) (a+u)
    have mZ : Measurable Z := by
      have hEq : Z=(fun p => reverseSolutionPath μ hD₀ hm hη.le hab p ⟨a+u,hu'⟩) :=
        funext (fun _ => forcingExtension_of_mem hab _ hu')
      rw [hEq]
      exact measurable_reverseSolutionPath_eval μ hD₀ hm hη.le hab _
    have iCov : Integrable (covarianceEnergy μ (a+u)) (P.map Z) := (law _ hu') ▸ integrable_covarianceEnergy μ (a+u)
    have hh := (iCov.comp_measurable mZ).bdd_mul (mw u).aestronglyMeasurable
      (c:=exp (3*q)) (ae_of_all _ fun p => by
        change ‖exp (min _ (2*(3*q/2)))‖≤_
        rw [Real.norm_of_nonneg (exp_pos _).le,show 2*(3*q/2)=3*q by ring]
        exact exp_le_exp.2 (min_le_right _ _))
    have hEq : en u=(fun p => W u p*covarianceEnergy μ (a+u) (Z p)) := by
      funext p
      exact congrArg (fun x : ℝ => W u p*x) (sq_sqrt (covarianceEnergy_nonneg μ _ _))
    rw [hEq]
    exact hh
  have rows : ∀ᵐu∂T,(∫p,en u p ∂P)/2-(∫p,B u p ∂P)/8≤∫p,J u p ∂P := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t)),iB.prod_right_ae] with u hu hi
    have hh := occupation_actual_unscaled_fisher_row μ hD₀ hm hη hηHalf hab hu.1
      (hu.2.trans ht.2) hr.le hq hi
    have hEEq : (FisherSample.energy μ (a+u) rate (3*q/2) ∘ O u)=en u := by
      funext p
      change _=W u p*(sqrt (covarianceEnergy μ (a+u) (O u p).1))^2
      rw [sq_sqrt (covarianceEnergy_nonneg μ _ _)]
      rfl
    rw [hEEq] at hh
    exact hh
  obtain ⟨iE,hFisher⟩ := occupation_integrated_fisher P T en J B mE eNonneg iErow iJ iB rows
  refine ⟨iE,?_⟩
  linarith only [hFisher,bBound]

end DiffusionLower.CurrentManuscript
