import DiffusionLower.CurrentManuscript.OccupationHistoryBudget
import DiffusionLower.CurrentManuscript.OccupationJointMark
import DiffusionLower.CurrentManuscript.OccupationSourceWeight
import SqrtDiffusion.November.CorrectedDriverFisherIntegrability

/-! All moment and boundary inputs for G47 on the actual reverse diffusion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 850000

theorem occupation_canonical_history_budget (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b t δ D q rate : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0<η) (hη1 : η≤1) (hab : a≤b) (ht : t∈Icc 0 (b-a))
    (hδ : 0<δ) (hEnd : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D)
    (hq : 2≤q) (hr : 0≤rate) :
    let P := (outputLaw μ a).prod (vectorPathLaw hab ι)
    let f := rebuiltPhysicalFields μ hD₀ hm hη.le hab (sqrt (1-1/64))
    let barD := 67108864*(D+q)
    let W := f.weight rate (3*q/2)
    let g := fun u => ∫p,W u p ∂P
    let N := (volume.restrict (Ioc 0 t)).prod P
    Integrable (Function.uncurry (fun u p => W u p*(f.speed u p)^2)) N ∧
    Integrable (Function.uncurry (fun u p => W u p*f.tilted u p)) N ∧
    Integrable (Function.uncurry (fun u p => W u p*(f.trace u p)^2)) N ∧
    (∫p,W p.1 p.2*f.tilted p.1 p.2 ∂N)+(∫p,W p.1 p.2*(f.trace p.1 p.2)^2 ∂N)/barD≤
      exp 3*barD*(∫u in (0:ℝ)..t,g u) ∧
    (∫p,W 0 p*f.potential 0 p ∂P)-(∫p,W t p*f.potential t p ∂P)≤2*exp 3*barD*g t := by
  intro P f barD W g N
  let Ω := E × VectorPath a b ι
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hμ := memLp_prior_of_nn_moment μ hm
  have hs : 0<sqrt (1-(1/64:ℝ)) := sqrt_pos.2 (by norm_num)
  have hp : (sqrt (1-(1/64:ℝ)))^2=1-1/64 := sq_sqrt (by norm_num)
  have dat := rebuilt_path_data μ hD₀ hm hη.le hη1 hab hs hp
  let Z := fun u p => forcingExtension hab (reverseSolutionPath μ hD₀ hm hη.le hab p) (a+u)
  let geo : ℝ × Ω → ℝ × E := fun p => (a+p.1,Z p.1 p.2)
  have cZ : Continuous (Function.uncurry Z) := by
    change Continuous (fun p : ℝ × Ω => reverseSolutionPath μ hD₀ hm hη.le hab p.2
      (projIcc a b hab (a+p.1)))
    exact ((continuous_reverseSolutionPath μ hD₀ hm hη.le hab).comp continuous_snd).eval
      (continuous_projIcc.comp (continuous_const.add continuous_fst))
  have cGeo : Continuous geo := (continuous_const.add continuous_fst).prodMk cZ
  have mH : Measurable (Function.uncurry f.trace) := by
    change Measurable ((fun p : ℝ × E => operatorTrace (posteriorCovariance μ p.1 p.2)) ∘ geo)
    exact (measurable_trace_posteriorCovariance μ).comp cGeo.measurable
  have mV : Measurable (Function.uncurry f.potential) := by
    change Measurable ((fun p : ℝ × E => occupationPotential μ (1/64) (sqrt (1-1/64)) p.1 p.2) ∘ geo)
    exact (occupation_contDiff_potential μ hμ (1/64) _).continuous.measurable.comp cGeo.measurable
  have mTilt : Measurable (Function.uncurry f.tilted) := by
    change Measurable ((fun p : ℝ × E => rebuiltTiltTheta μ (sqrt (1-1/64)) p.1 p.2) ∘ geo)
    exact (measurable_joint_occupation_tilted_theta μ _).comp cGeo.measurable
  have hbar : 0<barD := by
    have hD1 := (one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans hD
    dsimp [barD]
    positivity
  apply occupation_history_budget P f.speed f.trace f.potential f.tilted ht.1 hr (by linarith)
    hbar (exp_pos 3).le dat.1 mH mV mTilt dat.2.1
    (fun u _ p => ⟨(dat.2.2.2 u p).1,(dat.2.2.2 u p).2.1,(dat.2.2.2 u p).2.2.1⟩)
  intro u hu
  have inT : u∈Icc 0 (b-a) := ⟨hu.1,hu.2.trans ht.2⟩
  have inI : a+u∈Icc a b := ⟨by linarith only [hu.1],by linarith only [inT.2]⟩
  have mZu : Measurable (Z u) := by
    change Measurable (Z.uncurry ∘ fun p : Ω => (u,p))
    exact cZ.measurable.comp measurable_prodMk_left
  have law := extended_channel_marginal μ hD₀ hm hη hab (a+u) inI
  exact occupation_source_weight_moments P μ hs hp hδ (inI.2.trans hEnd) hD hq (Z u) mZu law
    f.speed dat.1 hu.1 hr (fun v _ p => (dat.2.2.2 v p).1)

end DiffusionLower.CurrentManuscript
