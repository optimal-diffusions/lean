import DiffusionLower.CurrentManuscript.OccupationCanonicalBudget
import DiffusionLower.CurrentManuscript.OccupationCanonicalFisher
import DiffusionLower.CurrentManuscript.OccupationSharpEnergyAlgebra
import DiffusionLower.CurrentManuscript.OccupationDriftIntegral
import DiffusionLower.CurrentManuscript.OccupationDrift

/-! G47 for the actual reverse diffusion and literal cap-3q weight. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 1000000

theorem occupation_canonical_weighted_energy (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b t δ D q rate : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0<η) (hη1 : η≤1) (hab : a≤b) (ht : t∈Icc 0 (b-a))
    (hδ : 0<δ) (hEnd : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D)
    (hq : 2≤q) (hr : 0<rate) (hSmallTime : rate*t≤q) (hSmallQ : rate*q≤1) :
    let P := (outputLaw μ a).prod (vectorPathLaw hab ι)
    let f := rebuiltPhysicalFields μ hD₀ hm hη.le hab (sqrt (1-1/64))
    let barD := 67108864*(D+q)
    let W := f.weight rate (3*q/2)
    let g := fun u => ∫p,W u p ∂P
    let N := (volume.restrict (Ioc 0 t)).prod P
    Integrable (Function.uncurry (fun u p => W u p*(f.speed u p)^2)) N ∧
      (∫p,W p.1 p.2*(f.speed p.1 p.2)^2 ∂N)≤
        10000*exp 3*barD*(g t+(1+rate^2*barD)*(∫u in (0:ℝ)..t,g u)) := by
  intro P f barD W g N
  let Ω := E × VectorPath a b ι
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let _ : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := inferInstance
  have hμ := memLp_prior_of_nn_moment μ hm
  have hs : 0<sqrt (1-(1/64:ℝ)) := sqrt_pos.2 (by norm_num)
  have hp : (sqrt (1-(1/64:ℝ)))^2=1-1/64 := sq_sqrt (by norm_num)
  have dat := rebuilt_path_data μ hD₀ hm hη.le hη1 hab hs hp
  have budget := occupation_canonical_history_budget μ hD₀ hm hη hη1 hab ht hδ hEnd hD hq hr.le
  have law := extended_channel_marginal μ hD₀ hm hη hab
  obtain ⟨iJ,iDrift⟩ := rebuilt_prefix_integrability μ hD₀ hm hη.le hη1 hab hs hp hδ hEnd hD
    (by positivity : 0≤3*q/2) hr.le ht law
  let en := fun p : ℝ × Ω => W p.1 p.2*(f.speed p.1 p.2)^2
  let j := fun p : ℝ × Ω => W p.1 p.2*f.fisher p.1 p.2
  let tilt := fun p : ℝ × Ω => W p.1 p.2*f.tilted p.1 p.2
  let hsq := fun p : ℝ × Ω => W p.1 p.2*(f.trace p.1 p.2)^2
  let drift := Function.uncurry (f.drift rate (3*q/2))
  change Integrable j N at iJ
  change Integrable drift N at iDrift
  have iEnergy : Integrable en N := budget.1
  have iTilt : Integrable tilt N := budget.2.1
  have iHsq : Integrable hsq N := budget.2.2.1
  have hDrift : (∫p,drift p ∂N)≤-(1-η)*(∫p,j p ∂N)+(1/8-η)*(∫p,en p ∂N)+
      63*(∫p,tilt p ∂N)+(rate^2/2)*(∫p,hsq p ∂N) := by
    apply occupation_integral_sharp_drift N drift j en tilt hsq η rate iDrift iJ iEnergy iTilt iHsq
    exact ae_of_all _ fun p => by
      let u := p.1
      let x := forcingExtension hab (reverseSolutionPath μ hD₀ hm hη.le hab p.2) (a+u)
      have hGen := occupation_generator_drift_sharp μ hμ η (1/64) (sqrt (1-1/64)) (a+u)
        hη.le hη1 hs (by norm_num) (by norm_num) hp x
      dsimp only at hGen
      rw [show ((1/64:ℝ)⁻¹-1)=63 by norm_num] at hGen
      have hGen' : f.generator u p.2≤-(1-η)*f.fisher u p.2-η*(f.speed u p.2)^2+63*f.tilted u p.2 := by
        change occupationGenerator μ η (1/64) (sqrt (1-1/64)) (a+u,x)≤_
        change occupationGenerator μ η (1/64) (sqrt (1-1/64)) (a+u,x)≤
          -(1-η)*posteriorFisherInformation μ (a+u) x-
            η*(sqrt (covarianceEnergy μ (a+u) x))^2+63*rebuiltTiltTheta μ (sqrt (1-1/64)) (a+u) x
        rw [sq_sqrt (covarianceEnergy_nonneg μ _ _)]
        simpa only [rebuiltTiltTheta,posteriorTheta] using hGen
      have hWP : 0≤W u p.2 := (exp_pos _).le
      have hβ : 0≤f.slope rate (3*q/2) u p.2 ∧ f.slope rate (3*q/2) u p.2≤rate*W u p.2 := by
        unfold RebuiltOccupationFields.slope
        split
        · exact ⟨mul_nonneg hr.le hWP,le_rfl⟩
        · exact ⟨le_rfl,mul_nonneg hr.le hWP⟩
      obtain ⟨hF,hFH,_,_,hV,_⟩ := dat.2.2.2 u p.2
      exact occupation_sharp_weighted_drift hWP hβ.1 hβ.2 (hF.trans hFH) hF hV hGen'
  have hIto := weighted_prefix μ hD₀ hm hη hη1 hab hδ hEnd hD
    (by positivity : 0≤3*q/2) hr.le t ht
  have hbar : 0<barD := by
    have hD1 := (one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans hD
    dsimp [barD]
    positivity
  have gNonneg u : 0≤g u := integral_nonneg (fun _ => (exp_pos _).le)
  have hFisher : η≤1/2 → (∫p,en p ∂N)/2-
      (18*rate*q*barD*g t)/8≤∫p,j p ∂N := by
    intro hHalf
    exact (occupation_canonical_integrated_fisher μ hD₀ hm hη hHalf hab ht hδ hEnd hD
      (by linarith) hr hSmallTime).2
  have hTiltNonneg : 0≤∫p,tilt p ∂N := integral_nonneg (fun p =>
    mul_nonneg (exp_pos _).le (dat.2.2.2 p.1 p.2).2.2.1)
  have hHsNonneg : 0≤∫p,hsq p ∂N := integral_nonneg (fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
  have hJNonneg : 0≤∫p,j p ∂N := integral_nonneg (fun p => mul_nonneg (exp_pos _).le
    (posteriorFisherInformation_nonneg μ (a+p.1) _))
  have hENonneg : 0≤∫p,en p ∂N := integral_nonneg (fun _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
  have hCostNonneg : 0≤18*rate*q*barD*g t := by
    have hq0 : 0≤q := by linarith
    have hg0 := gNonneg t
    positivity
  have hResult := occupation_source_energy_algebra hη.le hη1 hENonneg hJNonneg hTiltNonneg hHsNonneg
    hCostNonneg hbar (one_le_exp_iff.2 (by norm_num : (0:ℝ)≤3)) (gNonneg t)
    (intervalIntegral.integral_nonneg ht.1 (fun u _ => gNonneg u)) hSmallQ hDrift hIto hFisher
    le_rfl budget.2.2.2.1 budget.2.2.2.2
  exact ⟨iEnergy,hResult⟩

end DiffusionLower.CurrentManuscript
