import SqrtDiffusion.CurrentUpper.SourceProbabilityMargins
import SqrtDiffusion.CurrentUpper.SourceTraceBridge

/-! Geometric source prefix conclusions imply the measurable numerical
gate used for the next independent Gaussian draw. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem source_geometry_mem_gate (prior : Measure E) [IsProbabilityMeasure prior]
    {ca amp σ cSigma D η h ell u : ℝ} (hca : 0<ca) (hamp : 0<amp) (hσ : 0<σ)
    (hD : 1≤D) (hη : 0<η) (hη1 : η≤1) (hh : 0<h) (hell : 1≤ell)
    (hσell : σ*ell=cSigma) (hreserve : cSigma≤sourceProbabilityReserve ca amp)
    (hlo : σ/(2*D)≤h) (hhi : h≤σ/max (Real.sqrt D) (η*D))
    (y x β : E)
    (hdist : ‖x-y‖≤h*Real.sqrt (η*(4*σ/h))/2)
    (hproxy : ‖β-SqrtDiffusion.Channel.posteriorMean prior u y‖≤2*Real.sqrt (4*σ/h))
    (hanchor : ‖β-SqrtDiffusion.Channel.posteriorMean prior u x‖≤3*Real.sqrt (4*σ/h))
    (hflowbudget : sourceRadialBudget prior regularTubeExponent u y≤
      ENNReal.ofReal (Real.exp (sourceProbabilityMomentConstant amp*D)))
    (hbudget : sourceRadialBudget prior regularTubeExponent u x≤
      ENNReal.ofReal (Real.exp (sourceProbabilityMomentConstant amp*D)))
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x))≤
      regularTubeConstant (sourceRegularityCoefficient amp)*(4*σ/h)) :
    ()∈sourceNumericalGate prior u (ca*η*h) ell regularTubeExponent (sourceProbabilityMomentConstant amp) D
      (regularTubeConstant (sourceRegularityCoefficient amp)*(4*σ/h)) 1
      (fun _ : Unit => y) (fun _ => x) (fun _ => β) := by
  let lev := 4*σ/h
  let εh := Real.sqrt (η*lev)
  let a := ca*η*h
  have hm := source_probability_scalar_margins hca hamp hσ hD hη hη1 hh hell hσell hreserve hlo hhi
  have ha : 0<a := hm.1
  have hlev : 1≤lev := hm.2.1
  have hlevD : lev≤8*D := hm.2.2.1
  have hlev0 : 0≤lev := zero_le_one.trans hlev
  have hD0 : 0≤D := zero_le_one.trans hD
  have hC : 9≤sourceProbabilityMomentConstant amp := le_max_left _ _
  have hroot : Real.sqrt lev≤3*Real.sqrt D := by
    have hs := Real.sq_sqrt hlev0
    have ht := Real.sq_sqrt hD0
    nlinarith only [hs,ht,hlevD,Real.sqrt_nonneg lev,Real.sqrt_nonneg D]
  refine ⟨?_,?_,?_,?_,hbudget,hcov⟩
  · have hs := pow_le_pow_left₀ (norm_nonneg (x-y)) hdist 2
    have hd := div_le_div_of_nonneg_right hs ha.le
    exact (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hell)).trans hm.2.2.2.2.2.1
  · have hs := pow_le_pow_left₀ (norm_nonneg (β-SqrtDiffusion.Channel.posteriorMean prior u y)) hproxy 2
    have hd := mul_le_mul_of_nonneg_left hs ha.le
    exact (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hell)).trans hm.2.2.2.2.2.2.1
  · have ht := sourceRadialBudget_trace_le prior regularTube_constants_pos.2.1 y hflowbudget
    exact (mul_le_mul_of_nonneg_left ht ha.le).trans hm.2.2.2.2.2.2.2
  · have ht := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg D)
    exact hanchor.trans (by nlinarith only [hroot,ht])

end SqrtDiffusion.CurrentUpper
