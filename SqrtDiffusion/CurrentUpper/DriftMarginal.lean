import SqrtDiffusion.CurrentUpper.DriftMoment

/-! The Gaussian remainder estimate is an estimate under the actual
reference marginal, using its proved query law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Oracle
open scoped ENNReal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem residual_marginal_of_query_law (prior : Measure E) [IsProbabilityMeasure prior]
    (s eta tau p B : ℝ) (x cache vel : E) (ν : Measure E)
    (hlaw : ν=(stdGaussian E).map (fun g => estimateQuery (referenceTilt eta tau) x
      (Real.exp (lag eta tau) • cache) g))
    (hLp : MemLp (referenceResidual prior s eta tau x cache vel) (ENNReal.ofReal p) (stdGaussian E))
    (hb : lpNorm (referenceResidual prior s eta tau x cache vel) (ENNReal.ofReal p) (stdGaussian E)≤B) :
    let f:=fun y => (1+eta) • Channel.posteriorMean prior (s+tau) y-
      forcing eta tau cache (vel-Real.exp (lag eta tau) • cache)
    MemLp f (ENNReal.ofReal p) ν ∧ lpNorm f (ENNReal.ofReal p) ν≤B := by
  intro f
  let query:=fun g : E => estimateQuery (referenceTilt eta tau) x (Real.exp (lag eta tau) • cache) g
  have hq : Measurable query:=by unfold query estimateQuery; fun_prop
  have hm : Measurable (fun y : E => Channel.posteriorMean prior (s+tau) y):=
    (measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hf : Measurable f:=(hm.const_smul (1+eta)).sub measurable_const
  rw [hlaw]
  constructor
  · exact (memLp_map_measure_iff hf.aestronglyMeasurable hq.aemeasurable).mpr hLp
  · rw [← toReal_eLpNorm,eLpNorm_map_measure hf.aestronglyMeasurable hq.aemeasurable]
    exact hb

end SqrtDiffusion.CurrentUpper
