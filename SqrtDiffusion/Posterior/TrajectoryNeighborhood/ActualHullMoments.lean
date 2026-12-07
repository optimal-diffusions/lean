import SqrtDiffusion.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.Posterior.ChannelComplexTiltCovariance

/-! # Genuine density moments on the derived posterior hull domain -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)

/-- The normalized hull moment is the actual density integral, including integrability. -/
theorem actualHullMoment_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) {V : EuclideanSpace ℝ ι → E}
    (hV : AEStronglyMeasurable V (Channel.posterior prior s z))
    (hbound : ∀ y, ‖V y‖ ≤ 1 + channelExpMomentStatistic prior s z y)
    {σ : κ → ℂ} {c : ℂ} (ha : trajCoeff σ c ∈ trajectoryCoefficientSlab) :
    Integrable (fun y => hullLikelihood prior s z u x σ c y • V y)
      (Channel.posterior prior s z) ∧
    normalizedHullIntegral (Channel.posterior prior s z) V (trajStat prior s z u x)
      (trajCoeff σ c) = ∫ y, hullLikelihood prior s z u x σ c y • V y
        ∂Channel.posterior prior s z := by
  have hdom := trajectoryCoefficientSlab_hullDomain prior s z u x hexp hV hbound ha
  have hi := integrable_hull_of_mem_domain hV (measurable_trajStat prior s z u x)
    (interior_subset hdom)
  refine ⟨integrable_normalizedDensity_smul hi, ?_⟩
  rw [hullLikelihood, integral_normalizedDensity_smul]
  simp only [normalizedHullIntegral, hullIntegral, partition, smul_eq_mul, mul_one]

/-- Coordinate projection recovers the actual complex weighted mean. -/
theorem actualHullMoment_apply {D : ℝ} (hexp : PosteriorExpMoment prior s z (1/32) D)
    {σ : κ → ℂ} {c : ℂ} (ha : trajCoeff σ c ∈ trajectoryCoefficientSlab) (i : ι) :
    normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
      (trajStat prior s z u x) (trajCoeff σ c) i =
    complexWeightedMean (Channel.posterior prior s z) (hullLikelihood prior s z u x σ c)
      (Channel.posteriorFluctuation prior s z) i := by
  have hm : AEStronglyMeasurable (fun y => realEuclideanComplexification
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable
    (measurable_posteriorFluctuation (prior := prior) s z).aestronglyMeasurable
  have h := actualHullMoment_eq_integral prior s z u x hexp hm
    (fun y => by simpa only [LinearIsometry.norm_map] using
      norm_fluctuation_le_one_add_statistic prior s z y) ha
  rw [h.2]
  have he := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm h.1
  exact he.symm

/-- The coordinate second moment is a genuine integral on the same slab. -/
theorem actualHullMoment_second {D : ℝ} (hexp : PosteriorExpMoment prior s z (1/32) D)
    {σ : κ → ℂ} {c : ℂ} (ha : trajCoeff σ c ∈ trajectoryCoefficientSlab) (i j : ι) :
    Integrable (fun y => hullLikelihood prior s z u x σ c y *
      ((Channel.posteriorFluctuation prior s z y i * Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ))
      (Channel.posterior prior s z) ∧
    normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => ((Channel.posteriorFluctuation prior s z y i *
        Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ))
      (trajStat prior s z u x) (trajCoeff σ c) =
      complexSecondMoment (Channel.posterior prior s z) (hullLikelihood prior s z u x σ c)
        (Channel.posteriorFluctuation prior s z) i j := by
  have hm : Measurable (fun y => ((Channel.posteriorFluctuation prior s z y i *
      Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ)) := by
    unfold Channel.posteriorFluctuation; fun_prop
  simpa only [smul_eq_mul, complexSecondMoment] using
    actualHullMoment_eq_integral prior s z u x hexp hm.aestronglyMeasurable
      (fun y => norm_fluctuation_product_le_one_add_statistic prior s z y i j) ha
end SqrtDiffusion.Posterior
