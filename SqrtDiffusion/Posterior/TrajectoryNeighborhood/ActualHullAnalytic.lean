import SqrtDiffusion.Posterior.TrajectoryNeighborhood.ActualHullConvergence

/-! # Open nonvanishing domain and genuine holomorphy of posterior hull moments -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology
namespace SqrtDiffusion.Posterior
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The open slab supported by the actual starting exponential moment. -/
def trajectoryCoefficientSlab : Set (Option κ → ℂ) :=
  {a | (∀ i, 0 < (a (some i)).re) ∧ 2 * ∑ i, (a (some i)).re < 1 ∧
    2 * ‖a none‖ < 1/32}

theorem isOpen_trajectoryCoefficientSlab : IsOpen (trajectoryCoefficientSlab (κ := κ)) := by
  have h1 : IsOpen {a : Option κ → ℂ | ∀ i, 0 < (a (some i)).re} := by
    simpa only [ofPred_forall, Function.comp_def] using isOpen_iInter_of_finite
      (fun i : κ => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply (some i))))
  have h2 : IsOpen {a : Option κ → ℂ | 2 * ∑ i, (a (some i)).re < 1} :=
    isOpen_lt (continuous_const.mul (continuous_finsetSum _ (fun i _ =>
      Complex.continuous_re.comp (continuous_apply (some i))))) continuous_const
  have h3 : IsOpen {a : Option κ → ℂ | 2 * ‖a none‖ < 1/32} :=
    isOpen_lt (continuous_const.mul ((continuous_apply none).norm)) continuous_const
  exact h1.inter (h2.inter h3)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)

/-- Actual weighted convergence follows on the entire coefficient slab. -/
theorem trajectoryCoefficientSlab_hullDomain {E : Type*} [NormedAddCommGroup E]
    {D : ℝ} (hexp : PosteriorExpMoment prior s z (1/32) D)
    {V : EuclideanSpace ℝ ι → E}
    (hV : AEStronglyMeasurable V (Channel.posterior prior s z))
    (hbound : ∀ y, ‖V y‖ ≤ 1 + channelExpMomentStatistic prior s z y)
    {a : Option κ → ℂ} (ha : a ∈ trajectoryCoefficientSlab) :
    (fun i => (a i).re) ∈ interior
      (hullDomain (Channel.posterior prior s z) V (trajStat prior s z u x)) := by
  have he : trajCoeff (fun i => a (some i)) (a none) = a := by
    funext i; cases i <;> rfl
  simpa only [he] using mem_interior_hullDomain_traj prior s z u x hexp hV hbound
    (fun i => a (some i)) (a none) ha.1 ha.2.1 ha.2.2

/-- No nonvanishing premise is hidden in the definition of convergence. -/
def actualHullOpen : Set (Option κ → ℂ) :=
  trajectoryCoefficientSlab ∩
    (hullIntegral (Channel.posterior prior s z) (fun _ => (1:ℂ)) (trajStat prior s z u x)) ⁻¹' {0}ᶜ

/-- The constant-weight partition is holomorphic on the full convergence slab. -/
theorem differentiableOn_actualHullPartition {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ
      (hullIntegral (Channel.posterior prior s z) (fun _ => (1:ℂ)) (trajStat prior s z u x))
      trajectoryCoefficientSlab := by
  exact differentiableOn_hullIntegral aestronglyMeasurable_const
    (measurable_trajStat prior s z u x) isOpen_trajectoryCoefficientSlab
    (fun i => (differentiable_apply i).differentiableOn)
    (fun _ ha => trajectoryCoefficientSlab_hullDomain prior s z u x hexp aestronglyMeasurable_const
      (fun y => by simpa using channelExpMomentStatistic_nonneg (prior := prior) s z y) ha)

theorem isOpen_actualHullOpen {D : ℝ} (hexp : PosteriorExpMoment prior s z (1/32) D) :
    IsOpen (actualHullOpen prior s z u x) :=
  (differentiableOn_actualHullPartition prior s z u x hexp).continuousOn.isOpen_inter_preimage
    isOpen_trajectoryCoefficientSlab isClosed_singleton.isOpen_compl

/-- Genuine normalized moments are holomorphic on the derived open nonzero-partition domain. -/
theorem differentiableOn_actualHullMoment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) {V : EuclideanSpace ℝ ι → E}
    (hV : AEStronglyMeasurable V (Channel.posterior prior s z))
    (hbound : ∀ y, ‖V y‖ ≤ 1 + channelExpMomentStatistic prior s z y) :
    DifferentiableOn ℂ
      (normalizedHullIntegral (Channel.posterior prior s z) V (trajStat prior s z u x))
      (actualHullOpen prior s z u x) := by
  apply differentiableOn_normalizedHullIntegral hV (measurable_trajStat prior s z u x)
    (isOpen_actualHullOpen prior s z u x hexp) (fun i => (differentiable_apply i).differentiableOn)
  · intro a ha
    exact trajectoryCoefficientSlab_hullDomain prior s z u x hexp aestronglyMeasurable_const
      (fun y => by simpa using channelExpMomentStatistic_nonneg (prior := prior) s z y) ha.1
  · intro a ha
    exact trajectoryCoefficientSlab_hullDomain prior s z u x hexp hV hbound ha.1
  · intro a ha
    exact ha.2

/-- Pointwise actual likelihoods have the same open analytic domain. -/
theorem differentiableOn_actualHullDensity {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) (y : EuclideanSpace ℝ ι) :
    DifferentiableOn ℂ (fun a => Complex.exp (hullExponent a (trajStat prior s z u x) y) /
      hullIntegral (Channel.posterior prior s z) (fun _ => (1:ℂ)) (trajStat prior s z u x) a)
      (actualHullOpen prior s z u x) := by
  exact differentiableOn_hullDensity (measurable_trajStat prior s z u x)
    (isOpen_actualHullOpen prior s z u x hexp) (fun i => (differentiable_apply i).differentiableOn)
    (fun _ ha => trajectoryCoefficientSlab_hullDomain prior s z u x hexp aestronglyMeasurable_const
      (fun y => by simpa using channelExpMomentStatistic_nonneg (prior := prior) s z y) ha.1)
    (fun _ ha => ha.2) y
end SqrtDiffusion.Posterior
