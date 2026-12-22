import SqrtDiffusion.CurrentUpper.Occupation

/-! Pathwise uniqueness transfers the covariance tail to every continuous
solution with the source independent initial observation and Brownian law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Posterior
open scoped ENNReal
variable {ι : Type} [Fintype ι]

def pathCovarianceOccupation (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {a b : ℝ} (hab : a≤b) (w : VectorPath a b ι) : ℝ :=
  ∫ r in a..b,Real.sqrt (frobeniusSq (channelCovarianceMatrix prior r (forcingExtension hab w r)))

theorem measurable_pathCovarianceOccupation
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {a b D : ℝ} (hab : a≤b)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D) :
    Measurable (pathCovarianceOccupation prior hab) := by
  have hx : Continuous (fun p : ℝ×VectorPath a b ι => forcingExtension hab p.2 p.1) := by
    change Continuous (fun p : ℝ×VectorPath a b ι => p.2 (projIcc a b hab p.1))
    exact continuous_snd.eval (continuous_projIcc.comp continuous_fst)
  have hp : Continuous (fun p : ℝ×VectorPath a b ι => (p.1,forcingExtension hab p.2 p.1)) :=
    continuous_fst.prodMk hx
  have hr := (SqrtDiffusion.November.occupation_continuous_F prior
    (memLp_prior_of_nn_moment prior hm)).comp hp
  have hF : Measurable (fun p : ℝ×VectorPath a b ι =>
      Real.sqrt (covarianceEnergy prior p.1 (forcingExtension hab p.2 p.1))) := hr.measurable
  have hh := (hF.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Ioc a b))).measurable.sub
    (hF.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Ioc b a))).measurable
  unfold pathCovarianceOccupation
  simp_rw [current_covarianceEnergy_eq]
  convert hh using 1
  funext w
  rfl

/-- Literal source tail for every continuous solution of the displayed SDE.
The sole law premise is the actual joint initial-observation/Brownian law;
the path itself need not be assumed measurable, since uniqueness supplies
an almost-everywhere measurable representative. -/
theorem integrated_covariance_tail_solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {D η a b δ ds q : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (hη : 0<η) (hη1 : η≤1) (hab : a<b) (hδ : 0<δ) (hend : b≤-Real.log δ/2)
    (hintr : intrinsicDimension (Fintype.card ι) δ prior.support≤ds) (hds : 0≤ds)
    (hq : 2≤q) (hcritical : q^3≤(b-a)*ds)
    (initial : Ω → EuclideanSpace ℝ ι) (B X : Ω → VectorPath a b ι)
    (mSeed : Measurable (fun ω => (initial ω,B ω)))
    (hSeed : μ.map (fun ω => (initial ω,B ω))=(outputLaw prior a).prod (vectorPathLaw hab.le ι))
    (hEq : ∀ᵐ ω ∂μ,∀ t : Icc a b,X ω t=initial ω+Real.sqrt (2*η) •
      (B ω t-B ω ⟨a,le_rfl,hab.le⟩)+
      ∫ r in a..(t:ℝ),reverseDrift prior η r (forcingExtension hab.le (X ω) r)) :
    μ.real {ω | occupationConstant*(Real.sqrt ((b-a)*(q+(b-a))*(ds+q))+q)<
      ∫ r in a..b,Real.sqrt (frobeniusSq (channelCovarianceMatrix prior r (forcingExtension hab.le (X ω) r)))}≤
      Real.exp (-2*q) := by
  let seed := fun ω => (initial ω,B ω)
  let P := (outputLaw prior a).prod (vectorPathLaw hab.le ι)
  let bound := occupationConstant*(Real.sqrt ((b-a)*(q+(b-a))*(ds+q))+q)
  let event := {p : EuclideanSpace ℝ ι×VectorPath a b ι |
    bound<pathCovarianceOccupation prior hab.le (reverseSolutionPath prior hD hm hη.le hab.le p)}
  have hpath : ∀ᵐ ω ∂μ,X ω=reverseSolutionPath prior hD hm hη.le hab.le (seed ω) := by
    filter_upwards [hEq] with ω hω
    exact ((reverse_sde_deterministic_start prior hD hm hη.le hab.le (initial ω)).2.2 (B ω)).2.2.2 (X ω) hω
  have hmeas : MeasurableSet event := measurableSet_lt measurable_const
    ((measurable_pathCovarianceOccupation prior hab.le hm).comp
      (measurable_reverseSolutionPath prior hD hm hη.le hab.le))
  have hevent : {ω | bound<pathCovarianceOccupation prior hab.le (X ω)}=ᵐ[μ] seed ⁻¹' event := by
    filter_upwards [hpath] with ω hω
    change (bound<pathCovarianceOccupation prior hab.le (X ω))=
      (bound<pathCovarianceOccupation prior hab.le (reverseSolutionPath prior hD hm hη.le hab.le (seed ω)))
    rw [hω]
  have hmass : μ.real (seed ⁻¹' event)=P.real event := by
    have hseed' : μ.map seed=P := hSeed
    rw [← hseed',map_measureReal_apply mSeed hmeas]
  change μ.real {ω | bound<pathCovarianceOccupation prior hab.le (X ω)}≤_
  rw [measureReal_congr hevent,hmass]
  exact integrated_covariance_tail_canonical prior hD hm hη hη1 hab hδ hend hintr hds hq hcritical

end SqrtDiffusion.CurrentUpper
