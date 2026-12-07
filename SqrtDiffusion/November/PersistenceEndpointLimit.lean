import SqrtDiffusion.November.PersistenceControlledPrefix

open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The physical covariance excursion at a fixed time is open; its
probability under a weak limit needs no boundary-null hypothesis. -/
theorem isOpen_persistence_high (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (u threshold : ℝ) :
    IsOpen {x | threshold < sqrt (covarianceEnergy π₀ u x)} := by
  have mean : ContDiff ℝ (⊤ : ℕ∞) (posteriorMean π₀ u) :=
    (contDiff_posteriorMean_joint π₀).comp (contDiff_const.prodMk contDiff_id)
  have cov : Continuous (posteriorCovariance π₀ u) := by
    rw [show posteriorCovariance π₀ u = fderiv ℝ (posteriorMean π₀ u) from
      funext (fun z => (fderiv_posteriorMean π₀ hπ u z).symm)]
    exact mean.continuous_fderiv (by simp)
  have e : Continuous (covarianceEnergy π₀ u) :=
    (show Continuous (fun C : E →L[ℝ] E => operatorTrace (C.comp C)) by fun_prop).comp cov
  exact isOpen_lt continuous_const (continuous_sqrt.comp e)

/-- Passage from the concrete finite feedback laws to an endpoint weak limit,
with the manuscript constants and the actual open high-covariance event. -/
theorem persistenceGrid_limit_high (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hπ : MemLp id 2 π₀)
    (s H η R : ℝ) (hH : 0≤H) (z : E) (t : ℕ → ℕ → ℝ) (n : ℕ → ℕ)
    (zero : ∀ j,t j 0=0) (inc : ∀ j,Monotone (t j)) {τ p : ℝ}
    (endtime : ∀ j,t j (n j)=τ) (he : 0<η) (hR : 0≤R) (hp : 0≤p)
    (budget : (1+2*p)*(τ*R^2/(2*η))≤1) (threshold : ℝ)
    (P : ProbabilityMeasure E) (Q : ℕ → ProbabilityMeasure E)
    (laws : ∀ j,(Q j : Measure E)=persistenceGridEndpoint π₀ hD hm s H η R hH z (t j) (n j))
    (weak : Tendsto Q atTop (𝓝 P)) :
    let high := {x | threshold<sqrt (covarianceEnergy π₀ (s+τ) x)}
    (P : Measure E) high ≤ windowExp 1*regularStartAffineEndpoint π₀ hD hm s H hH η τ z high+windowExp (-p) := by
  intro high
  have op : IsOpen high := isOpen_persistence_high π₀ hπ _ _
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak op).trans
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro j
  let φ := high.indicator (fun _ => (1 : ℝ≥0∞))
  have mf : Measurable φ := measurable_const.indicator op.measurableSet
  have bound (x) : φ x≤1 := by
    classical
    by_cases hx : x∈high <;> simp [φ,hx]
  have result := persistenceGrid_bounded_loss π₀ hD hm s H η R hH z (t j) (zero j) (inc j)
    (n j) he hR hp (by simpa only [endtime] using budget) φ mf bound
  rw [laws]
  simpa only [φ,lintegral_indicator op.measurableSet,lintegral_const,one_mul,
    Measure.restrict_apply_univ,endtime] using result

/-- The continuous explicit Gaussian realization supplies the endpoint law in
the nominal data interface, using only the earlier regular-start hypotheses. -/
theorem persistenceGaussian_nominalData (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H η τ τ₀ L cA Cd Cr Cf K c T k : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hH : 0<H)
    (rangeη : η∈Icc 0 1) (time : τ∈Icc 0 H) (rP : ℕ) (z : E)
    (p2 : z∈startP2 π₀ hD hm s H hH rP τ₀ L cA Cd Cr Cf)
    (p1lag : startFlow π₀ hD hm s H hH.le z ((1-η)*τ)∈startP1 π₀ (s+((1-η)*τ)) K)
    (hc : c≤1/32) (hK : 1≤K) (radius : 8*K≤c*T)
    (small : k*((exp (η*τ))^2-1)*T≤1) (short : 2*(η*τ)≤log 2)
    (offsetBudget : (Cd*(cA*sqrt L))^2≤T) :
    WindowNominalData π₀ ((persistenceGaussianLaw π₀ hD hm s H η hH.le rangeη.1 z).map
      (fun w => w ⟨s+τ,by linarith only [time.1],by linarith only [time.2]⟩)) (s+τ) k c Cf L := by
  rw [persistenceGaussian_eval π₀ hD hm s H η hH.le rangeη.1 z time]
  exact regularStart_nominalData π₀ hD hm hH rangeη time rP z p2 p1lag hc hK radius small short offsetBudget

end SqrtDiffusion.November
