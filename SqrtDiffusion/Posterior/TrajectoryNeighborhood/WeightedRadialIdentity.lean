import SqrtDiffusion.Posterior.ChannelCenteredJeffreys
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Representation
import SqrtDiffusion.Posterior.WeightedEulerRadial

/-! # Actual centered exponents identify the weighted radial derivative

The finite family has one common full-measure event for all coefficients.
Actual direct hull representations discharge the algebraic identification;
genuine convergence is then supplied independently by the weighted hypotheses.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem weightedEulerCenteredExponent_posterior_ae
    (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι) :
    ∀ᵐ y ∂Channel.posterior prior s z, ∀ (σ : κ → ℂ) (c : ℂ),
      weightedEulerCenteredExponent (Channel.posterior prior s z)
        (fun i => Channel.posterior prior (u i) (x i)) σ
        (trajStat prior s z u x none) c y =
      hullExponent (trajCoeff σ c) (trajStat prior s z u x) y := by
  have hall : ∀ᵐ y ∂Channel.posterior prior s z, ∀ i : κ,
      llr (Channel.posterior prior (u i) (x i)) (Channel.posterior prior s z) y +
        (klDiv (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i))).toReal =
      channelTestedExponent prior s z (u i) (x i) y -
        ∫ w, channelTestedExponent prior s z (u i) (x i) w ∂Channel.posterior prior s z :=
    Filter.eventually_all.mpr (fun i => centered_llr_posterior_pair prior s (u i) z (x i))
  filter_upwards [hall] with y hy
  intro σ c
  rw [hullExponent_traj]
  unfold weightedEulerCenteredExponent weightedEulerExponent weightedEulerCenter interpolationExponent
  calc
    _ = c*(trajStat prior s z u x none y : ℂ) +
        ∑ i, σ i*((llr (Channel.posterior prior (u i) (x i)) (Channel.posterior prior s z) y +
          (klDiv (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i))).toReal : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
      ring
    _ = _ := by simp only [hy]; rfl

theorem hullExponent_eq_channelCenteredTiltExponent_of_representation
    (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)
    (σ : κ → ℂ) (c : ℂ) (p : EulerTiltParameter ι)
    (hrep : ∀ y, channelComplexTiltExponent prior s z p y =
      ∑ i, σ i*(trajTestedExponent prior s z u x i y : ℂ) +
        c*(trajStat prior s z u x none y : ℂ)) :
    hullExponent (trajCoeff σ c) (trajStat prior s z u x) =
      channelCenteredTiltExponent prior s z p := by
  have hi (i : κ) : Integrable (fun y => (trajTestedExponent prior s z u x i y : ℂ))
      (Channel.posterior prior s z) :=
    (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp
      (integrable_channelEulerTiltExponent_posterior prior s (u i-s) s z _ z)
  have hS : Integrable (fun y => (trajStat prior s z u x none y : ℂ))
      (Channel.posterior prior s z) :=
    (@RCLike.ofRealLI ℂ _).toContinuousLinearMap.integrable_comp
      ((integrable_channelComplexTilt_signal prior s z).const_inner (z-Channel.posteriorMean prior s z))
  have hmean : (∫ y, (trajStat prior s z u x none y : ℂ) ∂Channel.posterior prior s z) = 0 := by
    change (∫ y, (⟪z-Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫ : ℂ)
      ∂Channel.posterior prior s z) = 0
    rw [integral_complex_ofReal, integral_inner (integrable_channelComplexTilt_signal prior s z),
      Channel.integral_posteriorFluctuation]
    simp
  have he : (∫ y, channelComplexTiltExponent prior s z p y ∂Channel.posterior prior s z) =
      ∑ i, σ i*(∫ y, trajTestedExponent prior s z u x i y ∂Channel.posterior prior s z : ℝ) := by
    simp_rw [hrep]
    rw [integral_add (integrable_finsetSum _ (fun i _ => (hi i).const_mul _)) (hS.const_mul _),
      integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
    simp only [integral_const_mul, integral_complex_ofReal, hmean, mul_zero, add_zero]
  funext y
  rw [channelCenteredTiltExponent, he, hrep, hullExponent_traj]
  simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
  change c*(trajStat prior s z u x none y : ℂ) + _ = _
  ring

theorem hullExponent_hull_eq_channelCenteredTiltExponent {J : ℕ} (hJ : J≠0)
    (s : ℝ) {h : ℝ} (hh : 0<h) {Cstar ρ : ℝ} (hC : 0<Cstar) (hρ : 0<ρ)
    (q : Fin J) (u : ℂ) (hς : Predictor.hullTotalWeight s h u≠0)
    (z : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι) :
    hullExponent (trajCoeff (hullWeightsAt J s h Cstar ρ q u) (Predictor.hullEulerOffset s h u))
      (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar ρ z d)) =
      channelCenteredTiltExponent prior s z (u-(s:ℂ), hullDisplacement J s h q d u) :=
  hullExponent_eq_channelCenteredTiltExponent_of_representation prior s z _ _ _ _ _
    (hull_exponent_representation prior hJ s hh hC hρ q u hς z d)

theorem weightedEulerCenteredExponent_eq_channelCentered_of_representation_ae
    (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)
    (σ : κ → ℂ) (c : ℂ) (p : EulerTiltParameter ι)
    (hrep : ∀ y, channelComplexTiltExponent prior s z p y =
      ∑ i, σ i*(trajTestedExponent prior s z u x i y : ℂ) +
        c*(trajStat prior s z u x none y : ℂ)) :
    weightedEulerCenteredExponent (Channel.posterior prior s z)
      (fun i => Channel.posterior prior (u i) (x i)) σ (trajStat prior s z u x none) c =ᵐ[Channel.posterior prior s z]
      channelCenteredTiltExponent prior s z p := by
  filter_upwards [weightedEulerCenteredExponent_posterior_ae prior s z u x] with y hy
  rw [hy, hullExponent_eq_channelCenteredTiltExponent_of_representation prior s z u x σ c p hrep]

/-- Multiplication by chi acts on the whole centered exponent, including the Euler term. -/
theorem weightedEulerCenteredDensity_eq_channelCentered_of_representation_ae
    (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)
    (σ : κ → ℂ) (c : ℂ) (p : EulerTiltParameter ι)
    (hrep : ∀ y, channelComplexTiltExponent prior s z p y =
      ∑ i, σ i*(trajTestedExponent prior s z u x i y : ℂ) +
        c*(trajStat prior s z u x none y : ℂ)) (χ : ℂ) :
    normalizedDensity (Channel.posterior prior s z)
      (fun y => Complex.exp (χ * weightedEulerCenteredExponent (Channel.posterior prior s z)
        (fun i => Channel.posterior prior (u i) (x i)) σ (trajStat prior s z u x none) c y)) =ᵐ[Channel.posterior prior s z]
    normalizedDensity (Channel.posterior prior s z)
      (fun y => Complex.exp (χ * channelCenteredTiltExponent prior s z p y)) := by
  apply normalizedDensity_congr_ae
  filter_upwards [weightedEulerCenteredExponent_eq_channelCentered_of_representation_ae prior s z u x σ c p hrep] with y hy
  rw [hy]

theorem deriv_weightedEulerLogPartition_eq_channelJeffreys_of_representation
    (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)
    (σ : κ → ℂ) (c : ℂ) (p : EulerTiltParameter ι)
    (hrep : ∀ y, channelComplexTiltExponent prior s z p y =
      ∑ i, σ i*(trajTestedExponent prior s z u x i y : ℂ) +
        c*(trajStat prior s z u x none y : ℂ))
    {Θ : EuclideanSpace ℝ ι → ℝ} {θ D : ℝ}
    (h : WeightedEulerHyp (Channel.posterior prior s z)
      (fun i => Channel.posterior prior (u i) (x i)) σ (trajStat prior s z u x none) Θ θ D)
    (hsmall : 2*weightedEulerPartitionConstant*weightedEulerKL (Channel.posterior prior s z)
      (fun i => Channel.posterior prior (u i) (x i)) σ+32*(‖c‖*D/θ)≤1/16) :
    Integrable (fun y => channelComplexTiltDensity prior s z p y * channelCenteredTiltExponent prior s z p y)
      (Channel.posterior prior s z) ∧
    deriv (weightedEulerLogPartition (Channel.posterior prior s z)
      (fun i => Channel.posterior prior (u i) (x i)) σ (trajStat prior s z u x none) c) 1 =
      channelComplexCenteredJeffreys prior s z p := by
  have hPhi := weightedEulerCenteredExponent_eq_channelCentered_of_representation_ae prior s z u x σ c p hrep
  have hDen := weightedEulerCenteredDensity_eq_channelCentered_of_representation_ae prior s z u x σ c p hrep 1
  simp only [one_mul, channelCenteredTiltExponent_density] at hDen
  have hprod := hDen.mul hPhi
  obtain ⟨hi, hd⟩ := h.deriv_logPartition_one_eq_integral c hsmall
  exact ⟨hi.congr hprod, hd.trans (integral_congr_ae hprod)⟩

theorem deriv_weightedEulerLogPartition_hull_eq_channelJeffreys {J : ℕ} (hJ : J≠0)
    (s : ℝ) {h : ℝ} (hh : 0<h) {Cstar ρ : ℝ} (hC : 0<Cstar) (hρ : 0<ρ)
    (q : Fin J) (u : ℂ) (hς : Predictor.hullTotalWeight s h u≠0)
    (z : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    {Θ : EuclideanSpace ℝ ι → ℝ} {θ D : ℝ}
    (hweighted : WeightedEulerHyp (Channel.posterior prior s z)
      (fun i => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar ρ z d i))
      (hullWeightsAt J s h Cstar ρ q u)
      (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar ρ z d) none) Θ θ D)
    (hsmall : 2*weightedEulerPartitionConstant*weightedEulerKL (Channel.posterior prior s z)
      (fun i => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar ρ z d i))
      (hullWeightsAt J s h Cstar ρ q u)+32*(‖Predictor.hullEulerOffset s h u‖*D/θ)≤1/16) :
    Integrable (fun y => channelComplexTiltDensity prior s z (u-(s:ℂ),hullDisplacement J s h q d u) y *
      channelCenteredTiltExponent prior s z (u-(s:ℂ),hullDisplacement J s h q d u) y)
      (Channel.posterior prior s z) ∧
    deriv (weightedEulerLogPartition (Channel.posterior prior s z)
      (fun i => Channel.posterior prior (s+3*h) (hullAuxPoint prior J s h Cstar ρ z d i))
      (hullWeightsAt J s h Cstar ρ q u)
      (trajStat prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar ρ z d) none)
      (Predictor.hullEulerOffset s h u)) 1 =
      channelComplexCenteredJeffreys prior s z (u-(s:ℂ),hullDisplacement J s h q d u) :=
  deriv_weightedEulerLogPartition_eq_channelJeffreys_of_representation prior s z _ _ _ _ _
    (hull_exponent_representation prior hJ s hh hC hρ q u hς z d) hweighted hsmall

end SqrtDiffusion.Posterior
