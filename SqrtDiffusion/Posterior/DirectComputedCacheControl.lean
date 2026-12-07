import SqrtDiffusion.Posterior.DirectComputedCacheHull
import SqrtDiffusion.Posterior.RetainedTrajectory.CCControl

/-! One-time analytic bounds for the actual direct integrated computed candidate.
Reuses the generic computed-cache Young/common-centre estimates. The family is
all 2J² direct auxiliary points. This is not a holomorphy or residual theorem.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual complex Gaussian-channel density at the direct computed candidate. -/
def directComputedDensity (J : ℕ) (s h : ℝ) (z mhat : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J) (u : ℂ) :
    EuclideanSpace ℝ ι → ℂ :=
  channelComplexTiltDensity prior s z
    (u-(s:ℂ),directComputedDisplacement J s h q d (mhat-Channel.posteriorMean prior s z) u)

/-- The generic computed-cache likelihood is exactly the actual direct-candidate density. -/
theorem directComputedDensity_eq_likelihood {J : ℕ} (hJ : J≠0) (s : ℝ) {h : ℝ}
    (hh : 0<h) {Cstar ρ : ℝ} (hC : 0<Cstar) (hρ : 0<ρ) (q : Fin J) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u≠0) (z mhat : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) :
    directComputedDensity prior J s h z mhat d q u =
      retainedTrajCCLikelihood prior s z (z-mhat) (hullTestedTime s h)
        (directComputedAuxPoint J h Cstar ρ z mhat d)
        (hullWeightsAt J s h Cstar ρ q u) (Predictor.hullEulerOffset s h u) := by
  symm
  exact retainedTrajCCLikelihood_eq_channelComplexTiltDensity prior s z (z-mhat)
    (hullTestedTime s h) (directComputedAuxPoint J h Cstar ρ z mhat d)
    (hullWeightsAt J s h Cstar ρ q u) (Predictor.hullEulerOffset s h u) _
    (fun y => directComputed_exponent_representation prior hJ s hh hC hρ q u hς z mhat d y)

variable {prior}

/-- Actual direct-candidate normalization, L² budget, computed-centre exponential moments
and covariance at every point of a closed panel ellipse. Accepted-test certificates,
cache error and scalar tilt margin are explicit inputs; hull admissibility is derived. -/
theorem directComputedDensity_control {J : ℕ} (hJ : J≠0) (s : ℝ) {h : ℝ}
    (hh : 0<h) (h3 : 3*h≤Real.log 2) {Cstar ρ : ℝ}
    (hC : 32≤Cstar) (hρ : 1≤ρ) (hρ' : ρ≤21/20) (q : Fin J) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (Predictor.directCoarseEndpoint J s h q.castSucc)
      (Predictor.directCoarseEndpoint J s h q.succ) ρ)
    (z mhat : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hmhat : ‖mhat-Channel.posteriorMean prior s z‖≤Ec)
    (hc : 64*‖Predictor.hullEulerOffset s h u‖*(retainedTrajCCBudget L D Q δ Ec +
      Real.log (16/((1/120)*min 1 L)))≤1/120) :
    let μ := Channel.posterior prior s z
    let H := directComputedDensity prior J s h z mhat d q u
    let σ := hullWeightsAt J s h Cstar ρ q u
    let c := Predictor.hullEulerOffset s h u
    let Jkl := ∑ i, (InformationTheory.klDiv μ
      (Channel.posterior prior (s+3*h) (directComputedAuxPoint J h Cstar ρ z mhat d i))).toReal
    let ε := ‖c‖*retainedTrajCCBudget L D Q δ Ec/(1/120)
    let M := 32*interpolationRemainderConstant 2*(∑ i, (σ i).re)*Jkl + 3584*ε^2
    (∫ y, H y ∂μ)=1 ∧
    (MemLp (fun y => H y-1) 2 μ ∧ (∫ y, ‖H y-1‖^2 ∂μ)≤M) ∧
    (∀ θ : ℝ, θ+‖c‖≤1/120 →
      Integrable (fun y => ‖H y‖*Real.exp (θ*eulerTiltStatistic (z-mhat)
        (Channel.posteriorFluctuation prior s z y))) μ ∧
      (∫ y, ‖H y‖*Real.exp (θ*eulerTiltStatistic (z-mhat)
        (Channel.posteriorFluctuation prior s z y)) ∂μ)≤4*Real.exp (retainedTrajCCBudget L D Q δ Ec)) ∧
    complexFrobeniusNorm (complexCenteredSecondMoment μ H
      (Channel.posteriorFluctuation prior s z))≤158*L := by
  obtain ⟨_,hς,_,hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hC0 : 0<Cstar := by linarith
  have hρ0 : 0<ρ := by linarith
  have he := directComputedDensity_eq_likelihood prior hJ s hh hC0 hρ0 q u hς z mhat d
  have key := retainedTrajCC_hull_control hT hmhat hσ hc
  dsimp only at key ⊢
  rw [he]
  exact ⟨key.1.1,key.2.1,key.2.2.1,key.2.2.2.1.1⟩

/-- Exact-centre exponential moment needed for subsequent recentering at the real candidate. -/
theorem directComputedDensity_exact_exp_moment {J : ℕ} (hJ : J≠0) (s : ℝ) {h : ℝ}
    (hh : 0<h) (h3 : 3*h≤Real.log 2) {Cstar ρ : ℝ}
    (hC : 32≤Cstar) (hρ : 1≤ρ) (hρ' : ρ≤21/20) (q : Fin J) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (Predictor.directCoarseEndpoint J s h q.castSucc)
      (Predictor.directCoarseEndpoint J s h q.succ) ρ)
    (z mhat : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hmhat : ‖mhat-Channel.posteriorMean prior s z‖≤Ec)
    (hc : 64*‖Predictor.hullEulerOffset s h u‖*(retainedTrajCCBudget L D Q δ Ec +
      Real.log (16/((1/120)*min 1 L)))≤1/120)
    {θ : ℝ} (hθ0 : 0≤θ) (hθ : 3/2*θ+‖Predictor.hullEulerOffset s h u‖≤1/120) :
    Integrable (fun y => ‖directComputedDensity prior J s h z mhat d q u y‖ *
      Real.exp (θ*channelExpMomentStatistic prior s z y)) (Channel.posterior prior s z) ∧
    (∫ y, ‖directComputedDensity prior J s h z mhat d q u y‖ *
      Real.exp (θ*channelExpMomentStatistic prior s z y) ∂Channel.posterior prior s z) ≤
      Real.exp (θ*(1/2*Ec^2))*(4*Real.exp (retainedTrajCCBudget L D Q δ Ec)) := by
  obtain ⟨_,hς,_,hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hC0 : 0<Cstar := by linarith
  have hρ0 : 0<ρ := by linarith
  rw [directComputedDensity_eq_likelihood prior hJ s hh hC0 hρ0 q u hς z mhat d]
  exact retainedTrajCC_exp_moment_exact_residual hT hmhat hσ hc hθ0 hθ

/-- The actual channel partition cannot vanish, since the derived density has unit mass. -/
theorem directComputedDensity_partition_ne_zero {J : ℕ} (hJ : J≠0) (s : ℝ) {h : ℝ}
    (hh : 0<h) (h3 : 3*h≤Real.log 2) {Cstar ρ : ℝ}
    (hC : 32≤Cstar) (hρ : 1≤ρ) (hρ' : ρ≤21/20) (q : Fin J) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (Predictor.directCoarseEndpoint J s h q.castSucc)
      (Predictor.directCoarseEndpoint J s h q.succ) ρ)
    (z mhat : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hmhat : ‖mhat-Channel.posteriorMean prior s z‖≤Ec)
    (hc : 64*‖Predictor.hullEulerOffset s h u‖*(retainedTrajCCBudget L D Q δ Ec +
      Real.log (16/((1/120)*min 1 L)))≤1/120) :
    partition (Channel.posterior prior s z) (fun y => Complex.exp
      (channelComplexTiltExponent prior s z
        (u-(s:ℂ),directComputedDisplacement J s h q d (mhat-Channel.posteriorMean prior s z) u) y))≠0 := by
  have hm := (directComputedDensity_control hJ s hh h3 hC hρ hρ' q hu z mhat d hT hmhat hc).1
  intro hz
  simp only [directComputedDensity,channelComplexTiltDensity,normalizedDensity,hz,
    div_zero,integral_zero] at hm
  exact zero_ne_one hm

end SqrtDiffusion.Posterior
