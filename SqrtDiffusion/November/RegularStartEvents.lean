import SqrtDiffusion.Channel.PosteriorThetaConditional
import SqrtDiffusion.Channel.CovarianceDerivative
import SqrtDiffusion.Channel.MomentDomination
import SqrtDiffusion.November.RegularStartFlowJets

open MeasureTheory Set Real
open SqrtDiffusion.Channel
open scoped ENNReal ContDiff
set_option maxHeartbeats 1200000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι


/-- Equation (local-moments), with the absolute exponent 1/32. -/
def startP1 (π₀ : Measure E) [IsProbabilityMeasure π₀] (s K : ℝ) : Set E := {z | posteriorThetaExponentialMoment π₀ s z ≤ exp K}

theorem measurableSet_startP1 (π₀ : Measure E) [IsProbabilityMeasure π₀] (s K : ℝ) : MeasurableSet (startP1 π₀ s K) :=
by
  have hm : Measurable (posteriorThetaExponentialMoment π₀ s) := by
    convert (measurable_posteriorThetaExponentialMoment π₀).comp (show Measurable (fun z : E => (s,z)) from by fun_prop) using 1
    rfl
  change MeasurableSet {z : E | posteriorThetaExponentialMoment π₀ s z≤exp K}
  exact measurableSet_le hm (measurable_const (a:=exp K))

/-- The exact failure of P1 under the actual start law, with the covering
dimension of the prior support, at every admissible time. -/
theorem startP1_failure (π₀ : Measure E) [IsProbabilityMeasure π₀] {s δ ℓ₀ Cconf : ℝ} (hδ : 0<δ) (hs : s≤ -log δ/2) (hℓ : 0≤ℓ₀)
    (μ : Measure E) (marginal : μ=outputLaw π₀ s) :
    μ.real (startP1 π₀ s (max 16 Cconf * (intrinsicDimension (Fintype.card ι) δ π₀.support + ℓ₀)))ᶜ
      ≤ exp (-(Cconf*ℓ₀)) := by
  subst μ
  let d := intrinsicDimension (Fintype.card ι) δ π₀.support
  have hd : 0≤d := zero_le_one.trans (one_le_intrinsicDimension _ _ _)
  have scale : 16*d+Cconf*ℓ₀≤max 16 Cconf*(d+ℓ₀) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ)
  apply le_trans (measureReal_mono (s₂ := {z | exp (16*d+Cconf*ℓ₀)≤posteriorThetaExponentialMoment π₀ s z}) ?_)
  · exact posteriorThetaExponentialMoment_markov π₀ hδ hs _
  · intro z hz
    change ¬ posteriorThetaExponentialMoment π₀ s z ≤ exp (max 16 Cconf*(d+ℓ₀)) at hz
    exact (exp_le_exp.mpr scale).trans (lt_of_not_ge hz).le

theorem startP1_nominal_moment (π₀ : Measure E) [IsProbabilityMeasure π₀] {s K c : ℝ} {z : E} (hz : z∈startP1 π₀ s K) (hc : c≤1/32) :
    Integrable (fun x ↦ exp (c*‖posteriorFluctuation π₀ s z x‖^2)) (posterior π₀ s z) ∧
    (∫ x,exp (c*‖posteriorFluctuation π₀ s z x‖^2) ∂posterior π₀ s z)≤exp K := by
  have dom (x : E) : exp (c*‖posteriorFluctuation π₀ s z x‖^2) ≤ exp ((1/32:ℝ)*posteriorTheta π₀ s z x) := by
    apply exp_le_exp.mpr
    apply le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    unfold posteriorTheta
    linarith [abs_nonneg (inner ℝ (z-posteriorMean π₀ s z) (posteriorFluctuation π₀ s z x))]
  have hm : Measurable (fun x ↦ posteriorFluctuation π₀ s z x) :=
    (measurable_posteriorFluctuation π₀).comp ((measurable_const (a:=(s,z))).prodMk (measurable_id (α:=E)))
  have hi := integrable_posterior_theta_exp π₀ s z
  have small := hi.mono' ((hm.norm.pow_const 2).const_mul c).exp.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using dom x))
  exact ⟨small,(integral_mono small hi dom).trans hz⟩



/-- P2 in Eulerian jet coordinates. The following equivalence supplies its
literal time-derivative formulation, including both endpoints. -/
def startP2 (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s H : ℝ) (hH : 0<H) (rP : ℕ) (τ₀ L cA Cd Cr Cf : ℝ) : Set E := {z | ∀ τ∈Icc 0 H,
  (∀ k≤rP+1, ‖startVelocityJet π₀ k (s+τ,startFlow π₀ hD hm s H hH.le z τ) -
    exp τ • posteriorMean π₀ s z‖ ≤ Cd*(cA*sqrt L)*(k.factorial:ℝ)*(Cr/(τ+τ₀))^k) ∧
  sqrt (covarianceEnergy π₀ (s+τ) (startFlow π₀ hD hm s H hH.le z τ))≤Cf*L}

theorem mem_startP2_iff (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s H : ℝ) (hH : 0<H) (rP : ℕ) (τ₀ L cA Cd Cr Cf : ℝ) (z : E) :
    z∈startP2 π₀ hD hm s H hH rP τ₀ L cA Cd Cr Cf ↔
    let Z := startFlow π₀ hD hm s H hH.le z
    let Δ := fun τ ↦ Z τ-z-(exp τ-1) • posteriorMean π₀ s z
    ∀ τ∈Icc 0 H, (∀ k≤rP+1, ‖iteratedDerivWithin (k+1) Δ (Icc 0 H) τ‖≤
      Cd*(cA*sqrt L)*(k.factorial:ℝ)*(Cr/(τ+τ₀))^k) ∧ sqrt (covarianceEnergy π₀ (s+τ) (Z τ))≤Cf*L := by
  simp only [startP2,mem_ofPred_eq]
  constructor <;> intro h τ ht <;> refine ⟨?_,(h τ ht).2⟩ <;> intro k hk
  · rw [start_displacement_jet π₀ hD hm s H hH z k τ ht]
    exact (h τ ht).1 k hk
  · rw [← start_displacement_jet π₀ hD hm s H hH z k τ ht]
    exact (h τ ht).1 k hk

theorem isClosed_startP2 (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s H : ℝ) (hH : 0<H) (rP : ℕ) (τ₀ L cA Cd Cr Cf : ℝ) (hπ : MemLp id 2 π₀) :
    IsClosed (startP2 π₀ hD hm s H hH rP τ₀ L cA Cd Cr Cf) := by
  have mean (u : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (posteriorMean π₀ u) :=
    (contDiff_posteriorMean_joint π₀).comp (contDiff_const.prodMk contDiff_id)
  have cov (u : ℝ) : Continuous (posteriorCovariance π₀ u) := by
    rw [show posteriorCovariance π₀ u = fderiv ℝ (posteriorMean π₀ u) from funext (fun z => (fderiv_posteriorMean π₀ hπ u z).symm)]
    exact (mean u).continuous_fderiv (by simp)
  have energy (u : ℝ) : Continuous (covarianceEnergy π₀ u) :=
    (show Continuous (fun C : E →L[ℝ] E => operatorTrace (C.comp C)) by fun_prop).comp (cov u)
  have jet (τ : ℝ) (k : ℕ) : Continuous (fun z : E => ‖startVelocityJet π₀ k
      (s+τ,startFlow π₀ hD hm s H hH.le z τ) - exp τ • posteriorMean π₀ s z‖) := by
    have pair : Continuous (fun z : E => (s+τ,startFlow π₀ hD hm s H hH.le z τ)) :=
      continuous_const.prodMk (continuous_startFlow_start π₀ hD hm s H hH.le τ)
    have left := (smooth_startVelocityJet π₀ k).continuous.comp pair
    have right := (mean s).continuous.const_smul (exp τ)
    exact (left.sub right).norm
  simp only [startP2,ofPred_forall,ofPred_and]
  refine isClosed_iInter (fun τ => isClosed_iInter (fun _ => IsClosed.inter ?_ ?_))
  · exact isClosed_iInter (fun k => isClosed_iInter (fun _ => isClosed_le (jet τ k)
      (continuous_const (y:=Cd*(cA*sqrt L)*(k.factorial:ℝ)*(Cr/(τ+τ₀))^k))))
  · exact isClosed_le (((energy (s+τ)).comp (continuous_startFlow_start π₀ hD hm s H hH.le τ)).sqrt) continuous_const

end SqrtDiffusion.November
