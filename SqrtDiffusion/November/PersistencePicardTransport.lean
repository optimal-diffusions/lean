import SqrtDiffusion.November.PersistenceMovingCharge
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1000000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The spatial inputs to the manuscript's finite-iterate transport
argument at one complex time. All norms concern the actual projected
displacement field. -/
structure PersistenceSpatialBounds (π₀ : Measure E) [IsProbabilityMeasure π₀] (s k a B₀ B₁ ε : ℝ)
    (S : Set E) (b : E→E) (D : E→E→L[ℝ]E) : Prop where
  measurable_derivative : Measurable D
  derivative : ∀ z∈S,HasFDerivWithinAt b (D z) S z
  amplitude : ∀ z∈S,‖b z‖≤B₀
  energy : ∀ z∈S,transportHS (D z)≤B₁^2
  two_start : ∀ z∈S,∀ z'∈S,k*‖b z'-b z‖≤ε*‖(z'-z)+(k*a) • (posteriorMean π₀ s z'-posteriorMean π₀ s z)‖

/-- The far-time finite-iterate charge for the actual complex likelihood.
The right side is an absolute constant if the displayed scalar budget M
is absolute. It has no transport-integral premise. -/
theorem persistence_picard_far_charge (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p L B₀ B₁ ε M : ℝ} (hp : 0≤p) (hL : 0≤L) (h₁ : 0≤B₁) (he : ε<1)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L) (t : ℂ) (d : E→E×E) (md : Measurable d)
    (D : ℝ→E→E→L[ℝ]E) :
    let k := 4*p
    let a := fun σ => transportSign σ (Complex.exp t-1)
    let c := fun σ => -transportSign σ ((Complex.exp t-1)^2)/2
    let b := fun σ z => transportSignedField t σ (d z)
    (∀ σ∈({-1,1}:Finset ℝ),PersistenceSpatialBounds π₀ s k (a σ) B₀ B₁ ε S (b σ) (D σ)) →
    (∀ σ∈({-1,1}:Finset ℝ), let w := k*|c σ|+k^2*(a σ)^2
      0≤a σ ∧ k*(a σ*L+B₁)≤1/2 ∧ w≤1/32 ∧ k*|c σ| * (32*K)+k^2*B₀^2+
        4*k^2*((a σ)^2*L^2+B₁^2)+32*w*K≤M) →
    (∫⁻ z in S,ENNReal.ofReal (exp (startPicardPotential π₀ s p z t (d z))) ∂outputLaw π₀ s)
      ≤1+4*(1+ENNReal.ofReal (exp M)) := by
  intro k a c b geom cal
  let μ := outputLaw π₀ s
  let ν := posterior π₀ s
  let B := fun z x => startPicardExponent π₀ s z t (d z) x
  let I := fun (σ : ℝ) z => ∫⁻ x,ENNReal.ofReal (exp (p*transportSign σ (B z x))) ∂ν z
  have mb σ : Measurable (b σ) := by
    change Measurable (fun z => (_:ℝ) • (d z).1+(_:ℝ) • (d z).2)
    fun_prop
  have mB : Measurable (fun w : E×E => B w.1 w.2) := by
    have mU : Measurable (fun w : E×E => posteriorFluctuation π₀ s w.1 w.2) := by
      convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun p : E×E => ((s,p.1),p.2)) by fun_prop) using 1
      rfl
    have mm : Measurable (fun w : E×E => posteriorMean π₀ s w.1) := by
      convert (measurable_posteriorMean π₀).comp (show Measurable (fun p : E×E => (s,p.1)) by fun_prop) using 1
      rfl
    have mc : Measurable (fun w : E×E => operatorTrace (posteriorCovariance π₀ s w.1)) := by
      convert (measurable_trace_posteriorCovariance π₀).comp (show Measurable (fun p : E×E => (s,p.1)) by fun_prop) using 1
      rfl
    dsimp only [B,startPicardExponent]
    fun_prop (disch := assumption)
  have mI σ : Measurable (I σ) := by
    have mf : Measurable (fun w : E×E => ENNReal.ofReal (exp (p*transportSign σ (B w.1 w.2)))) := by
      dsimp only [transportSign];fun_prop (disch := assumption)
    convert mf.lintegral_kernel_prod_right' (κ:=posterior π₀ s) using 1
  have signed σ (hs : σ∈({-1,1}:Finset ℝ)) : (∫⁻ z in S,I σ z ∂μ)≤2*(1+ENNReal.ofReal (exp M)) := by
    obtain ⟨ha,hsm,hpr,hcal⟩ := cal σ hs
    have g := geom σ hs
    have c' := persistence_displaced_charge π₀ hπ hp ha hL h₁ he S hS good low (b σ) (D σ) (mb σ)
      g.measurable_derivative g.derivative g.amplitude g.energy g.two_start hsm hpr hcal
    dsimp only [I,B,ν]
    simp_rw [transport_moving_exponent]
    exact c'
  have slice z : Measurable (B z) := by
    convert mB.comp (show Measurable (fun x : E => (z,x)) by fun_prop) using 1
    rfl
  have dom z : ENNReal.ofReal (exp (startPicardPotential π₀ s p z t (d z)))≤1+(I 1 z+I (-1) z) :=
    transport_two_signs (ν z) p (B z) (slice z)
  apply (lintegral_mono (μ:=μ.restrict S) dom).trans
  rw [lintegral_add_left measurable_const,lintegral_add_left (mI 1)]
  have one : (∫⁻ _ in S,(1:ℝ≥0∞) ∂μ)≤1 := by simpa using (setLIntegral_le_lintegral S (fun _ : E => (1:ℝ≥0∞)) (μ:=μ))
  apply le_trans (add_le_add one (add_le_add (signed 1 (by simp)) (signed (-1) (by simp))))
  apply le_of_eq
  ring
end SqrtDiffusion.November
