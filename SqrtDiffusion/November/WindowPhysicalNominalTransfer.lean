import SqrtDiffusion.November.WindowGaussianRegularTail
import SqrtDiffusion.November.VisitCapPhysicalWindowMeans

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Probability
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Local nominal data of the exact guide. μ is its Gaussian endpoint law.
Every covariance or exponential-moment hypothesis here is at the nominal
point; none concerns a random endpoint of a Gaussian or clipped path. -/
def WindowNominalData (π₀ : Measure E) [IsProbabilityMeasure π₀] (μ : Measure E)
    (s k c C L : ℝ) : Prop :=
  ∃ (u a b T K : ℝ) (x anchor : E),
    0≤a ∧ 0<b ∧ b^2=1+a ∧ b^2≤2 ∧ 1≤K ∧ 8*K≤c*T ∧ k*a*T≤1 ∧
    ‖anchor-posteriorMean π₀ u x‖^2≤T ∧ s=u+log b ∧
    μ=(stdGaussian E).map (fun g : E ↦ b⁻¹ • (x+a • anchor+sqrt a • g)) ∧
    Integrable (fun v ↦ exp (c*‖posteriorFluctuation π₀ u x v‖^2)) (posterior π₀ u x) ∧
    (∫ v,exp (c*‖posteriorFluctuation π₀ u x v‖^2) ∂posterior π₀ u x)≤exp K ∧
    covarianceEnergy π₀ u x≤(C*L)^2

/-- Gaussian end of the regular-row comparison in the persistence lemma. -/
theorem window_nominal_endpoint_tail (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (μ : Measure E) {s k c C L A : ℝ} (hk : 1≤k) (hc : 0<c)
    (hL : 1≤L) (hA : 0≤A) (cal : 8*exp 3*(exp 1*C^2+16/c^2)≤(A/16)^2)
    (data : WindowNominalData π₀ μ s k c C L) :
    μ.real {x | A*L/16<sqrt (covarianceEnergy π₀ s x)} ≤ exp (-k) := by
  obtain ⟨u,a,b,T,K,x,anchor,ha,hb,prec,bmax,hK,radius,small,offset,rfl,rfl,ie,em,nom⟩ := data
  have mh := measurableSet_lt (measurable_const (a := A*L/16)) (measurable_covarianceEnergy π₀ (u+log b)).sqrt
  rw [map_measureReal_apply (by fun_prop) mh]
  exact window_affine_regular_tail π₀ hπ u a b k c T K C L A x anchor ha hb prec bmax hk hc hK hL hA
    radius small offset cal ie em nom

/-- Deterministic-time physical segment using the true Gaussian covariance
bound from nominal controls and the separate clipped-kernel loss inputs. -/
theorem physical_window_from_nominal (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a r s v b : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (ar : a≤r) (rs : r≤s) (sv : s≤v) (vb : v≤b)
    (G R : E → Measure (VectorPath r v ι)) [∀ z, IsProbabilityMeasure (R z)]
    (reg : Set E) (mreg : MeasurableSet reg) (k c C L A δ₀ ρ δH : ℝ)
    (hk : 1≤k) (hc : 0<c) (hL : 1≤L) (hA : 0≤A) (hρ : 0≤ρ) (hH : 0≤δH)
    (cal : 8*exp 3*(exp 1*C^2+16/c^2)≤(A/16)^2) :
    let hab := (ar.trans (rs.trans sv)).trans vb
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let F := visitCovariance π₀ hD hm hη hab
    let low := {z | sqrt (covarianceEnergy π₀ r z)≤L}
    let e := fun p : VectorPath r v ι ↦ p ⟨s,rs,sv⟩
    let high := {p | A*L/16<sqrt (covarianceEnergy π₀ s (e p))}
    (visitStateLaw π₀ hD hm hη ar).real (low \ reg) ≤ δ₀ →
    (∀ z∈low ∩ reg,WindowNominalData π₀ ((G z).map e) s k c C L) →
    (∀ z∈low ∩ reg,(R z).real high≤exp 1*(G z).real high+ρ) →
    (∀ z∈low ∩ reg,squaredHellinger (reversePathKernel π₀ hD hm hη (rs.trans sv) z) (R z)≤δH) →
    P.real {p | A*L/16<F s p ∧ F r p≤L}≤δ₀+2*(exp 1*exp (-k)+ρ)+2*δH := by
  intro hab P F low e high excl data loss hell
  have me : Measurable e := ContinuousMap.measurable_eval _
  have mh := measurableSet_lt (measurable_const (a := A*L/16)) (measurable_covarianceEnergy π₀ s).sqrt
  have mt : MeasurableSet high := mh.preimage me
  have ml : MeasurableSet low := measurableSet_le (measurable_covarianceEnergy π₀ r).sqrt measurable_const
  have gbd z (hz : z∈low ∩ reg) : (G z).real high≤exp (-k) := by
    have out := window_nominal_endpoint_tail π₀ (memLp_prior_of_nn_moment π₀ hm) ((G z).map e)
      hk hc hL hA cal (data z hz)
    rwa [map_measureReal_apply me mh] at out
  have joint := two_time_persistence_transfer P
    (fun p ↦ reverseSolutionPath π₀ hD hm hη hab p ⟨r,ar,(rs.trans sv).trans vb⟩)
    (fun p ↦ forcingRestriction ar vb (reverseSolutionPath π₀ hD hm hη hab p))
    (measurable_reverseSolutionPath_eval π₀ hD hm hη hab _)
    ((measurable_forcingRestriction ar vb).comp (measurable_reverseSolutionPath π₀ hD hm hη hab))
    (visitStateLaw π₀ hD hm hη ar) (reversePathKernel π₀ hD hm hη (rs.trans sv))
    (physical_persistence_segment_law π₀ hD hm hη ar (rs.trans sv) vb)
    G R low high reg ml mt mreg δ₀ (exp (-k)) ρ δH (exp_pos _).le hρ hH excl gbd loss hell
  apply (measureReal_mono (μ := P) _).trans joint
  intro p hp
  change A*L/16<F s p ∧ F r p≤L at hp
  simpa only [Set.mem_ofPred_eq,low,high,e,forcingRestriction_apply,F,visitCovariance,forcingExtension_of_mem hab _ (show r∈Icc a b from ⟨ar,(rs.trans sv).trans vb⟩),
    forcingExtension_of_mem hab _ (show s∈Icc a b from ⟨ar.trans rs,sv.trans vb⟩)] using hp.symm

end SqrtDiffusion.November
