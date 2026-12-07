import SqrtDiffusion.November.PersistenceRetainedTail
import SqrtDiffusion.November.PersistenceConeTuning

open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Uniform control of the first physical Picard velocity along the
whole complex domain outside the base-iteration exceptional set.
This is the genuine posterior at displacement zero. -/
theorem persistence_origin_velocity_exit (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p L H γ τ₀ b : ℝ} (hK : 1≤K) (hp : 2≤p) (hL : 0≤L) (hH : H≤1/16)
    (hg : γ∈Icc 0 (1/8192:ℝ)) (hτ : τ₀∈Icc 0 H)
    (dim : (p*H)^2*K≤1/16384) (cov : p*H*L≤1/128) (origin : 6144*γ*p*τ₀*K≤1) (hb : 1≤b)
    (amp : b/p∈Icc 0 (1/256:ℝ)) (precision : p*H≤1/512)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L) :
    let ν := posterior π₀ s
    let U := posteriorFluctuation π₀ s
    let f := fun z t x => Complex.exp (startPicardExponent π₀ s z t 0 x)
    (outputLaw π₀ s).real {z∈S | ∃ t∈startPicardDomain H γ τ₀,∃ v : E,‖v‖=1 ∧
      (8/3)*sqrt (12*(b/p))*sqrt L<
        ‖Complex.exp t*(∫ x,(f z t x-1)*(⟪v,U z x⟫_ℝ:ℂ) ∂ν z)/(∫ x,f z t x ∂ν z)‖}
      ≤(5+4*exp 1)/exp b := by
  intro ν U f
  have out := persistence_zero_exit_mass_scaled π₀ hπ hK (by linarith only [hp]) hL hH hg hτ dim cov origin hb S hS good low
  apply (measureReal_mono _).trans out
  rintro z ⟨hz,t,ht,v,hv,bad⟩
  refine ⟨hz,t,ht,?_⟩
  by_contra! safe
  have bound := (persistence_cone_bounds hH ⟨hg.1,by linarith only [hg.2]⟩ hτ ht).1
  exact bad.not_ge (persistence_retained_velocity_projection π₀ hπ (good hz) hp t 0 (by linarith only [bound,hH])
    (V:=0) (by simp) (by nlinarith only [mul_le_mul_of_nonneg_left bound (show 0≤p by linarith),precision])
    safe amp (low z hz) v hv)
end SqrtDiffusion.November
