import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCovarianceCore
import SqrtDiffusion.Posterior.WeightedCovarianceControl

/-! # Genuine physical-coordinate covariance of the restored actual family -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : Bool → H) (m : ℕ)
variable (hg : ∀ i, CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z (w i)) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior (w i)))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w false))=
  coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w true)))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision


variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ)
include hn hlam

/-- On each original closed ellipse, the restored actual density has covariance ≤768L. -/
theorem coarseTwoStart_offset_covariance
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) (hp : MemLp id 2 prior) :
    WeightedCovarianceControl (Channel.posterior prior s (z (w false)))
      (coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u)
      (fun y => Real.exp s • y) 5 (768*L) := by
  have hd := coarseTwoStart_hull_absolute_domination prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu
  have h1 := (coarseTwoStartHull_density_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2.1
  have hc := coarseTwoStart_offset_common_covariance_of_absolute prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hp hd h1
    (coarseTwoStart_offset_scalar_bound hJ s h Cstar p.step_pos h3 hC q hu)
  have hn := coarseTwoStart_offset_normalized prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hUm := measurable_posteriorFluctuation (prior := prior) s (z (w false))
  have hcert := weightedCovarianceControl_add_const _ _ hc.1 hUm hc.2.1 hn.2.2
    hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 (Channel.posteriorMean prior s (z (w false)))
  simpa only [Channel.posteriorFluctuation,sub_add_cancel] using hcert

/-- The startup join is proved separately; no ellipse membership at `u=s` is assumed. -/
theorem coarseTwoStart_offset_startup_covariance (hp : MemLp id 2 prior) :
    WeightedCovarianceControl (Channel.posterior prior s (z (w false)))
      (coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam (s:ℂ))
      (fun y => Real.exp s • y) 5 (768*L) := by
  have hd := coarseTwoStart_startup_absolute_domination prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have hstart := coarseTwoStart_offset_startup prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have h1 : (∫ y, coarseTwoStartHullDensity prior hJ s h Cstar (fun j => z (w j)) n q lam (s:ℂ) y
      ∂Channel.posterior prior s (z (w false)))=1 := by
    rw [←hstart.2.2.2];exact hstart.2.2.1
  have hbound : ‖hullEulerOffset s h (s:ℂ)‖≤34*h^2 := by
    have hz : Predictor.hullEulerOffset s h (s:ℂ)=0 := by
      simp [Predictor.hullEulerOffset,hullScale]
    rw [hz,norm_zero]
    positivity
  have hc := coarseTwoStart_offset_common_covariance_of_absolute prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam (s:ℂ) hp hd h1 hbound
  have hUm := measurable_posteriorFluctuation (prior := prior) s (z (w false))
  have hcert := weightedCovarianceControl_add_const _ _ hc.1 hUm hc.2.1 hstart.2.2.1
    hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 (Channel.posteriorMean prior s (z (w false)))
  simpa only [Channel.posteriorFluctuation,sub_add_cancel] using hcert

end SqrtDiffusion.Algorithm.Execution
