import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCovariance
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Posterior.ChannelComplexTiltObservables

/-! # Actual complex spatial-chord likelihood and dimension-free covariance -/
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

/-- The raw full chord exponential, its partition, and its normalized density are identified
under only the original two endpoint good histories and the inherited source scale. -/
theorem coarseTwoStart_chord_identification
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) (hp : MemLp id 2 prior) :
    CoarseTwoStartDensityIdentification prior hJ s h Cstar (fun j => z (w j)) n q lam u
      (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q lam u) := by
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  have he := coarseTwoStart_exponent_identity prior hJ s h Cstar (fun j => z (w j)) n q lam u
    p.step_pos (lt_of_lt_of_le (by norm_num) hC) hς
  have h1 := (coarseTwoStartHull_density_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2.1
  have hi := (coarseTwoStart_offset_partition_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp).1
  have hz := (coarseTwoStart_offset_normalized prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp).1
  refine coarseTwoStart_density_identification_of_exponent prior hJ s h Cstar (fun j => z (w j)) n q lam u
    (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q lam u) ?_ h1 hi hz
  intro y
  rw [he y,Complex.exp_add]
  rfl

/-- Genuine normalized moments and covariance belong to the actual chord likelihood. -/
theorem coarseTwoStart_chord_covariance
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) (hp : MemLp id 2 prior) :
    WeightedCovarianceControl (Channel.posterior prior s (z (w false)))
      (channelComplexTiltDensity prior s (z (w false))
        (coarseTwoStartChordParameter prior hJ s h (fun j => z (w j)) n q lam u))
      (fun y => Real.exp s • y) 5 (768*L) := by
  have hid := coarseTwoStart_chord_identification prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hc := coarseTwoStart_offset_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  exact hc.congr_ae _ (measurable_channelComplexTiltDensity prior s _ _) hid.density_eq

/-- Separate startup identifies the genuine canonical chord, retaining the raw natural partition. -/
theorem coarseTwoStart_chord_startup_identification :
    CoarseTwoStartDensityIdentification prior hJ s h Cstar (fun j => z (w j)) n q lam (s:ℂ)
      (channelComplexRealParameter 0 (lam • (z (w true)-z (w false)))) := by
  have hs := coarseTwoStart_offset_startup prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have h1 : (∫ y, coarseTwoStartHullDensity prior hJ s h Cstar (fun j => z (w j)) n q lam (s:ℂ) y
      ∂Channel.posterior prior s (z (w false)))=1 := by
    rw [←hs.2.2.2];exact hs.2.2.1
  have hi : Integrable (coarseTwoStartOffsetWeight prior hJ s h Cstar (fun j => z (w j)) n q lam (s:ℂ))
      (Channel.posterior prior s (z (w false))) := by
    rw [coarseTwoStart_offset_weight_startup,←hs.2.2.2]
    exact hs.2.1
  have hz : coarseTwoStartOffsetPartition prior hJ s h Cstar (fun j => z (w j)) n q lam (s:ℂ)≠0 := by
    rw [hs.1];exact one_ne_zero
  refine coarseTwoStart_density_identification_of_exponent prior hJ s h Cstar (fun j => z (w j)) n q lam (s:ℂ)
    (channelComplexRealParameter 0 (lam • (z (w true)-z (w false)))) ?_ h1 hi hz
  intro y
  rw [coarseTwoStart_startup_exponent_identity prior hJ s h Cstar (fun j => z (w j)) n q lam y,Complex.exp_add]
  rfl

include q in
/-- Startup covariance is proved separately, without an ellipse-at-start hypothesis. -/
theorem coarseTwoStart_chord_startup_covariance (hp : MemLp id 2 prior) :
    WeightedCovarianceControl (Channel.posterior prior s (z (w false)))
      (channelComplexTiltDensity prior s (z (w false))
        (channelComplexRealParameter 0 (lam • (z (w true)-z (w false)))))
      (fun y => Real.exp s • y) 5 (768*L) := by
  have hid := coarseTwoStart_chord_startup_identification prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam
  have hc := coarseTwoStart_offset_startup_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam hp
  exact hc.congr_ae _ (measurable_channelComplexTiltDensity prior s _ _) hid.density_eq

end SqrtDiffusion.Algorithm.Execution
