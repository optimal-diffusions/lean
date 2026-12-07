import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartOffsetData
import SqrtDiffusion.Parameters.CoarseTwoStartHullBudget

/-! # Genuine second moments of the actual family about its first starting center -/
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

/-- Every actual combined member has an integrable common-center second moment ≤24L. -/
theorem coarseTwoStart_common_second_moment (n : ℕ) (hn : n≤m)
    (i : Bool × Option (HullIndex J)) :
    (∀ j k, Integrable (fun y =>
      Channel.posteriorFluctuation prior s (z (w false)) y j *
      Channel.posteriorFluctuation prior s (z (w false)) y k)
      (coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i)) ∧
    Real.sqrt (frobeniusSq (secondMomentMatrix
      (μ := coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i)
      (Channel.posteriorFluctuation prior s (z (w false)))))≤24*L := by
  have hd := coarseTwoStartDensity_control prior hJ s h Cstar (fun j => z (w j)) n i
  have hU : MemLp (Channel.posteriorFluctuation prior s (z (w false))) 2
      (coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i) :=
    memLp_posteriorFluctuation_posterior (prior := prior) s (z (w false)) _ _
  refine ⟨integrable_real_coordinate_products _ hU,?_⟩
  have hY : MemLp (fun y => Real.exp s • y) 2
      (coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i) :=
    memLp_signal_posterior prior s _ _
  have hc := coarseHullVertex_signal_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs
    (w i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have hm' := coarseTwoStart_pair_mean prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn i (false,none)
  change ‖(∫ y, Real.exp s • y ∂coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i)-
    (∫ y, Real.exp s • y ∂Channel.posterior prior s (z (w false)))‖≤Real.sqrt (12*L) at hm'
  rw [←Channel.posteriorMean_eq_integral] at hm'
  have hs := pow_le_pow_left₀ (norm_nonneg _) hm' 2
  rw [Real.sq_sqrt (by have := p.tolerance_pos; positivity : 0≤12*L)] at hs
  have hb := sqrt_density_reference_secondMoment_le_covariance_add_mean_sq
    (coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i)
    (coarseTwoStartDensity prior hJ s h Cstar (fun j => z (w j)) n i)
    hd.2.2.2.2 hd.1 (fun y => (hd.2.2.1 y).le) hd.2.1 hd.2.2.2.1
    (fun y => Real.exp s • y) (measurable_signal s) hY (Channel.posteriorMean prior s (z (w false)))
  have he := realWeightedSecondMoment_eq_secondMomentMatrix
    (μ := Channel.posterior prior s (z (w false)))
    (coarseTwoStartDensity prior hJ s h Cstar (fun j => z (w j)) n i)
    (Channel.posteriorFluctuation prior s (z (w false))) hd.1
    (Filter.Eventually.of_forall fun y => (hd.2.2.1 y).le)
  have hlaw : positiveWeightMeasure (Channel.posterior prior s (z (w false)))
      (coarseTwoStartDensity prior hJ s h Cstar (fun j => z (w j)) n i)=
      coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i := hd.2.2.2.2.symm
  rw [hlaw] at he
  change Real.sqrt (frobeniusSq (realWeightedSecondMoment _ _
    (Channel.posteriorFluctuation prior s (z (w false)))))≤_ at hb
  rw [he] at hb
  change Real.sqrt (frobeniusSq (realCenteredSecondMoment
    (coarseTwoStartLaw prior hJ s h Cstar (fun j => z (w j)) n i)
    (fun y => Real.exp s • y)))≤12*L at hc
  exact hb.trans (by linarith)

end SqrtDiffusion.Algorithm.Execution
