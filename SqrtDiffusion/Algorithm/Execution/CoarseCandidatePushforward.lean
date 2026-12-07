import SqrtDiffusion.Algorithm.Execution.CoarseCandidateDensity
import SqrtDiffusion.Algorithm.Execution.CoarseInjectivity
import SqrtDiffusion.Oracle.NominalLawDomination

/-! # Actual real-candidate pushforward on measurable retained starting sets

The measurable carrier is explicit. No measurability of the image of an arbitrary
history event is inferred. All derivative, injectivity and pointwise-density
premises of change of variables are proved from the literal good prefix.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters Predictor
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior p h3 hC heps hepsL

/-- Actual source suppliers discharge change of variables on an explicitly measurable carrier. -/
theorem coarseCandidate_pushforward_carrier (m : ℕ) (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h))
    {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    (hgood : S⊆z '' {w | CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
      (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w)})
    (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ≤Channel.outputLaw prior s) :
    (μ.restrict S).map (canonicalCoarsePicard prior hJ s h (k.val+1) u)≤
      ENNReal.ofReal (Real.exp (lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*
        coarseTrajectoryQ J b/h)*(u-s)+1)) • Channel.outputLaw prior u := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hi := (coarseInjectivity_prefix prior hJ s h Cstar eps L b d1 z g0 g1 gs
    hp p h3 hC heps hepsL m hm (k.val+1) (by omega) u hu).mono hgood
  rw [Channel.outputLaw_eq_withDensity] at hμ ⊢
  refine Oracle.map_restrict_le_of_density_distortion volume hS
    (T' := canonicalCoarseJacobian prior hJ s h (k.val+1) u)
    (measurable_canonicalCoarsePicard prior hJ s h hp (k.val+1) u)
    (fun x _ => (hasFDerivAt_canonicalCoarsePicard prior hJ s h hp (k.val+1) u x).hasFDerivWithinAt)
    hi (fun x => (Channel.outputDensity_pos prior u x).le) hμ ?_
  intro x hx
  obtain ⟨w,hg,rfl⟩ := hgood hx
  have hd := coarseCandidateDensity_pointwise prior hprior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k hk u hu
  rw [abs_of_pos hd.1]
  exact hd.2.trans_eq (by ring)

end SqrtDiffusion.Algorithm.Execution
