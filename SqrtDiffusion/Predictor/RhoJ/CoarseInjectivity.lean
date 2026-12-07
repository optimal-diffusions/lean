import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Algorithm.Execution.CoarseInjectivity
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual coarse real candidate maps are injective on retained starting points

The retained domain is exactly the image of the literal earlier-good history
event. Histories may have repeated starting points and arbitrary correlated seeds.
All endpoint and scalar suppliers are proved. No intervening start must pass a test.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)

/-- Certified starting points: every real candidate through `P_J` is injective on them.
Only endpoint certificates are used; no convex support or all-start chord premise occurs. -/
theorem coarseInjectivity_prefix (hprior : MemLp id 2 prior)
    (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
    (m : ℕ) (hm : m≤J) (k : ℕ) (hk : k≤min (m+1) J)
    (u : ℝ) (hu : u∈Icc s (s+h)) :
    Set.InjOn (canonicalCoarsePicard prior hJ s h k u)
      {x | RhoGood cρ prior hJ s h Cstar eps L b d1 x m} := by
  by_cases hu0 : u=s
  · subst u
    intro x _ y _ hxy
    simpa only [canonicalCoarsePicard_at_start prior hJ s h p.step_pos] using hxy
  obtain ⟨M, rfl⟩ : ∃ M, J=M+1 := ⟨J-1, by omega⟩
  have hM : 0<M := by omega
  have hτ : 0<u-s := by rcases hu with ⟨hlo,_⟩; exact sub_pos.mpr (lt_of_le_of_ne hlo (Ne.symm hu0))
  have hτh : u-s≤h := by linarith [hu.2]
  have htime : s+(u-s)=u := by ring
  obtain ⟨hguard,hκ,hq⟩ := p.injectivity_margins (by linarith : 1≤Cstar) h3 hτ hτh
  have hi := injOn_directCoarsePicard_of_endpoint_certificates prior hprior hM s p.step_pos
    (S := {x | RhoGood cρ prior hJ s h Cstar eps L b d1 x m})
    (m+1) k (by omega) (L := 7584*L)
    (η := 64*interpolationRemainderConstant 2*coarseTrajectoryQ (M+1) b)
    (Bτ := lebesgueLog M*coarseTrajectoryFieldBound (M+1) b L*(u-s))
    (by have := p.tolerance_pos; positivity) hτ hτh
    (by
      intro x hg
      exact coarseInjectivity_start_covariance cρ prior hJ s h Cstar eps L b d1
        x m hg p h3 heps hepsL)
    (by
      intro x hg j hj ij
      exact coarseInjectivity_node_covariance cρ prior hJ s h Cstar eps L b d1
        x m hg p h3 hC heps hepsL hm j (by omega) ij)
    (by
      intro x hg j hj ij
      exact coarseInjectivity_node_hellinger cρ prior hJ s h Cstar eps L b d1
        x m hg p h3 hC heps hepsL hm j (by omega) ij)
    (by
      intro x hg
      simpa only [htime, canonicalCoarsePicard, Nat.add_sub_cancel] using
        coarseInjectivity_causal_displacement cρ prior hJ s h Cstar eps L b d1
          x m hg p h3 hC heps hepsL hm k (by omega) hu)
    (by simpa only [Nat.add_sub_cancel] using hguard)
    (by simpa only [Nat.add_sub_cancel] using hκ)
    (by simpa only [Nat.add_sub_cancel] using hq)
  intro x hx y hy hxy
  apply hi hx hy
  simpa only [htime, canonicalCoarsePicard] using hxy

end SqrtDiffusion.RhoJ
