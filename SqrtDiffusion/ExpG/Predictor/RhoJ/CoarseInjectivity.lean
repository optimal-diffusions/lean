import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivity
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual coarse real candidate maps are injective on retained starting points

The retained domain is exactly the image of the literal earlier-good history
event. Histories may have repeated starting points and arbitrary correlated seeds.
All endpoint and scalar suppliers are proved. No intervening start must pass a test.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.RhoJ
variable {ϑ : ℝ}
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
    (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
    (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
    (m : ℕ) (hm : m≤J) (k : ℕ) (hk : k≤min (m+1) J)
    (u : ℝ) (hu : u∈Icc s (s+h)) :
    Set.InjOn (canonicalCoarsePicard prior hJ s h k u)
      {x | RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 x m} := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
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
    (S := {x | RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 x m})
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

end SqrtDiffusion.RhoJ.ExpG

