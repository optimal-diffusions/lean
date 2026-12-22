import SqrtDiffusion.CurrentUpper.Count.PhysicalSetup
import SqrtDiffusion.CurrentUpper.Count.SiteTimeout
import SqrtDiffusion.CurrentUpper.SourceGridBadUnion
import SqrtDiffusion.CurrentUpper.SourceSiteSelection
import SqrtDiffusion.CurrentUpper.SourcePartitionCountLaw

/-! The permitted partition of the actual one-path, deterministic-site-array comparison. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Posterior
open scoped ENNReal
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

abbrev ComparisonData := SourceGridData d (P.config.Jp*P.config.m)
abbrev ComparisonPad := Draw (P.parameters.scaleCount d) P.ComparisonData

def comparisonDraw := sourceGridDraw (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d)
  (q:=P.parameters.selectorCount d) (NP:=P.config.Jp*P.config.m) P.config P.score

def comparisonSample (w : P.PhysicalSpace) :=
  (sourcePhysicalGrid (N:=P.parameters.gridCount d) P.config P.comparisonTime prior
    P.hDprior P.moment P.heta.le w.1,w.2)

def comparisonCount (pad : P.ComparisonPad) (w : P.PhysicalSpace) : ℕ :=
  Count.siteVisitCount P.comparisonDraw pad (P.comparisonSample w)

theorem comparisonCount_le_grid (pad : P.ComparisonPad) (w : P.PhysicalSpace) :
    P.comparisonCount pad w≤P.parameters.gridCount d := Count.siteVisitCount_le_grid _ _ _

theorem comparisonCount_timeout (pad : P.ComparisonPad) (w : P.PhysicalSpace) (cap : ℕ) :
    siteIndexedRun P.comparisonDraw pad (P.comparisonSample w) cap≠terminal (P.parameters.gridCount d) ↔
      cap<P.comparisonCount pad w := Count.siteVisitCount_timeout _ _ _ _

theorem comparisonDraw_allowed (x : State (P.parameters.gridCount d) (EuclideanSpace ℝ (Fin d)))
    (ξ : (Fin (P.parameters.selectorCount d) → EuclideanSpace ℝ (Fin d)) ×
      SourceGridNoise d (P.parameters.scaleCount d) (P.config.Jp*P.config.m))
    (hx : x.1.val<P.parameters.gridCount d) :
    Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) x.1.val (P.comparisonDraw (x,ξ)).1.val := by
  change Allowed _ _ x.1.val (P.config.nativeSelector P.score (x,ξ.1)).val
  exact ⟨Nat.le_of_lt_succ (P.config.nativeSelector P.score (x,ξ.1)).isLt,
    fixedSelector_admissible (uniformClock P.config.a P.config.b) (P.config.hf (P.parameters.gridCount d))
      P.config.precision P.config.sigma (Function.uncurry (SqrtDiffusion.Oracle.normalizedField P.score)) x ξ.1 hx⟩

def comparisonPartition (pad : P.ComparisonPad) (w : P.PhysicalSpace) :
    PermittedPartition (P.parameters.gridCount d) (P.parameters.scaleCount d) (P.comparisonCount pad w) :=
  Count.siteVisitPartition _ _ _ P.comparisonDraw_allowed

theorem comparison_sample_at (w : P.PhysicalSpace) (s : Site (P.parameters.gridCount d))
    (hs : s.val<P.parameters.gridCount d) :
    readState (P.comparisonSample w).1 s=(s,(P.atSite s hs).physicalSiteData w |>.1) := by
  change (s,(P.comparisonSample w).1 s)=(s,_)
  congr 1
  exact sourcePhysicalGrid_actual P.config P.comparisonTime P.gridSetup.count prior P.hDprior P.moment P.heta.le w.1 s

theorem comparison_good_lower (pad : P.ComparisonPad) (w : P.PhysicalSpace)
    (hw : w∉⋃s,P.siteFailure s) :
    ∀ k<P.comparisonCount pad w,
      (∃j,Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d)
        ((P.comparisonPartition pad w).start k) j ∧ (P.comparisonPartition pad w).level k<j) →
      P.config.sigma/(4*step (P.config.hf (P.parameters.gridCount d)) ((P.comparisonPartition pad w).level k))<
        pathCovarianceAt prior P.comparisonTime.le
          (SqrtDiffusion.Algorithm.UniformDyadicSelector.site P.config.a (P.config.hf (P.parameters.gridCount d)) ((P.comparisonPartition pad w).start k))
          (reverseSolutionPath (a:=P.config.a) (b:=P.config.b) prior P.hDprior P.moment P.heta.le P.comparisonTime.le w.1) := by
  intro k hk hshort
  let s:=siteIndexedRun P.comparisonDraw pad (P.comparisonSample w) k
  have hs : s.val<P.parameters.gridCount d:=Count.siteVisitCount_before _ _ _ hk
  let Q:=P.atSite s hs
  let v:=Q.physicalSiteData w
  have hgood : Q.Good v := by
    have hn : w∉P.siteFailure s:=fun h => hw (mem_iUnion.mpr ⟨s,h⟩)
    simp only [siteFailure,hs,dite_eq_left,mem_ofPred_eq] at hn
    exact not_not.mp hn
  have hstate : readState (P.comparisonSample w).1 s=(s,v.1):=P.comparison_sample_at w s hs
  have hlevel : (P.comparisonPartition pad w).level k=(Q.selectedLevel v).val := by
    change (siteIndexedDraw P.comparisonDraw pad (P.comparisonSample w) s).1.val=_
    simp only [siteIndexedDraw,hs,ite_true,hstate]
    rfl
  have hAllowed : ∃j,Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) s.val j ∧ (Q.selectedLevel v).val<j := by
    rcases hshort with ⟨j,hj,hjl⟩
    rw [hlevel] at hjl
    exact ⟨j,hj,hjl⟩
  obtain ⟨j,hj,hjlt⟩:=hAllowed
  have hc : (Q.selectedLevel v).val<capacity (P.parameters.scaleCount d) s.val hs :=
    hjlt.trans_le (le_capacity hs hj)
  have hStrict : StrictMono (step (P.config.hf (P.parameters.gridCount d))) := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [step_succ]
    have hp:=step_pos P.gridSetup.fine_pos j
    change 0<step (P.config.hf (P.parameters.gridCount d)) j at hp
    linarith
  have hlen : Q.config.stepAt (Q.parameters.gridCount d) (Q.selectedLevel v)<
      availableWeight (Q.parameters.scaleCount d) (Q.config.hf (Q.parameters.gridCount d)) Q.site := by
    change step (P.config.hf (P.parameters.gridCount d)) (Q.selectedLevel v).val<
      availableWeight (P.parameters.scaleCount d) (P.config.hf (P.parameters.gridCount d)) s
    rw [availableWeight,dite_eq_left hs]
    exact hStrict hc
  have hh:=(Q.good_selected v hgood).2.2 hlen
  have heq : Q.covariance v.1=pathCovarianceAt prior P.comparisonTime.le
      (SqrtDiffusion.Algorithm.UniformDyadicSelector.site P.config.a (P.config.hf (P.parameters.gridCount d)) s.val)
      (reverseSolutionPath (a:=P.config.a) (b:=P.config.b) prior P.hDprior P.moment P.heta.le P.comparisonTime.le w.1) := by
    change Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (uniformClock P.config.a P.config.b s)
      (reverseSolutionPath (a:=P.config.a) (b:=P.config.b) prior P.hDprior P.moment P.heta.le P.comparisonTime.le w.1
        ⟨uniformClock P.config.a P.config.b s,uniformClock_mem P.gridSetup.count P.comparisonTime.le s⟩)))=
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (uniformClock P.config.a P.config.b s)
        (forcingExtension P.comparisonTime.le
          (reverseSolutionPath (a:=P.config.a) (b:=P.config.b) prior P.hDprior P.moment P.heta.le P.comparisonTime.le w.1)
          (uniformClock P.config.a P.config.b s))))
    rw [forcingExtension_of_mem _ _ (uniformClock_mem P.gridSetup.count P.comparisonTime.le s)]
  have hlev : (Q.atLength (Q.selectedLevel v) (Q.selectedLevel_allowed v)).level/16=
      P.config.sigma/(4*step (P.config.hf (P.parameters.gridCount d)) (Q.selectedLevel v).val) := by
    change (4*P.config.sigma/step (P.config.hf (P.parameters.gridCount d)) (Q.selectedLevel v).val)/16=_
    ring
  calc
    _=P.config.sigma/(4*step (P.config.hf (P.parameters.gridCount d)) (Q.selectedLevel v).val):=
      congrArg (fun j => P.config.sigma/(4*step (P.config.hf (P.parameters.gridCount d)) j)) hlevel
    _=(Q.atLength (Q.selectedLevel v) (Q.selectedLevel_allowed v)).level/16:=hlev.symm
    _<Q.covariance v.1:=hh
    _=_:=heq

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
