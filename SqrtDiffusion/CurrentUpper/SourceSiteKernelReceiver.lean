import SqrtDiffusion.CurrentUpper.SourceAddressQueryBridge
import SqrtDiffusion.CurrentUpper.SourceAugmentedGood

/-! The already fixed native auxiliary family receives the exact local
source TV guarantee at the actual selected good decision. -/
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

def NativeIdentifies (hm : 0<P.config.m) (hr : 2*P.config.r^2≤P.config.m)
    (j : Level (P.parameters.scaleCount d)) (K : Kernel (SourceFiniteLabels d (P.config.Jp*P.config.m)) X) : Prop:=
  let h:=P.config.stepAt (P.parameters.gridCount d) j
  let hh:=(P.config.stepAt_pos P.gridSetup.time P.gridSetup.count j).le
  ∀ l,∀ (nu : Measure (Unit×VectorPath P.time (P.time+h) (Fin d)))
    (B Z : Unit×VectorPath P.time (P.time+h) (Fin d) → VectorPath 0 h (Fin d)),
    IsWeakAdditiveSolution hh P.eta l.1 (sourceAddressAuxiliaryDrift prior P.config hm hr P.score (P.site,j) l)
      (localExactFiltration P.time h hh) nu B Z →
    K l=nu.map (fun omega => Z omega ⟨h,hh,le_rfl⟩)

set_option maxHeartbeats 800000 in
theorem native_identifies_query (hm : 0<P.config.m) (hr : 2*P.config.r^2≤P.config.m)
    (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val)
    (K : Kernel (SourceFiniteLabels d (P.config.Jp*P.config.m)) X) (hK : P.NativeIdentifies hm hr j K) :
    (P.atLength j hj).IdentifiesAuxiliary K := by
  intro l nu B Z hw
  apply hK l nu B Z
  rw [P.auxiliaryDrift_atLength_eq_native hm hr j hj]
  exact hw

end SqrtDiffusion.CurrentUpper.SourceSiteProblem

namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

private theorem tv_laws (P Q P' Q' : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hP : P=P') (hQ : Q=Q') : totalVariationDistance P Q=totalVariationDistance P' Q':=by
  subst P'
  subst Q'
  rfl

set_option maxHeartbeats 1600000 in
theorem sourceGoodSite_native_kernel_step (S : SourceDriftCalibration)
    {prior : Measure X} [IsProbabilityMeasure prior] (P : SourceSiteProblem S.source d prior)
    (hm : 0<P.config.m) (hr : 2*P.config.r^2≤P.config.m)
    (K : Addr (P.parameters.gridCount d) (P.parameters.scaleCount d) →
      Kernel (SourceFiniteLabels d (P.config.Jp*P.config.m)) X) [∀ k,IsMarkovKernel (K k)]
    (hK : ∀ j,P.NativeIdentifies hm hr j (K (P.site,j))) (v : P.Data) (hv : P.Good v) :
    let j:=P.selectedLevel v
    let l:=(sourceAugmentedLabels P.config P.score ((P.site,v.1),v.2)).2
    totalVariationDistance (K (P.site,j) l)
      (sourceFiniteAddressKernel (d:=d) (N:=P.parameters.gridCount d) (J:=P.parameters.scaleCount d) P.config P.gridSetup.time P.gridSetup.count hm hr P.score P.score_measurable (P.site,j) l)≤
        (2:ℝ)^(1-P.parameters.ell d) := by
  intro j l
  let hj:=P.selectedLevel_allowed v
  let Q:=P.atLength j hj
  let p : X×(Fin Q.nodeCount → X):=(v.1,v.2.2 j)
  have hg:=P.good_selected v hv
  have hIdent:=P.native_identifies_query hm hr j hj (K (P.site,j)) (hK j)
  have hMarkov : IsMarkovKernel (K (P.site,j)):=(inferInstance : ∀ k,IsMarkovKernel (K k)) (P.site,j)
  have hLocal:=@sourceQuery_good_local_step d S prior inferInstance Q (K (P.site,j)) hMarkov hIdent p hg.1 hg.2.1
  have hl : Q.selectedKernelLabel p=l:=rfl
  rw [hl] at hLocal
  have hQ:=congrArg (fun kernel : Kernel (SourceFiniteLabels d (P.config.Jp*P.config.m)) X => kernel l)
    (P.correctorKernel_atLength_eq_native hm hr j hj)
  exact (tv_laws _ _ _ _ rfl hQ).trans_le hLocal

end SqrtDiffusion.CurrentUpper
