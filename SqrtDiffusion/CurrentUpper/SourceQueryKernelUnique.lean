import SqrtDiffusion.CurrentUpper.SourceQueryLocalStep

/-! Every-label weak-law identification determines the auxiliary kernel
uniquely, so the same already fixed history kernel gets the local guarantee. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceQueryProblem
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

def IdentifiesAuxiliary (K : Kernel P.KernelLabels X) : Prop:=
  ∀ l,∀ (nu : Measure (Unit×VectorPath P.s (P.s+P.h) (Fin d)))
    (B Z : Unit×VectorPath P.s (P.s+P.h) (Fin d) → VectorPath 0 P.h (Fin d)),
    IsWeakAdditiveSolution P.hh.le P.eta l.1 (P.localAuxiliaryDrift l)
      (localExactFiltration P.s P.h P.hh.le) nu B Z →
    K l=nu.map (fun omega => Z omega ⟨P.h,P.hh.le,le_rfl⟩)

theorem auxiliaryKernel_unique (K K' : Kernel P.KernelLabels X)
    (hK : P.IdentifiesAuxiliary K) (hK' : P.IdentifiesAuxiliary K') : K=K' := by
  apply Kernel.ext
  intro l
  have htime : Measurable (fun t : Icc (0:ℝ) P.h => P.localForce l t):=
    (P.localForce_measurable l).comp measurable_subtype_coe
  have hf : Measurable (fun v : Unit×Icc (0:ℝ) P.h => P.localForce l v.2):=htime.comp measurable_snd
  obtain ⟨nu,B,hw⟩:=sourceAuxiliaryDrift_weak_exists prior P.hDprior P.moment P.heta P.hh.le
    (show 0≤256*P.tolerance by unfold tolerance; positivity)
    (fun _ : Unit => P.localForce l) hf P.score P.score_measurable (fun _ : Unit => l.1) ()
  exact (hK l nu B _ hw).trans (hK' l nu B _ hw).symm

end SqrtDiffusion.CurrentUpper.SourceQueryProblem

namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceQuery_good_local_step (S : SourceDriftCalibration)
    {prior : Measure X} [IsProbabilityMeasure prior] (P : SourceQueryProblem S.source d prior)
    (K : Kernel P.KernelLabels X) [IsMarkovKernel K] (hK : P.IdentifiesAuxiliary K)
    (p : X×(Fin P.nodeCount → X)) (hreg : p.1∈P.regular) (hacc : P.accurate p) :
    totalVariationDistance (K (P.selectedKernelLabel p)) (P.localCorrectorKernel (P.selectedKernelLabel p))≤(2:ℝ)^(1-P.ell) := by
  obtain ⟨K',hK',hIdent,hLocal⟩:=exists_sourceQuery_good_local_step S P
  have he : K'=K:=P.auxiliaryKernel_unique K' K hIdent hK
  subst K'
  exact hLocal p hreg hacc

end SqrtDiffusion.CurrentUpper
