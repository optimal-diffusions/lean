import SqrtDiffusion.CurrentUpper.SourceQueryCorrectorLaw
import SqrtDiffusion.CurrentUpper.SourceLocalStepExistence

/-! On the original source regular/accuracy guarantee, the actual measurable
auxiliary kernel and actual finite-data physical corrector obey the local TV
bound. The same kernel retains its every-label weak-law identification. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

private theorem tv_transport (P Q P' Q' : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hP : P=P') (hQ : Q=Q') : totalVariationDistance P Q=totalVariationDistance P' Q':=by
  subst P'
  subst Q'
  rfl

set_option maxHeartbeats 1600000 in
theorem exists_sourceQuery_good_local_step (S : SourceDriftCalibration)
    {prior : Measure X} [IsProbabilityMeasure prior] (P : SourceQueryProblem S.source d prior) :
    ∃ K : Kernel P.KernelLabels X,∃ hK : IsMarkovKernel K,
      let : IsMarkovKernel K:=hK
      (∀ l,∀ (nu : Measure (Unit×VectorPath P.s (P.s+P.h) (Fin d)))
        (B Z : Unit×VectorPath P.s (P.s+P.h) (Fin d) → VectorPath 0 P.h (Fin d)),
        IsWeakAdditiveSolution P.hh.le P.eta l.1 (P.localAuxiliaryDrift l)
          (localExactFiltration P.s P.h P.hh.le) nu B Z →
        K l=nu.map (fun omega => Z omega ⟨P.h,P.hh.le,le_rfl⟩)) ∧
      ∀ p : X×(Fin P.nodeCount → X),p.1∈P.regular → P.accurate p →
        totalVariationDistance (K (P.selectedKernelLabel p)) (P.localCorrectorKernel (P.selectedKernelLabel p))≤
          (2:ℝ)^(1-P.ell) := by
  obtain ⟨K,hK,hLaw⟩:=P.exists_localAuxiliaryKernel
  have : IsMarkovKernel K:=hK
  refine ⟨K,hK,hLaw,?_⟩
  intro p hreg hacc
  obtain ⟨nu,B,hw,hTV⟩:=source_predictor_local_step_exists S P.hd P.hds P.hepsilon P.hepsilon_one
    P.hdelta P.hdelta_one P.heta P.heta_one prior P.hDprior P.moment P.hh p.1 (P.cache p.1)
    (P.rawOracle p) P.score P.score_measurable P.lower P.upper hreg hacc
  have hw' : IsWeakAdditiveSolution P.hh.le P.eta p.1 (P.localAuxiliaryDrift (P.selectedKernelLabel p))
      (localExactFiltration P.s P.h P.hh.le) nu B
      (localExactState prior P.hDprior P.moment P.heta.le P.hh.le p.1):=by
    unfold SourceQueryProblem.localAuxiliaryDrift
    rw [sourceAuxiliaryDrift_eq]
    exact hw
  have hP : (parametrixWeakEndpoint hw : Measure X)=K (P.selectedKernelLabel p):=
    (hLaw (P.selectedKernelLabel p) nu B _ hw').symm
  change totalVariationDistance (parametrixWeakEndpoint hw : Measure X)
    (P.localCorrectorProbability (P.selectedKernelLabel p) : Measure X)≤(2:ℝ)^(1-P.ell) at hTV
  exact (tv_transport _ _ _ _ hP.symm (P.localCorrectorKernel_eq_probability (P.selectedKernelLabel p))).trans_le hTV

end SqrtDiffusion.CurrentUpper
