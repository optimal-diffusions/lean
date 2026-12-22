import SqrtDiffusion.CurrentUpper.SourceSiteProbabilities
import SqrtDiffusion.CurrentUpper.SourceSiteBudgetScalar

/-! Literal four-test failure union at one site, preserving the geometric
length sum in the score-error contribution. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal BigOperators
local instance (N J i j : ℕ) : Decidable (Allowed N J i j):=Classical.propDecidable _
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def regularityFailure (j : Level (P.parameters.scaleCount d)) : Set P.Data:=
  if hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val then
    {v | P.covariance v.1≤128*(P.atLength j hj).level ∧ v.1∉(P.atLength j hj).regular} else ∅

def accuracyFailure (j : Level (P.parameters.scaleCount d)) : Set P.Data:=
  if hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val then
    {v | v.1∈(P.atLength j hj).regular ∧ ¬(P.atLength j hj).accurate (v.1,v.2.2 j)} else ∅

theorem good_failure_cover : {v : P.Data | ¬P.Good v}⊆
    (({v | ¬P.covariance v.1≤128*(4*P.config.sigma/P.config.hf (P.parameters.gridCount d))} ∪
      ⋃ j,P.regularityFailure j) ∪ {v | (v.1,v.2.1)∈P.selectorBad}) ∪ ⋃ j,P.accuracyFailure j := by
  classical
  intro v hv
  by_contra hnot
  have hf : P.covariance v.1≤128*(4*P.config.sigma/P.config.hf (P.parameters.gridCount d)):=by
    by_contra hf
    exact hnot (Or.inl (Or.inl (Or.inl hf)))
  have hr : ∀ j,∀ hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val,
      P.covariance v.1≤128*(P.atLength j hj).level → v.1∈(P.atLength j hj).regular:=by
    intro j hj hc
    by_contra hr
    exact hnot (Or.inl (Or.inl (Or.inr (mem_iUnion_of_mem j (by
      simpa only [regularityFailure,dite_eq_left hj,mem_ofPred_eq] using And.intro hc hr)))))
  have hs : (v.1,v.2.1)∉P.selectorBad:=fun hb => hnot (Or.inl (Or.inr hb))
  have ha : ∀ j,∀ hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val,
      v.1∈(P.atLength j hj).regular → (P.atLength j hj).accurate (v.1,v.2.2 j):=by
    intro j hj hreg
    by_contra ha
    exact hnot (Or.inr (mem_iUnion_of_mem j (by
      simpa only [accuracyFailure,dite_eq_left hj,mem_ofPred_eq] using And.intro hreg ha)))
  exact hv ⟨hf,hr,Or.inr hs,ha⟩

theorem good_failure_budget :
    let ell:=P.parameters.ell d
    let J:=P.parameters.scaleCount d
    let H:=availableWeight J (P.config.hf (P.parameters.gridCount d)) P.site
    let C:=sourceNodesConstant*(((P.config.Jp+1)*P.config.m:ℕ):ℝ)
    P.law {v : P.Data | ¬P.Good v}≤
      ENNReal.ofReal (Real.exp (-ell))+ENNReal.ofReal (((J+1:ℕ):ℝ)*(2*Real.exp (-ell/4)))+
      ENNReal.ofReal ((6+2048*(P.parameters.Csel+1))*Real.exp (-ell/1024)+
        nativeBankFactor 17 P.parameters.cSigma*H*P.esc^2*ell^4/P.eta)+
      ENNReal.ofReal (C*(((J+1:ℕ):ℝ)*Real.exp (-ell/8)+P.esc^2*H/(2*P.eta*P.config.sigma))) := by
  intro ell J H C
  have hC : 0≤C:=mul_nonneg sourceNodesConstant_pos.le (Nat.cast_nonneg _)
  let nodeBudget : Level J → ℝ:=fun j => if Allowed (P.parameters.gridCount d) J P.site.val j.val then
    C*(Real.exp (-ell/8)+P.esc^2/(Real.sqrt (P.eta*(4*P.config.sigma/P.config.stepAt (P.parameters.gridCount d) j)))^2) else 0
  have hn0 (j : Level J) : 0≤nodeBudget j:=by dsimp [nodeBudget]; split <;> positivity
  have hreg (j : Level J) : P.law (P.regularityFailure j)≤ENNReal.ofReal (2*Real.exp (-ell/4)):=by
    unfold regularityFailure
    split
    next hj => exact P.regularity_failure_probability j hj
    next => simp only [measure_empty]; exact bot_le
  have hacc (j : Level J) : P.law (P.accuracyFailure j)≤ENNReal.ofReal (nodeBudget j):=by
    unfold accuracyFailure
    split
    next hj =>
      rw [←ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      simp only [nodeBudget,J,ite_eq_left hj]
      exact P.predictor_failure_probability j hj
    next hj => simp only [measure_empty,nodeBudget,J,ite_eq_right hj,ENNReal.ofReal_zero]; exact le_rfl
  have hrSum : (∑ j : Level J,P.law (P.regularityFailure j))≤
      ENNReal.ofReal (((J+1:ℕ):ℝ)*(2*Real.exp (-ell/4))):=by
    refine (Finset.sum_le_sum (fun j _ => hreg j)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have haSum : (∑ j : Level J,P.law (P.accuracyFailure j))≤
      ENNReal.ofReal (C*(((J+1:ℕ):ℝ)*Real.exp (-ell/8)+P.esc^2*H/(2*P.eta*P.config.sigma))):=by
    refine (Finset.sum_le_sum (fun j _ => hacc j)).trans ?_
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => hn0 j)]
    apply ENNReal.ofReal_le_ofReal
    exact source_site_predictor_budget P.gridSetup.fine_pos P.gridSetup.step P.heta hC (Real.exp_pos _).le P.site
  have hu := measure_union_le
    (({v : P.Data | ¬P.covariance v.1≤128*(4*P.config.sigma/P.config.hf (P.parameters.gridCount d))} ∪
      ⋃ j,P.regularityFailure j) ∪ {v | (v.1,v.2.1)∈P.selectorBad}) (⋃ j,P.accuracyFailure j) (μ:=P.law)
  refine (measure_mono P.good_failure_cover).trans (hu.trans ?_)
  refine add_le_add ?_ ((measure_iUnion_fintype_le P.law _).trans haSum)
  refine (measure_union_le _ _).trans (add_le_add ?_ P.selector_failure_probability)
  exact (measure_union_le _ _).trans (add_le_add P.finest_failure_probability
    ((measure_iUnion_fintype_le P.law _).trans hrSum))

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
