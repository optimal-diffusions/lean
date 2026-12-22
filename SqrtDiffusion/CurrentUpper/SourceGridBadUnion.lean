import SqrtDiffusion.CurrentUpper.SourceSitePhysical

/-! Simultaneous good-site event on the one common physical path and all
site arrays. The terminal index contributes the empty failure event. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal BigOperators

theorem sourceSiteCoefficient_pos (S : SourceProbabilityCalibration) : 0<sourceSiteCoefficient S := by
  have hA:=(sourceSiteNodeCoefficient_pos S).le
  have hn:=sourceNodesConstant_pos.le
  have hnum : 0<sourceSiteNumericalCoefficient S:=by unfold sourceSiteNumericalCoefficient; positivity
  exact hnum.trans_le (le_max_left _ _)

namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def atSite (s : Site (P.parameters.gridCount d)) (hs : s.val<P.parameters.gridCount d) : SourceSiteProblem S d prior:=
  {P with site:=s,live:=hs}

@[simp] theorem atSite_parameters (s : Site (P.parameters.gridCount d)) (hs : s.val<P.parameters.gridCount d) :
    (P.atSite s hs).parameters=P.parameters:=rfl
@[simp] theorem atSite_physicalLaw (s : Site (P.parameters.gridCount d)) (hs : s.val<P.parameters.gridCount d) :
    (P.atSite s hs).physicalLaw=P.physicalLaw:=rfl

def siteFailure (s : Site (P.parameters.gridCount d)) : Set P.PhysicalSpace:=
  if hs : s.val<P.parameters.gridCount d then
    {w | ¬(P.atSite s hs).Good ((P.atSite s hs).physicalSiteData w)} else ∅

theorem siteFailure_measurable (s : Site (P.parameters.gridCount d)) : MeasurableSet (P.siteFailure s):=by
  unfold siteFailure
  split
  next hs => exact (P.atSite s hs).good_measurable.compl.preimage (P.atSite s hs).physicalSiteData_measurePreserving.measurable
  next => exact MeasurableSet.empty

@[simp] theorem siteFailure_terminal : P.siteFailure (terminal (P.parameters.gridCount d))=∅:=by
  simp [siteFailure,terminal]

theorem siteFailure_probability (s : Site (P.parameters.gridCount d)) :
    P.physicalLaw.real (P.siteFailure s)≤sourceSiteCoefficient S*
      ((((P.parameters.scaleCount d+1:ℕ):ℝ))*Real.exp (-(P.parameters.ell d)/1024)+
        (P.parameters.ell d)^4*availableWeight (P.parameters.scaleCount d) (P.config.hf (P.parameters.gridCount d)) s*
          P.esc^2/P.eta) := by
  unfold siteFailure
  split
  next hs => exact (P.atSite s hs).physical_good_failure_probability
  next =>
    have heta:=P.heta
    have hH:=availableWeight_nonneg (P.parameters.scaleCount d) P.gridSetup.fine_pos.le s
    have hC:=(sourceSiteCoefficient_pos S).le
    rw [measureReal_empty]
    positivity

theorem all_sites_bad_union :
    let ell:=P.parameters.ell d
    let J:=P.parameters.scaleCount d
    let N:=P.parameters.gridCount d
    let T:=P.config.b-P.config.a
    P.physicalLaw.real (⋃ s,P.siteFailure s)≤sourceSiteCoefficient S*
      (((N+1:ℕ):ℝ)*((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+ell^4*P.esc^2/P.eta*(((J+1:ℕ):ℝ)*T)) := by
  intro ell J N T
  have heta:=P.heta
  have hC:=(sourceSiteCoefficient_pos S).le
  let K:=ell^4*P.esc^2/P.eta
  have hK : 0≤K:=by dsimp [K]; positivity
  let E:=((J+1:ℕ):ℝ)*Real.exp (-ell/1024)
  let W:=fun s : Site N => availableWeight J (P.config.hf N) s
  have H:=Finset.sum_le_sum (fun s (_ : s∈(Finset.univ : Finset (Site N))) => P.siteFailure_probability s)
  have he : (∑ s : Site N,sourceSiteCoefficient S*(E+ell^4*W s*P.esc^2/P.eta))=
      sourceSiteCoefficient S*(((N+1:ℕ):ℝ)*E+K*∑ s : Site N,W s):=by
    have hpoint (s : Site N) : sourceSiteCoefficient S*(E+ell^4*W s*P.esc^2/P.eta)=
        sourceSiteCoefficient S*E+(sourceSiteCoefficient S*K)*W s:=by dsimp only [K]; ring
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
    ring
  have hsum : (∑ s : Site N,W s)≤((J+1:ℕ):ℝ)*T:=by
    have hg:=(sum_capacity_and_candidates_le (N:=N) (J:=J) P.gridSetup.fine_pos.le)
    have hN : (N:ℝ)≠0:=by exact_mod_cast P.gridSetup.count.ne'
    have hn : (N:ℝ)*P.config.hf N=T:=by
      dsimp only [T,SqrtDiffusion.Algorithm.Digestion.ProgramConfig.hf]
      field_simp
    have hh : (∑ s : Site N,W s)≤((J:ℝ)+1)*((N:ℝ)*P.config.hf N):=hg.1.trans hg.2
    rw [hn] at hh
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  have hb:=mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hsum hK) (((N+1:ℕ):ℝ)*E)) hC
  refine (measureReal_iUnion_fintype_le _).trans (H.trans ?_)
  rw [he]
  convert hb using 1 <;> dsimp only [E,K] <;> ring

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
