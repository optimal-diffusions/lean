import SqrtDiffusion.CurrentUpper.Count.ComparisonCount
import SqrtDiffusion.CurrentUpper.Count.SourceTimeTail
import SqrtDiffusion.CurrentUpper.SourceGridRate

/-! The actual comparison timeout, with the sharp grid score sum and both cap regimes. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion
open scoped ENNReal
namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def comparisonCountNumeric : ℝ:=sourceCountFailureCoefficient S.source*(P.parameters.ell d)^3*
  P.config.D*exp (-4*(P.parameters.ell d))

def comparisonGridNumeric : ℝ:=sourceSiteCoefficient S*
  (((P.parameters.gridCount d+1:ℕ):ℝ)*((P.parameters.scaleCount d+1:ℕ):ℝ)*exp (-(P.parameters.ell d)/1024))

def comparisonGridScore : ℝ:=sourceSiteCoefficient S*(P.parameters.ell d)^4*P.esc^2/P.eta*
  (((P.parameters.scaleCount d+1:ℕ):ℝ)*(P.config.b-P.config.a))

def comparisonTimeout (pad : P.ComparisonPad) : Set P.PhysicalSpace:=
  {w | P.config.cap (P.parameters.gridCount d) (P.parameters.scaleCount d)<P.comparisonCount pad w}

theorem comparisonCountNumeric_nonneg : 0≤P.comparisonCountNumeric := by
  have hc : 0≤sourceCountFailureCoefficient S.source := by
    unfold sourceCountFailureCoefficient
    have hh:=S.source.source.tuning.sigmaScale_pos
    positivity
  have he:=P.gridSetup.confidence
  have hD:=P.gridSetup.dimension
  unfold comparisonCountNumeric
  positivity

theorem comparison_cap_long {K : ℕ} {O : ℝ}
    (hT : 1≤P.config.b-P.config.a) (hds : 8*(P.config.b-P.config.a)^2≤P.ds)
    (hK : (K:ℝ)≤sourceCountConstant*((P.config.b-P.config.a)/
      P.config.hc (P.parameters.gridCount d) (P.parameters.scaleCount d)+P.parameters.scaleCount d+O/P.config.sigma))
    (hO : O≤5*nativeOccupationCoefficient*(P.parameters.ell d)*sqrt P.config.D) :
    K≤P.config.cap (P.parameters.gridCount d) (P.parameters.scaleCount d) := by
  have hCK : P.config.CK=sourceCountConstant:=rfl
  have hCO : P.config.CO=nativeOccupationCoefficient:=rfl
  have hCK0 : 0≤sourceCountConstant:=by norm_num [sourceCountConstant,sourceCountGuard]
  have hσ : 0<P.config.sigma:=P.gridSetup.step
  suffices hCast : (K:ℝ)≤(P.config.cap (P.parameters.gridCount d) (P.parameters.scaleCount d):ℝ) by
    exact_mod_cast hCast
  change (K:ℝ)≤(visitCap P.config.CK P.config.CO (P.config.b-P.config.a)
    (P.config.hc (P.parameters.gridCount d) (P.parameters.scaleCount d)) (P.parameters.ell d) P.config.D
    P.config.sigma P.ds (P.parameters.scaleCount d) (P.parameters.gridCount d):ℝ)
  rw [visitCap_long _ _ _ _ _ _ _ _ _ _ hT hds]
  refine hK.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hO hσ.le)) hCK0).trans ?_)
  rw [←hCK,←hCO]
  exact Nat.le_ceil _

theorem comparison_timeout_fine (pad : P.ComparisonPad)
    (hShort : ¬(1≤P.config.b-P.config.a ∧ 8*(P.config.b-P.config.a)^2≤P.ds)) :
    P.comparisonTimeout pad=∅ := by
  have hcap : P.config.cap (P.parameters.gridCount d) (P.parameters.scaleCount d)=P.parameters.gridCount d:=
    visitCap_fine _ _ _ _ _ _ _ _ _ _ hShort
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  exact not_lt_of_ge (P.comparisonCount_le_grid pad w) (hcap ▸ hw)

theorem comparison_timeout_decomposition (pad : P.ComparisonPad) :
    P.physicalLaw.real (P.comparisonTimeout pad)≤P.physicalLaw.real (⋃s,P.siteFailure s)+
      P.comparisonCountNumeric+exp (-4*(P.config.b-P.config.a)) := by
  by_cases hLong : 1≤P.config.b-P.config.a ∧ 8*(P.config.b-P.config.a)^2≤P.ds
  · obtain ⟨bad,mbad,hMass,hCount⟩:=P.comparison_count_event pad
    let O:={w | 5*nativeOccupationCoefficient*(P.parameters.ell d)*sqrt P.config.D≤P.comparisonOccupation w}
    have hSub : P.comparisonTimeout pad⊆((⋃s,P.siteFailure s)∪bad)∪O := by
      intro w hw
      by_cases hg : w∈⋃s,P.siteFailure s
      · exact Or.inl (Or.inl hg)
      by_cases hb : w∈bad
      · exact Or.inl (Or.inr hb)
      by_cases ho : w∈O
      · exact Or.inr ho
      have hO : P.comparisonOccupation w≤5*nativeOccupationCoefficient*(P.parameters.ell d)*sqrt P.config.D:=
        (lt_of_not_ge ho).le
      have hk:=P.comparison_cap_long hLong.1 hLong.2 (hCount w hb hg) hO
      exact False.elim (not_lt_of_ge hk hw)
    calc
      _≤P.physicalLaw.real (((⋃s,P.siteFailure s)∪bad)∪O):=measureReal_mono hSub
      _≤(P.physicalLaw.real (⋃s,P.siteFailure s)+P.physicalLaw.real bad)+P.physicalLaw.real O:=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
      _≤_:=add_le_add (add_le_add le_rfl hMass) (P.comparison_occupation_tail hLong.1 hLong.2)
  · rw [P.comparison_timeout_fine pad hLong,measureReal_empty]
    have hc:=P.comparisonCountNumeric_nonneg
    positivity

theorem comparison_timeout_sharp (pad : P.ComparisonPad) :
    P.physicalLaw.real (P.comparisonTimeout pad)≤P.comparisonGridNumeric+P.comparisonGridScore+
      P.comparisonCountNumeric+exp (-4*(P.config.b-P.config.a)) := by
  have hGrid : P.physicalLaw.real (⋃s,P.siteFailure s)≤P.comparisonGridNumeric+P.comparisonGridScore := by
    convert P.all_sites_bad_union using 1; dsimp only [comparisonGridNumeric,comparisonGridScore]; ring
  exact (P.comparison_timeout_decomposition pad).trans (add_le_add (add_le_add hGrid le_rfl) le_rfl)

theorem comparison_timeout_rate (pad : P.ComparisonPad) :
    P.physicalLaw.real (P.comparisonTimeout pad)≤
      (sourceGridCoefficient S+sourceCountFailureCoefficient S.source)*(P.parameters.ell d)^3*P.config.D*
        exp (-(P.parameters.ell d)/1024)+
      sourceGridCoefficient S*(P.parameters.ell d)^6*P.esc^2/P.eta+P.epsilon^4/16 := by
  have he : 0≤P.parameters.ell d:=zero_le_one.trans P.gridSetup.confidence
  have hC : 0≤sourceCountFailureCoefficient S.source := by
    unfold sourceCountFailureCoefficient
    have hh:=S.source.source.tuning.sigmaScale_pos
    positivity
  have hD:=P.gridSetup.dimension
  have hCount : P.comparisonCountNumeric≤sourceCountFailureCoefficient S.source*(P.parameters.ell d)^3*
      P.config.D*exp (-(P.parameters.ell d)/1024) := by
    apply mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith only [he]))
    positivity
  have hTime : exp (-4*(P.config.b-P.config.a))≤P.epsilon^4/16:=
    Count.source_time_tail P.parameters P.hd P.hdelta P.hdelta_one P.hepsilon
  have hh:=add_le_add (add_le_add P.all_sites_bad_rate hCount) hTime
  refine (P.comparison_timeout_decomposition pad).trans ?_
  convert hh using 1; ring

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
