import SqrtDiffusion.CurrentUpper.SourceQueryBudget

/-! Literal source lem:nodes, with a universal absolute coefficient and
exponent, on the actual startup-free independent Gaussian tape. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal BigOperators

def sourceNodesConstant : ℝ := 2+(gaussianComparisonConstant 1+1)/sourceOracleAccuracy^2

theorem sourceNodesConstant_pos : 0<sourceNodesConstant := by
  have hg : 0<gaussianComparisonConstant 1 := Real.exp_pos _
  have hc := sourceOracleAccuracy_margins.1
  unfold sourceNodesConstant
  positivity

private theorem source_nodes_scalar_bound {n NP E risk : ℝ}
    (hNP : 1≤NP) (hn : n≤NP) (hE : 0≤E) (hrisk : 0≤risk) :
    risk/sourceOracleAccuracy^2+n*(2*E+gaussianComparisonConstant 1*(risk/sourceOracleAccuracy^2))≤
      sourceNodesConstant*NP*(E+risk) := by
  let C := gaussianComparisonConstant 1
  let K := (C+1)/sourceOracleAccuracy^2
  have hC : 0≤C := (Real.exp_pos _).le
  have hc : 0<sourceOracleAccuracy^2 := sq_pos_of_pos sourceOracleAccuracy_margins.1
  have hK : 0≤K := by dsimp only [K]; positivity
  have hC2 : 2≤sourceNodesConstant := by dsimp only [sourceNodesConstant]; nlinarith only [hK]
  have hCK : K≤sourceNodesConstant := by dsimp only [sourceNodesConstant]; linarith
  have hcoef : 1+n*C≤NP*(C+1) := by
    have hm := mul_le_mul_of_nonneg_right hn hC
    nlinarith only [hNP,hm]
  calc
    risk/sourceOracleAccuracy^2+n*(2*E+C*(risk/sourceOracleAccuracy^2))=
        n*(2*E)+(1+n*C)*(risk/sourceOracleAccuracy^2) := by ring
    _≤NP*(2*E)+(NP*(C+1))*(risk/sourceOracleAccuracy^2) :=
      add_le_add (mul_le_mul_of_nonneg_right hn (by positivity))
        (mul_le_mul_of_nonneg_right hcoef (div_nonneg hrisk hc.le))
    _=NP*(2*E+K*risk) := by dsimp only [K]; ring
    _≤NP*(sourceNodesConstant*E+sourceNodesConstant*risk) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hC2 hE)
        (mul_le_mul_of_nonneg_right hCK hrisk)) (zero_le_one.trans hNP)
    _=sourceNodesConstant*NP*(E+risk) := by ring

namespace SourceQueryProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)

/-- Exact source CN_P(exp(-c ell)+esc²/epsilon_h²), with c=1/8.
All constants are fixed before the problem data, the prior and the score. -/
theorem queries_accurate :
    P.law.real P.failure≤sourceNodesConstant*(((P.config.Jp+1)*P.config.m:ℕ):ℝ)*
      (Real.exp (-P.ell/8)+P.esc^2/P.tolerance^2) := by
  let E := Real.exp (-P.ell/8)
  let risk := P.esc^2/P.tolerance^2
  let R := risk/sourceOracleAccuracy^2
  let C := gaussianComparisonConstant 1
  let NP := (P.config.Jp+1)*P.config.m
  have hE : 0≤E := (Real.exp_pos _).le
  have hrisk : 0≤risk := by dsimp only [risk]; positivity
  have hR : 0≤R := by dsimp only [R]; positivity
  have hC : 0≤C := (Real.exp_pos _).le
  have hratio : P.ratio=ENNReal.ofReal R := by
    unfold ratio
    rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (mul_pos sourceOracleAccuracy_margins.1 P.tolerance_pos))]
    apply congrArg ENNReal.ofReal
    dsimp only [R,risk]
    field_simp
  have hnode : P.nodeBudget≤ENNReal.ofReal (2*E+C*R) := by
    have hQ := source_shift_tail_le_exponential (zero_le_two.trans P.ell_two)
    unfold nodeBudget
    rw [hratio]
    calc
      ENNReal.ofReal E+ENNReal.ofReal (3:ℝ)^(-P.ell)+ENNReal.ofReal C*ENNReal.ofReal R≤
          ENNReal.ofReal E+ENNReal.ofReal E+ENNReal.ofReal C*ENNReal.ofReal R :=
        add_le_add (add_le_add le_rfl hQ) le_rfl
      _=ENNReal.ofReal (2*E+C*R) := by
        rw [← ENNReal.ofReal_add hE hE,← ENNReal.ofReal_mul hC,← ENNReal.ofReal_add (add_nonneg hE hE) (mul_nonneg hC hR)]
        congr 1
        ring
  have hraw : P.law P.failure≤ENNReal.ofReal (R+(P.nodeCount:ℝ)*(2*E+C*R)) := by
    refine P.query_failure_sum.trans ?_
    rw [hratio]
    calc
      ENNReal.ofReal R+∑ _ : Fin P.nodeCount,P.nodeBudget≤
          ENNReal.ofReal R+∑ _ : Fin P.nodeCount,ENNReal.ofReal (2*E+C*R) :=
        add_le_add le_rfl (Finset.sum_le_sum fun _ _ => hnode)
      _=ENNReal.ofReal (R+(P.nodeCount:ℝ)*(2*E+C*R)) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_add hR (by positivity)]
  have hm : 0<P.config.m := (S.source.source.tuning.mesh P.heta P.heta_one).2.2.1
  have hNP : 1≤(NP:ℝ) := by
    have hp : 0<NP := Nat.mul_pos (Nat.succ_pos _) hm
    exact_mod_cast hp
  have hN : (P.nodeCount:ℝ)≤(NP:ℝ) := by
    have hn : P.nodeCount≤NP := by dsimp only [nodeCount,NP]; nlinarith
    exact_mod_cast hn
  have hscalar := source_nodes_scalar_bound hNP hN hE hrisk
  have hfinal : P.law P.failure≤ENNReal.ofReal (sourceNodesConstant*(NP:ℝ)*(E+risk)) :=
    hraw.trans (ENNReal.ofReal_le_ofReal hscalar)
  have hConstant := sourceNodesConstant_pos
  have hn : 0≤sourceNodesConstant*(NP:ℝ)*(E+risk) := by positivity
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinal
  simpa only [measureReal_def,ENNReal.toReal_ofReal hn] using ht

end SourceQueryProblem
end SqrtDiffusion.CurrentUpper
