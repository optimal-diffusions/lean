import SqrtDiffusion.CurrentUpper.SourceNodeTransfer
import SqrtDiffusion.Channel.MomentDomination

/-! Measurable numerical prefix gates. The exponential certificate uses a
nonnegative integral, so an undefined ordinary integral cannot pass a test. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def sourceRadialBudget (prior : Measure E) [IsProbabilityMeasure prior] (c u : ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ y,ENNReal.ofReal (Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u x y‖^2))
    ∂SqrtDiffusion.Channel.posterior prior u x

theorem measurable_sourceRadialBudget (prior : Measure E) [IsProbabilityMeasure prior] (c : ℝ) :
    Measurable (fun p : ℝ×E => sourceRadialBudget prior c p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ×E)×E => SqrtDiffusion.Channel.posteriorMean prior p.1.1 p.1.2) :=
    (SqrtDiffusion.Channel.measurable_posteriorMean prior).comp measurable_fst
  have hsignal : Measurable (fun p : (ℝ×E)×E => Real.exp p.1.1 • p.2) := by fun_prop
  have hU : Measurable (fun p : (ℝ×E)×E => SqrtDiffusion.Channel.posteriorFluctuation prior p.1.1 p.1.2 p.2) :=
    hsignal.sub hm
  have hf := ((hU.norm.pow_const 2).const_mul c).exp.ennreal_ofReal
  have hraw := hf.lintegral_kernel_prod_right' (κ:=SqrtDiffusion.Channel.posteriorKernel prior)
  convert hraw using 1
  funext p
  rcases p with ⟨u,x⟩
  rfl

/-- A finite nonnegative certificate gives genuine ordinary integrability
and the matching expectation bound at the actual posterior. -/
theorem sourceRadialBudget_spec (prior : Measure E) [IsProbabilityMeasure prior]
    (c u : ℝ) (x : E) (K : ℝ)
    (hbudget : sourceRadialBudget prior c u x≤ENNReal.ofReal (Real.exp K)) :
    Integrable (fun y => Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u x y‖^2))
      (SqrtDiffusion.Channel.posterior prior u x) ∧
    (∫ y,Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u x y‖^2)
      ∂SqrtDiffusion.Channel.posterior prior u x)≤Real.exp K := by
  have he : Integrable (fun y => Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u x y‖^2))
      (SqrtDiffusion.Channel.posterior prior u x) := by
    refine ⟨by unfold SqrtDiffusion.Channel.posteriorFluctuation; fun_prop,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)).2
      (hbudget.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨he,?_⟩
  unfold sourceRadialBudget at hbudget
  rw [← ofReal_integral_eq_lintegral_ofReal he (.of_forall fun _ => (Real.exp_pos _).le)] at hbudget
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg K)).1 hbudget

theorem measurable_channelCovarianceMatrix_entry (prior : Measure E) [IsProbabilityMeasure prior]
    (i j : ι) : Measurable (fun p : ℝ×E => channelCovarianceMatrix prior p.1 p.2 i j) :=
  (show Continuous (fun A : E →L[ℝ] E =>
      inner ℝ (A (EuclideanSpace.basisFun ι ℝ i)) (EuclideanSpace.basisFun ι ℝ j)) from by fun_prop).measurable.comp
    (SqrtDiffusion.Channel.measurable_posteriorCovariance prior)

theorem measurable_channelCovarianceFrobenius (prior : Measure E) [IsProbabilityMeasure prior] :
    Measurable (fun p : ℝ×E => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior p.1 p.2))) := by
  apply Measurable.sqrt
  unfold frobeniusSq
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (measurable_channelCovarianceMatrix_entry prior i j).pow_const 2

theorem measurable_channelCovarianceTrace (prior : Measure E) [IsProbabilityMeasure prior] :
    Measurable (fun p : ℝ×E => Matrix.trace (channelCovarianceMatrix prior p.1 p.2)) := by
  unfold Matrix.trace
  exact Finset.measurable_fun_sum _ fun i _ => measurable_channelCovarianceMatrix_entry prior i i

variable {History : Type*} [MeasurableSpace History]

def sourceNumericalGate (prior : Measure E) [IsProbabilityMeasure prior]
    (u a ell c C D L Cflat : ℝ) (barX x β : History → E) : Set History :=
  {h | ell*(‖x h-barX h‖^2/a)≤Cflat ∧
    ell*(a*‖β h-SqrtDiffusion.Channel.posteriorMean prior u (barX h)‖^2)≤Cflat ∧
    a*Matrix.trace (channelCovarianceMatrix prior u (barX h))≤Cflat ∧
    ‖β h-SqrtDiffusion.Channel.posteriorMean prior u (x h)‖≤C*Real.sqrt D ∧
    sourceRadialBudget prior c u (x h)≤ENNReal.ofReal (Real.exp (C*D)) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (x h)))≤L}

theorem measurableSet_sourceNumericalGate (prior : Measure E) [IsProbabilityMeasure prior]
    (u a ell c C D L Cflat : ℝ) (barX x β : History → E)
    (hb : Measurable barX) (hx : Measurable x) (hβ : Measurable β) :
    MeasurableSet (sourceNumericalGate prior u a ell c C D L Cflat barX x β) := by
  have hmean := SqrtDiffusion.Channel.measurable_posteriorMean prior
  have hp : Measurable (fun h => (u,barX h)) := measurable_const.prodMk hb
  have hq : Measurable (fun h => (u,x h)) := measurable_const.prodMk hx
  exact (measurableSet_le ((((hx.sub hb).norm.pow_const 2).div_const a).const_mul ell) measurable_const).inter
    ((measurableSet_le (((hβ.sub (hmean.comp hp)).norm.pow_const 2).const_mul a |>.const_mul ell) measurable_const).inter
    ((measurableSet_le (((measurable_channelCovarianceTrace prior).comp hp).const_mul a) measurable_const).inter
    ((measurableSet_le (hβ.sub (hmean.comp hq)).norm measurable_const).inter
    ((measurableSet_le ((measurable_sourceRadialBudget prior c).comp hq) measurable_const).inter
      (measurableSet_le ((measurable_channelCovarianceFrobenius prior).comp hq) measurable_const)))))

end SqrtDiffusion.CurrentUpper
