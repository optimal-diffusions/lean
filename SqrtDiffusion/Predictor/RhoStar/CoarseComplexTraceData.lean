import SqrtDiffusion.Predictor.RhoStar.CoarseComplexScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexJacobianInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseWeightedRadial
import SqrtDiffusion.Posterior.ComplexBilinearTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseHullJeffreys
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseWeightedKL
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexDerivativeBound
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexFieldDerivative
import SqrtDiffusion.Predictor.RhoStar.PanelLocalAnalyticIntegral
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.Predictor.RhoStar.CoarseHullScalarTrace
import SqrtDiffusion.Predictor.RhoStar.ComplexTimeDenominator
import SqrtDiffusion.Predictor.RhoStar.CoarseHullAbsoluteMoments
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Algorithm.Execution.CoarseComplexTraceData
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Literal holomorphic continuation of the five actual signed-trace terms

Vector squares and matrix traces are bilinear. The last pairing retains the
order Cov.comp(Jacobian-id). The real restriction is the existing canonical
trace data for the same old row, without a trace-bound assumption.
-/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Predictor Posterior Parameters
open scoped BigOperators RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι) (k : ℕ) (q : Fin J)

def coarseComplexCovariance (u : ℂ) : EuclideanSpace ℂ (ι×ι) :=
  complexMatrixEuclidean (coarseHullCovariance cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z k) q u)

def coarseComplexTraceData (u : ℂ) : ℂ :=
  let v := Complex.exp (u-(s:ℂ))
  let d := coarsePriorCoefficient prior hJ s h z k
  let f := coarseHullField cρ prior J s h Cstar z d q u
  v/(v-1)*coarseHullCenteredJeffreys cρ prior J s h Cstar z d q u +
    (v+1)/(2*v)*complexBilinearDot f f -
    v/(v-1)*complexBilinearDot (coarseCorrectionComplex prior hJ s h z k q u) f -
    (v-1)/(2*v)*(coarseHullScalarTrace cρ prior J s h Cstar z d q u+
      v^2*(Channel.operatorTrace (Channel.posteriorCovariance prior s z):ℂ)) -
    complexTracePair (coarseComplexCovariance cρ prior hJ s h Cstar z k q u)
      (coarseJacobianComplex prior hJ s h z k q u-clmComplexEuclidean (ContinuousLinearMap.id ℝ _))

def coarseComplexTraceOpen : Set ℂ :=
  coarseHullAnalyticOpen cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q ∩
    complexExpDenominatorDomain s

omit [DecidableEq ι] in
theorem differentiableOn_coarseComplexCovariance {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (coarseComplexCovariance cρ prior hJ s h Cstar z k q)
      (coarseHullAnalyticOpen cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z k) q) := by
  apply complexMatrixEuclideanCLM.differentiable.comp_differentiableOn
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro j
  exact differentiableOn_coarseHullCovariance cρ prior J s h Cstar z _ q hexp i j

omit [DecidableEq ι] in
theorem isOpen_coarseComplexTraceOpen {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    IsOpen (coarseComplexTraceOpen cρ prior hJ s h Cstar z k q) :=
  (isOpen_coarseHullAnalyticOpen cρ prior J s h Cstar z _ q hexp).inter
    (isOpen_complexExpDenominatorDomain s)

theorem differentiableOn_coarseComplexTraceData {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (coarseComplexTraceData cρ prior hJ s h Cstar z k q)
      (coarseComplexTraceOpen cρ prior hJ s h Cstar z k q) := by
  let U := coarseComplexTraceOpen cρ prior hJ s h Cstar z k q
  let d := coarsePriorCoefficient prior hJ s h z k
  have hv : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (u-(s:ℂ))) U := by fun_prop
  have hvm : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (u-(s:ℂ))-1) U := hv.sub_const 1
  have hquot : DifferentiableOn ℂ (fun u : ℂ => Complex.exp (u-(s:ℂ))/(Complex.exp (u-(s:ℂ))-1)) U :=
    hv.div hvm (fun u hu => hu.2)
  have htwo (u : ℂ) : 2*Complex.exp (u-(s:ℂ))≠0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hp : DifferentiableOn ℂ (fun u : ℂ => (Complex.exp (u-(s:ℂ))+1)/(2*Complex.exp (u-(s:ℂ)))) U :=
    (hv.add_const 1).div (hv.const_mul 2) (fun u _ => htwo u)
  have hm : DifferentiableOn ℂ (fun u : ℂ => (Complex.exp (u-(s:ℂ))-1)/(2*Complex.exp (u-(s:ℂ)))) U :=
    hvm.div (hv.const_mul 2) (fun u _ => htwo u)
  have hf : DifferentiableOn ℂ (coarseHullField cρ prior J s h Cstar z d q) U :=
    (differentiableOn_coarseHullField cρ prior J s h Cstar z d q hexp).mono inter_subset_left
  have hj : DifferentiableOn ℂ (coarseHullCenteredJeffreys cρ prior J s h Cstar z d q) U :=
    (differentiableOn_coarseHullCenteredJeffreys cρ prior J s h Cstar z d q hexp).mono inter_subset_left
  have ht : DifferentiableOn ℂ (coarseHullScalarTrace cρ prior J s h Cstar z d q) U :=
    (differentiableOn_coarseHullScalarTrace cρ prior J s h Cstar z d q hexp).mono inter_subset_left
  have hc : DifferentiableOn ℂ (coarseComplexCovariance cρ prior hJ s h Cstar z k q) U :=
    (differentiableOn_coarseComplexCovariance cρ prior hJ s h Cstar z k q hexp).mono inter_subset_left
  exact ((((hquot.mul hj).add (hp.mul (differentiableOn_complexBilinearDot hf hf))).sub
    (hquot.mul (differentiableOn_complexBilinearDot
      (differentiable_coarseCorrectionComplex prior hJ s h z k q).differentiableOn hf))).sub
    (hm.mul (ht.add ((hv.pow 2).mul_const _)))).sub
    (differentiableOn_complexTracePair hc
      ((differentiable_coarseJacobianComplex prior hJ s h z k q).differentiableOn.sub_const _))

theorem coarseComplexTraceData_real (hh : 0<h) (h3 : 3*h≤Real.log 2) (hC : 0<Cstar)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    coarseComplexTraceData cρ prior hJ s h Cstar z k q (t:ℂ)=
      (canonicalCoarseTraceData prior hJ s h k t z:ℂ) := by
  let d := coarsePriorCoefficient prior hJ s h z k
  have he : (t:ℂ)∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) :=
    ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s hh q)) (rhoJ_ge_one cρ J) ht
  have hς := hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q he
  have hcurve := canonicalCoarsePicard_eq_prior_hull prior hJ s h z hh k q ht
  have hf : coarseHullField cρ prior J s h Cstar z d q (t:ℂ)=
      realEuclideanComplexification (canonicalCoarseField prior hJ s h k t z) := by
    rw [coarseHullField_real cρ prior J s h z d q Cstar (by omega) hh hC t hς]
    unfold directCenteredField canonicalCoarseField channelMeanOffset
    rw [← hcurve]
  have hcov : coarseComplexCovariance cρ prior hJ s h Cstar z k q (t:ℂ)=
      clmComplexEuclidean (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h k t z)) := by
    change complexMatrixEuclidean _=complexMatrixEuclidean (fun i j =>
      (clmMatrix (Channel.posteriorCovariance prior t (canonicalCoarsePicard prior hJ s h k t z)) i j:ℂ))
    congr 1
    funext i j
    rw [coarseHullCovariance_real cρ prior J s h z d q Cstar (by omega) hh hC t hς,← hcurve]
    rw [clmMatrix_posteriorCovariance]
    rfl
  unfold coarseComplexTraceData
  dsimp only
  rw [hf,(coarseHullCenteredJeffreys_real cρ prior J s h Cstar z d q (by omega) hh hC t hς).2,
    coarseHullScalarTrace_real cρ prior J s h Cstar z d q (by omega) hh hC t hς,
    ← hcurve,coarseCorrectionComplex_real prior hJ s h z hh k q ht,
    complexBilinearDot_real,complexBilinearDot_real,hcov,
    coarseJacobianComplex_real prior hJ s h z hh k q ht,← map_sub,complexTracePair_real,
    real_inner_self_eq_norm_sq]
  have hev : Complex.exp ((t:ℂ)-(s:ℂ))=(Real.exp (t-s):ℂ) := by
    rw [← Complex.ofReal_sub,← Complex.ofReal_exp]
  rw [hev]
  simp only [canonicalCoarseTraceData,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat]

end SqrtDiffusion.RhoStar
