import SqrtDiffusion.Predictor.RhoStar.CoarseComplexTraceData
import SqrtDiffusion.Predictor.ComplexTraceCoefficients
import SqrtDiffusion.Predictor.RhoStar.ComplexTimeDenominator
import SqrtDiffusion.Predictor.RhoStar.CoarseWeightedRadial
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
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexJacobianInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexDerivativeBound
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexFieldDerivative
import SqrtDiffusion.Predictor.RhoStar.PanelLocalAnalyticIntegral
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.Predictor.RhoStar.CoarseHullScalarTrace
import SqrtDiffusion.Predictor.RhoStar.CoarseHullAbsoluteMoments
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Algorithm.Execution.CoarseComplexTraceBound
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Original-prefix bound for the literal five-term holomorphic signed trace -/
noncomputable section
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Predictor Posterior Parameters

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Every factor refers to the same preceding row and same actual complex posterior. -/
theorem coarseComplexTraceData_prefix_bound (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖coarseComplexTraceData cρ prior hJ s h Cstar z n q u‖≤coarseTraceBudget J b d1 h L Cstar := by
  let v := Complex.exp (u-(s:ℂ))
  let d := coarsePriorCoefficient prior hJ s h z n
  let f := coarseHullField cρ prior J s h Cstar z d q u
  let F := coarseTrajectoryFieldBound J b L
  let r := ‖u-(s:ℂ)‖
  have hT := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn
  obtain ⟨hτ,hre,_,hv,hvi,_,hvm,hquot⟩ := complexTimeDenominator_on_panel cρ s p.step_pos h3 q hu
  have hr : 0<r := lt_of_lt_of_le hre (Complex.re_le_norm _)
  have hF : 0≤F := by unfold F coarseTrajectoryFieldBound; have := p.tolerance_pos; have := p.b_pos; positivity
  have hf : ‖f‖≤F := (coarseHullField_norm_le cρ prior J s h Cstar z d q (by omega)
    p.step_pos h3 hC hT p.tilt_guard p.epsilon_sq_guard hu).trans p.field_bound
  have hJb := coarseTrajectory_prior_centeredJeffreys_bound cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q hu
  have hDb := coarseCorrectionComplex_prefix_bound cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q hu
  have hTb := (coarseTrajectory_prefix_complex_trace cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q hu).2
  have hT0 := coarseTrajectory_prefix_start_trace cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm
  have hCb : ‖coarseComplexCovariance cρ prior hJ s h Cstar z n q u‖≤7584*L := by
    rw [coarseComplexCovariance,← complexFrobeniusNorm_eq_euclideanNorm]
    exact (coarseHullCovariance_norm_le cρ prior J s h Cstar z d q (by omega)
      p.step_pos h3 hC hT p.tilt_guard hu).trans_eq (by ring)
  have hAb := coarseJacobianComplex_prefix_bound cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n (by omega) q u hu
  have h1 : ‖v/(v-1)*coarseHullCenteredJeffreys cρ prior J s h Cstar z d q u‖≤
      4*coarseTraceJeffreysConstant/(h*b) := by
    rw [norm_mul]
    calc _ ≤ (4/r)*(coarseTraceJeffreysConstant*r/(h*b)) :=
           mul_le_mul hquot hJb (norm_nonneg _) (by positivity)
         _ = _ := by field_simp
  have h2 : ‖(v+1)/(2*v)*complexBilinearDot f f‖≤2*F^2 := by
    rw [norm_mul]
    have hd := (norm_complexBilinearDot_le f f).trans (mul_le_mul hf hf (norm_nonneg _) hF)
    exact (mul_le_mul (norm_complex_trace_square_coefficient hτ) hd (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have h3b : ‖v/(v-1)*complexBilinearDot (coarseCorrectionComplex prior hJ s h z n q u) f‖≤
      864*(J:ℝ)*F^2 := by
    rw [norm_mul]
    have hd := (norm_complexBilinearDot_le _ f).trans (mul_le_mul hDb hf (norm_nonneg _) (by positivity))
    calc _ ≤ (4/r)*((216*(J:ℝ)*F*r)*F) := mul_le_mul hquot hd (norm_nonneg _) (by positivity)
         _ = _ := by field_simp; ring
  have h4 : ‖(v-1)/(2*v)*(coarseHullScalarTrace cρ prior J s h Cstar z d q u+
      v^2*(Channel.operatorTrace (Channel.posteriorCovariance prior s z):ℂ))‖≤
      3*h*(38400*coarseTrajectoryDbar J b d1 h L Cstar+4*(512*d1)) := by
    obtain ⟨_,_,_,_,_,_,_,hd,_⟩ := panel_displacement s p.step_pos
      (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
    have hfac : ‖(v-1)/(2*v)‖≤3*h := (norm_complex_trace_covariance_coefficient hτ).trans (by linarith)
    have hv2 : ‖v^2‖≤4 := by rw [Complex.norm_pow]; nlinarith [norm_nonneg v]
    have hstart : ‖(Channel.operatorTrace (Channel.posteriorCovariance prior s z):ℂ)‖≤512*d1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hT0.1]
      exact hT0.2
    rw [norm_mul]
    apply mul_le_mul hfac ((norm_add_le _ _).trans (add_le_add hTb ?_)) (norm_nonneg _) (by have := p.step_pos; positivity)
    rw [norm_mul]
    exact mul_le_mul hv2 hstart (norm_nonneg _) (by norm_num)
  have h5 : ‖complexTracePair (coarseComplexCovariance cρ prior hJ s h Cstar z n q u)
      (coarseJacobianComplex prior hJ s h z n q u-clmComplexEuclidean (ContinuousLinearMap.id ℝ _))‖≤
      75840000000*(J:ℝ)*h*L^2 :=
    ((norm_complexTracePair_le _ _).trans (mul_le_mul hCb hAb (norm_nonneg _)
      (by have := p.tolerance_pos; positivity))).trans_eq (by ring)
  unfold coarseComplexTraceData
  dsimp only
  calc
    _ ≤ ‖v/(v-1)*coarseHullCenteredJeffreys cρ prior J s h Cstar z d q u‖+
        ‖(v+1)/(2*v)*complexBilinearDot f f‖+
        ‖v/(v-1)*complexBilinearDot (coarseCorrectionComplex prior hJ s h z n q u) f‖+
        ‖(v-1)/(2*v)*(coarseHullScalarTrace cρ prior J s h Cstar z d q u+
          v^2*(Channel.operatorTrace (Channel.posteriorCovariance prior s z):ℂ))‖+
        ‖complexTracePair (coarseComplexCovariance cρ prior hJ s h Cstar z n q u)
          (coarseJacobianComplex prior hJ s h z n q u-clmComplexEuclidean (ContinuousLinearMap.id ℝ _))‖ := by
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ _ := by unfold coarseTraceBudget; dsimp [F] at *; linarith

/-- An actual open neighborhood of the whole filled ellipse, with its explicit scalar budget. -/
theorem coarseComplexTraceData_prefix_analytic (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J) :
    AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J) (coarseTraceBudget J b d1 h L Cstar)
      (coarseComplexTraceData cρ prior hJ s h Cstar z n q) := by
  have hT := coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn
  apply AnalyticOnBernsteinEllipse.of_filled_bound (rhoJ_ge_one cρ J)
    (isOpen_coarseComplexTraceOpen cρ prior hJ s h Cstar z n q hT.exp_start)
    (differentiableOn_coarseComplexTraceData cρ prior hJ s h Cstar z n q hT.exp_start)
  · intro u hu
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact ⟨panelEllipse_subset_coarseHullAnalyticOpen cρ prior J s h Cstar z _ q (by omega)
      p.step_pos h3 hC hT p.tilt_guard hu,(complexTimeDenominator_on_panel cρ s p.step_pos h3 q hu).2.2.1⟩
  · intro u hu
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hu
    exact coarseComplexTraceData_prefix_bound cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm n hn q hu

end SqrtDiffusion.RhoStar
