import SqrtDiffusion.CurrentMatching.Constants.PrintedCalibration

/-! Remaining displayed consequences at the unchanged installed logarithm. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open MeasureTheory
variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

theorem source_operational_margins {C : ℝ} (S : PrintedCalibration C)
    (P : SourceSiteProblem S.final.common.source.source d prior) :
    8≤P.parameters.ell d ∧ Real.log (Real.exp 1/P.eta)≤P.parameters.ell d ∧
      (P.parameters.gridCount d:ℝ)≤P.config.D*(P.parameters.ell d)^2/
        S.final.common.tuning.source.tuning.sigmaScale+1 ∧
      P.eta*(P.config.m:ℝ)≤P.config.Ca := by
  obtain ⟨hL,_,_,_,hT,_,hEta,_⟩ := P.parameters.literal_log_geometry P.hd P.heta P.heta_one
    P.hdelta P.hdelta_one P.hepsilon P.hepsilon_one
  have hC : 64≤P.parameters.Cstar := S.final.common.confidence.large
  have hC0 : 0≤P.parameters.Cstar := by linarith only [hC]
  have H := mul_le_mul_of_nonneg_left hL hC0
  change P.parameters.Cstar*(1/2)≤P.parameters.ell d at H
  have hL0 : 0≤P.parameters.baseLog d := by linarith only [hL]
  have hE : 2*P.parameters.baseLog d≤P.parameters.ell d := by
    have H' := mul_le_mul_of_nonneg_right (by linarith only [hC] : 2≤P.parameters.Cstar) hL0
    exact H'
  have hGrid : (P.parameters.gridCount d:ℝ)≤P.config.D*(P.parameters.ell d)^2/
      S.final.common.tuning.source.tuning.sigmaScale+1 := by
    have hσ := S.final.common.tuning.source.tuning.sigmaScale_pos
    have he := P.gridSetup.confidence
    have hD := P.gridSetup.dimension
    have hT0 := sub_nonneg.mpr P.gridSetup.time.le
    have hCeil := (Nat.ceil_lt_add_one (div_nonneg
      (mul_nonneg hT0 (zero_le_one.trans hD)) P.gridSetup.step.le)).le
    change (P.parameters.gridCount d:ℝ)≤(P.config.b-P.config.a)*P.config.D/P.config.sigma+1 at hCeil
    have hPrec : (P.config.b-P.config.a)*P.config.D/P.config.sigma≤
        P.config.D*(P.parameters.ell d)^2/S.final.common.tuning.source.tuning.sigmaScale := by
      change (P.config.b-P.config.a)*P.config.D/
        (S.final.common.tuning.source.tuning.sigmaScale/P.parameters.ell d)≤_
      rw [div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hσ.le
      have hTime : P.config.b-P.config.a≤P.parameters.ell d :=
        hT.trans (le_mul_of_one_le_left hL0 (by linarith only [hC] : 1≤P.parameters.Cstar))
      have hMul := mul_le_mul_of_nonneg_right hTime
        (show 0≤P.config.D*P.parameters.ell d by positivity)
      nlinarith only [hMul]
    linarith only [hCeil,hPrec]
  refine ⟨by linarith only [H,hC],hEta.trans hE,hGrid,?_⟩
  exact (S.rows_precision d P.ds P.epsilon P.delta P.heta P.heta_one).1.trans
    (S.rows_precision d P.ds P.epsilon P.delta P.heta P.heta_one).2

end SqrtDiffusion.CurrentMatching.Constants
