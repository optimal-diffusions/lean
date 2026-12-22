import SqrtDiffusion.CurrentUpper.SourceSiteProblem

/-! Uniform size gates of the actual source grid and startup-free
predictor. The numerical probability bound may conservatively use all nodes. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal
namespace SourceSiteProblem
open MeasureTheory
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

theorem ledgerSizes : P.parameters.UniformLedgerSizes d paperFixedSpacing paperFixedPicard:=
  P.parameters.uniform_ledger_sizes P.gridSetup P.hd P.hdsd P.heta P.heta_one P.hdelta P.hdelta_one
    P.hepsilon P.hepsilon_one S.source.source.tuning.sigmaScale_pos S.source.source.tuning.sigmaScale_le_half
    S.source.source.tuning.hCJ.le S.source.source.tuning.hCr.le S.source.source.tuning.hCm.le (by exact le_rfl)
    (by norm_num [paperFixedSpacing]) (by norm_num [paperFixedPicard]) S.source.confidence.retained

theorem predictor_count_cubic :
    (((P.config.Jp+1)*P.config.m:ℕ):ℝ)≤
      (paperPredictorCubic P.parameters.CJ P.parameters.Cr P.parameters.Cm+1)*(P.parameters.ell d)^3 := by
  have hm : 0<P.config.m:=(S.source.source.tuning.mesh P.heta P.heta_one).2.2.1
  have hNP : 0<(P.config.Jp+1)*P.config.m:=Nat.mul_pos (Nat.succ_pos _) hm
  have hEq : fullHorizonPaidCount P.config.m P.config.Jp+1=(P.config.Jp+1)*P.config.m:=
    Nat.sub_add_cancel (Nat.succ_le_of_lt hNP)
  have hEqR : (((P.config.Jp+1)*P.config.m:ℕ):ℝ)=
      (fullHorizonPaidCount P.config.m P.config.Jp:ℝ)+1:=by exact_mod_cast hEq.symm
  have hb:=P.ledgerSizes.nCells
  change (fullHorizonPaidCount P.config.m P.config.Jp:ℝ)≤
    paperPredictorCubic P.parameters.CJ P.parameters.Cr P.parameters.Cm*(P.parameters.ell d)^3 at hb
  have hpow : 1≤(P.parameters.ell d)^3:=one_le_pow₀ P.gridSetup.confidence
  rw [hEqR]
  nlinarith only [hb,hpow]

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
