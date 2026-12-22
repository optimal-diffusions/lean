import SqrtDiffusion.CurrentMatching.Constants.Numerical
import SqrtDiffusion.CurrentMatching.Constants.Table
import SqrtDiffusion.CurrentMatching.Constants.InstalledScore
import SqrtDiffusion.CurrentUpper.SourceGridRate

/-! One witness simultaneously installs all physical reserves, the sharper
half-cap count reserve, the unit score coefficient, and both numerical terms.
The final confidence is selected after every coefficient and before inputs. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion

theorem CommonTuning.siteCoefficient_pos (T : CommonTuning) : 0<T.siteCoefficient := by
  obtain ⟨C,_,_,hC⟩ := T.source.tuning.nativeTable.choose_absolute_confidence
    17 1 SqrtDiffusion.NovemberGridPadding.SinglePath.paperFixedSpacing 0 0
  exact sourceSiteCoefficient_pos (T.calibration C hC).source

def CommonTuning.gridCoefficient (T : CommonTuning) : ℝ :=
  3*T.siteCoefficient*(2+1/T.source.tuning.sigmaScale)

def CommonTuning.fineCoefficient (T : CommonTuning) : ℝ :=
  1+1/T.source.tuning.sigmaScale

def NumericalReserve (T : CommonTuning) (M C : ℝ) : Prop :=
  ∀ {L D ε : ℝ} {N : ℕ}, (1/2:ℝ)≤L → 1≤D → D≤(1+C)*Real.exp L →
    0<ε → -Real.log (ε/2)≤L → 1≤C*L → (N:ℝ)≤T.fineCoefficient*D*(C*L)^2 →
    M*Real.sqrt (T.gridCoefficient*(C*L)^3*D*Real.exp (-(C*L)/1024)+
      (N:ℝ)*(2:ℝ)^(-(C*L)))≤ε/4

structure FinalCalibration (M : ℝ) where
  common : CommonCalibration
  countMargin : 2*common.tuning.source.tuning.nativeTable.countReserve≤common.Cstar
  numerical : NumericalReserve common.tuning M common.Cstar

/-- Any further absolute tuning-dependent confidence requirements are included
in this single choice. The input dimension and all sampling data come later. -/
theorem exists_finalCalibration_above (M : ℝ) (hM : 0≤M) (needed : CommonTuning → ℝ) :
    ∃ S : FinalCalibration M, needed S.common.tuning≤S.common.Cstar := by
  obtain ⟨T⟩ := exists_commonTuning
  have hσ := T.source.tuning.sigmaScale_pos
  have hA : 0≤T.gridCoefficient := by
    have hsite := T.siteCoefficient_pos
    unfold CommonTuning.gridCoefficient
    positivity
  have hF : 0≤T.fineCoefficient := by unfold CommonTuning.fineCoefficient; positivity
  obtain ⟨Cn,_,hCn⟩ := choose_numerical_confidence hA hF hM
  let target := max (needed T) (max Cn (2*T.source.tuning.nativeTable.countReserve))
  obtain ⟨S,hST,hS⟩ := T.exists_calibration_above target
  have hNum : NumericalReserve S.tuning M S.Cstar := by
    rw [hST]
    exact hCn ((le_max_left Cn _).trans ((le_max_right _ _).trans hS))
  refine ⟨⟨S,?_,hNum⟩,?_⟩
  · rw [hST]
    exact (le_max_right Cn _).trans ((le_max_right _ _).trans hS)
  · change needed S.tuning≤S.Cstar
    rw [hST]
    exact (le_max_left _ _).trans hS

open MeasureTheory
variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]

/-- The numerical reserve applies to the exact current grid, with its actual
fine count, installed logarithm and enlarged dimension. -/
theorem FinalCalibration.source_numerical (M : ℝ) (S : FinalCalibration M)
    (P : SourceSiteProblem S.common.source.source d prior) :
    let ell := P.parameters.ell d
    M*Real.sqrt (sourceGridCoefficient S.common.source.source*ell^3*P.config.D*
        Real.exp (-ell/1024)+(P.parameters.gridCount d:ℝ)*(2:ℝ)^(-ell))≤P.epsilon/4 := by
  intro ell
  obtain ⟨hL,hAccuracy,_,_,_,_,_,_⟩ := P.parameters.literal_log_geometry P.hd P.heta P.heta_one
    P.hdelta P.hdelta_one P.hepsilon P.hepsilon_one
  exact S.numerical hL P.gridSetup.dimension P.ledgerSizes.dimensionGrowth
    P.hepsilon hAccuracy P.gridSetup.confidence P.ledgerSizes.fineCount

end SqrtDiffusion.CurrentMatching.Constants
