import DiffusionLower.Backup.PhysicalApproxKernel
import DiffusionLower.Backup.ScoreMachineProbability

/-! # Literal physical coordinates of the implemented score step
D1 of the reviewed implementation contract. The same field evaluations are
used on both sides of every pointwise identity, without regularity premises. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup
variable {d : ℕ}
namespace ScoreStepParameters

def physicalIncrement (P : ScoreStepParameters) : ℝ := P.eta/P.bar^2

theorem physicalIncrement_pos (P : ScoreStepParameters) : 0 < P.physicalIncrement :=
  div_pos P.eta_pos (sq_pos_of_pos P.bar_pos)

theorem physicalTimePlus_eq (P : ScoreStepParameters) :
    P.physicalTimePlus=P.physicalTime+P.physicalIncrement := by
  unfold physicalTimePlus sigmaPlusSq barPlus physicalTime physicalIncrement
  field_simp [P.alpha_pos.ne',P.bar_pos.ne']

theorem variance_physical (P : ScoreStepParameters) :
    P.variance=P.bar^2*reverseVariance P.physicalTime P.physicalIncrement := by
  unfold variance reverseVariance physicalTime physicalIncrement
  field_simp [P.eta_pos.ne',P.sigmaSq_pos.ne',P.bar_pos.ne',
    (add_pos P.eta_pos P.sigmaSq_pos).ne',(add_pos P.sigmaSq_pos P.eta_pos).ne']

theorem sqrt_variance_physical (P : ScoreStepParameters) :
    Real.sqrt P.variance=P.bar*Real.sqrt (reverseVariance P.physicalTime P.physicalIncrement) := by
  rw [variance_physical,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos P.bar_pos]

theorem sqrt_half_variance_physical (P : ScoreStepParameters) :
    Real.sqrt (P.variance/2)=P.bar*Real.sqrt (reverseVariance P.physicalTime P.physicalIncrement/2) := by
  rw [variance_physical,show P.bar^2*reverseVariance P.physicalTime P.physicalIncrement/2=
    P.bar^2*(reverseVariance P.physicalTime P.physicalIncrement/2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos P.bar_pos]
end ScoreStepParameters

def physicalStepState (P : ScoreStepParameters) (f : Query d → Euc d) (y : Euc d) : ScoreCachedState d :=
  stepCachedState P f (P.barPlus • y)

theorem cacheQuery_physical (P : ScoreStepParameters) (y : Euc d) :
    cacheQuery P (P.barPlus • y)=(P.physicalTime+P.physicalIncrement,y) := by
  simp [cacheQuery,smul_smul,inv_mul_cancel₀ P.barPlus_pos.ne',P.physicalTimePlus_eq]

theorem physicalStepState_eq (P : ScoreStepParameters) (f : Query d → Euc d) (y : Euc d) :
    physicalStepState P f y=(P.barPlus • y,f (P.physicalTime+P.physicalIncrement,y)) := by
  rw [physicalStepState,stepCachedState,cacheQuery_physical]

theorem cachedDenoiser_physical (P : ScoreStepParameters) (f : Query d → Euc d) (y : Euc d) :
    cachedDenoiser P (physicalStepState P f y)=
      approxPhysicalMean f (P.physicalTime+P.physicalIncrement) y := by
  rw [physicalStepState_eq]
  unfold cachedDenoiser approxPhysicalMean
  simp only [smul_add,smul_smul,inv_mul_cancel₀ P.barPlus_pos.ne',one_smul]
  congr 1
  rw [← P.physicalTimePlus_eq]
  unfold ScoreStepParameters.physicalTimePlus
  congr 1
  field_simp

theorem scoreCenter_physical (P : ScoreStepParameters) (f : Query d → Euc d) (y : Euc d) :
    scoreCenter P (physicalStepState P f y)=
      P.bar • approxCenter f P.physicalTime P.physicalIncrement y := by
  rw [physicalStepState_eq]
  unfold scoreCenter approxCenter
  simp only [smul_add,smul_smul]
  congr 1
  · unfold ScoreStepParameters.barPlus
    field_simp [P.alpha_pos.ne']
  · unfold ScoreStepParameters.physicalIncrement ScoreStepParameters.barPlus
    congr 1
    field_simp [P.alpha_pos.ne',P.bar_pos.ne']

def physicalScoreSeed (P : ScoreStepParameters) (f : Query d → Euc d) (y : Euc d)
    (a : ScoreRowSeed d) : IdealRowSeed d :=
  (a.2.2,(approxCenter f P.physicalTime P.physicalIncrement y+
    Real.sqrt (reverseVariance P.physicalTime P.physicalIncrement/2) • a.2.1,
    Real.sqrt (reverseVariance P.physicalTime P.physicalIncrement/2) • a.1))

def scaleArcTriple (c : ℝ) (p : Euc d × (Euc d × Euc d)) : Euc d × (Euc d × Euc d) :=
  (c • p.1,(c • p.2.1,c • p.2.2))

theorem gaussianArc_scale (c r : ℝ) (p : Euc d × (Euc d × Euc d)) :
    gaussianArc r (scaleArcTriple c p)=c • gaussianArc r p := by
  unfold gaussianArc scaleArcTriple
  simp only [smul_add,smul_smul]
  module

theorem gaussianArcVelocity_scale (c r : ℝ) (p : Euc d × (Euc d × Euc d)) :
    gaussianArcVelocity r (scaleArcTriple c p)=c • gaussianArcVelocity r p := by
  unfold gaussianArcVelocity scaleArcTriple
  simp only [smul_add,smul_sub,smul_smul]
  module

theorem scoreArcTriple_physical (P : ScoreStepParameters) (f : Query d → Euc d)
    (y x : Euc d) (a : ScoreRowSeed d) :
    scoreArcTriple P (physicalStepState P f y) (P.bar • x) a=
      scaleArcTriple P.bar (x,(physicalScoreSeed P f y a).2) := by
  rw [scoreArcTriple,scoreCenter_physical,P.sqrt_half_variance_physical]
  simp only [scaleArcTriple,physicalScoreSeed,smul_add,smul_smul]

theorem rowQuery_physical (P : ScoreStepParameters) (f : Query d → Euc d)
    (y x : Euc d) (a : ScoreRowSeed d) :
    rowQuery P (physicalStepState P f y) (P.bar • x) a=
      (P.physicalTime,gaussianArc a.2.2 (x,(physicalScoreSeed P f y a).2)) := by
  rw [rowQuery,scoreArc,scoreArcTriple_physical,gaussianArc_scale]
  simp only [smul_smul,inv_mul_cancel₀ P.bar_pos.ne',one_smul]

theorem vp_denoiser_physical (P : ScoreStepParameters) (z r : Euc d) :
    P.bar⁻¹ • (P.bar • z+P.sigmaSq • (P.bar⁻¹ • r))=z+P.physicalTime • r := by
  simp only [smul_add,smul_smul,inv_mul_cancel₀ P.bar_pos.ne',one_smul]
  congr 1
  unfold ScoreStepParameters.physicalTime
  congr 1
  field_simp

theorem oracleRowWeight_physical (P : ScoreStepParameters) (f : Query d → Euc d)
    (y x : Euc d) (a : ScoreRowSeed d) :
    oracleRowWeight P f ((physicalStepState P f y,P.bar • x),a)=
      approxClippedWeight f P.physicalTime P.physicalIncrement P.clipping y a.2.2
        (x,(physicalScoreSeed P f y a).2) := by
  dsimp only [oracleRowWeight,Function.comp_apply]
  rw [rowQuery_physical,rowWeight,cachedDenoiser_physical,scoreArc,scoreArcVelocity,
    scoreArcTriple_physical,gaussianArc_scale,gaussianArcVelocity_scale,vp_denoiser_physical]
  unfold approxClippedWeight approxPhysicalMean scoreClip ClippingMean.clip
  rw [real_inner_smul_left]
  congr 2
  have he : (P.bar/P.sigmaSq)*P.bar=P.physicalTime⁻¹ := by
    unfold ScoreStepParameters.physicalTime
    field_simp
  rw [← mul_assoc,he]

end DiffusionLower.Backup
