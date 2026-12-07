import SqrtDiffusion.Algorithm.NovemberIndependentPaperChosenHsite
import SqrtDiffusion.Algorithm.NovemberPaperExecutedPrescribedCap
import SqrtDiffusion.Algorithm.NovemberGridPaidRowPlan

/-! Named literal input and output of the calibrated executable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.November SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

structure PaperPhysicalInput (d : ℕ) where
  ds : ℝ
  η : ℝ
  δ : ℝ
  ξ : ℝ
  ambient : 2 ≤ (d:ℝ)
  intrinsicOne : 1 ≤ ds
  intrinsicAmbient : ds ≤ (d:ℝ)
  etaPos : 0 < η
  etaLe : η ≤ 1
  deltaPos : 0 < δ
  deltaLe : δ ≤ 1
  xiPos : 0 < ξ
  xiLt : ξ < 1/4

namespace PaperPhysicalInput
variable {d : ℕ} (X : PaperPhysicalInput d) (B : PaperUniversalPredata)
local notation "E" => EuclideanSpace ℝ (Fin d)

def a : ℝ := executedStart d X.ξ
def b : ℝ := executedEnd X.δ
def L : ℝ := paperQueryLog d X.η X.δ X.ξ
def T : ℝ := paperQueryHorizon d X.δ X.ξ
def D : ℝ := X.ds+X.L
def k : ℝ := B.C*X.L
def σ : ℝ := B.schedule.source.step/(4*X.k B)
def N : ℕ := paperGridCount X.T X.D (X.σ B)
def J : ℕ := paperGridDepth X.T X.D (X.σ B) X.η
def hf : ℝ := (X.b-X.a)/(X.N B:ℝ)
def q : ℕ := Nat.ceil (1*X.k B)
def m : ℕ := paperPaidRows B.Cr B.Cm X.η
def Jp : ℕ := paperPaidDepth B.CJ X.η
def r : ℕ := Nat.ceil (B.Cr*Real.log (Real.exp 1/X.η))
def ε : ℝ := Real.exp (-(X.k B))
def M : ℕ := prescribedCap B.schedule.capCoeff X.T (step (X.hf B) (X.J B)) (X.J B) (X.k B) X.ds

include X in
theorem hAmbient : 1 ≤ (d:ℝ) := by linarith only [X.ambient]
theorem time_width : X.b-X.a=X.T := by
  have hd : 0 < (d:ℝ) := zero_lt_one.trans_le X.hAmbient
  dsimp only [b,a,executedStart,executedEnd,T,paperQueryHorizon]
  rw [Real.log_div hd.ne' (pow_ne_zero 2 X.xiPos.ne'),Real.log_div hd.ne'
    (mul_ne_zero X.deltaPos.ne' (pow_ne_zero 2 X.xiPos.ne')),
    Real.log_mul X.deltaPos.ne' (pow_ne_zero 2 X.xiPos.ne')]
  ring

include B in
theorem L_gt_two : 2 < X.L := by
  have hp := paper_log_scales X.ambient X.intrinsicOne X.intrinsicAmbient X.etaPos X.etaLe X.deltaPos
    X.deltaLe X.xiPos X.xiLt.le (by linarith only [B.C_large] : 1≤B.C)
      B.schedule.source.step_pos B.schedule.localMargins.step_one
  exact hp.1

include B in
theorem T_gt_one : 1 < X.T := by
  have hp := paper_log_scales X.ambient X.intrinsicOne X.intrinsicAmbient X.etaPos X.etaLe X.deltaPos
    X.deltaLe X.xiPos X.xiLt.le (by linarith only [B.C_large] : 1≤B.C)
      B.schedule.source.step_pos B.schedule.localMargins.step_one
  have hT : (1/2:ℝ)*Real.log ((d:ℝ)/(X.δ*X.ξ^2)) = X.T := by dsimp only [T,paperQueryHorizon]; ring
  rw [← hT]
  exact hp.2.1

include B in
theorem a_lt_b : X.a < X.b := sub_pos.mp (X.time_width.symm ▸ zero_lt_one.trans (X.T_gt_one B))

theorem N_pos : 0 < X.N B := by
  have hp := paper_log_scales X.ambient X.intrinsicOne X.intrinsicAmbient X.etaPos X.etaLe X.deltaPos
    X.deltaLe X.xiPos X.xiLt.le (by linarith only [B.C_large] : 1≤B.C)
      B.schedule.source.step_pos B.schedule.localMargins.step_one
  apply Nat.ceil_pos.mpr
  have hT : (1/2:ℝ)*Real.log ((d:ℝ)/(X.δ*X.ξ^2)) = X.T := by dsimp only [T,paperQueryHorizon]; ring
  rw [hT] at hp
  exact zero_lt_one.trans_le hp.2.2.2.2.2.2.2

theorem m_pos : 0 < X.m B := (B.mesh X.etaPos X.etaLe).2.2.1
theorem r_fits : 2*(X.r B)^2 ≤ X.m B := (B.mesh X.etaPos X.etaLe).2.2.2.1

abbrev PredictorTape := Fin (fullHorizonPaidCount (X.m B) (X.Jp B)) → E
def pad : Draw (X.J B) (X.PredictorTape B) := (0,fun _ => 0)
def radius (k₀ : Addr (X.N B) (X.J B)) : ℝ :=
  B.schedule.clip*Real.sqrt (X.η*(4*X.σ B/step (X.hf B) k₀.2.val))
def plan (score : ℝ → E → E) :=
  paperPaidRowPlan (X.a_lt_b B) (X.N_pos B) X.η B.ca (X.m B) (X.Jp B) (X.r B)
    (X.m_pos B) (X.r_fits B) (X.radius B) score
def selector (score : ℝ → E → E) : State (X.N B) E × (Fin (X.q B) → E) → Level (X.J B) :=
  select (uniformClock X.a X.b) (X.hf B) X.η (X.σ B)
    (Function.uncurry (Oracle.normalizedField score))

theorem selector_measurable (score : ℝ → E → E) (hs : Measurable (Function.uncurry score)) :
    Measurable (X.selector B score) :=
  measurable_select _ _ _ _ _ (Oracle.measurable_normalizedField hs)

def algorithmOutput (score : ℝ → E → E) (hs : Measurable (Function.uncurry score)) : Measure E :=
  let F := X.plan B score
  let step := F.executedKernel X.a X.b X.η B.C (X.ε B) score
    (fun j => F.measurable_readEndpoint X.a X.b X.η B.C (X.ε B) score hs j
      (paperPaidRowPlan_cache_measurable (X.a_lt_b B) (X.N_pos B) X.η B.ca (X.m B) (X.Jp B) (X.r B)
        (X.m_pos B) (X.r_fits B) (X.radius B) score hs j)
      (paperPaidRowPlan_node_measurable (X.a_lt_b B) (X.N_pos B) X.η B.ca (X.m B) (X.Jp B) (X.r B)
        (X.m_pos B) (X.r_fits B) (X.radius B) score hs j))
  (implLaw (seededReadout (probeLaw (ι := Fin d) (X.q B)) (X.selector B score)
    (X.selector_measurable B score hs))
    (seededReadout (predictorTapeLaw (ι := Fin d) (X.m B) (X.Jp B)) recordPredictorTape
      measurable_recordPredictorTape) (X.pad B) step (stdGaussian E) (X.M B)).map
    (capOutput (X.M B) X.δ)

instance algorithmOutput_probability (score : ℝ → E → E) (hs : Measurable (Function.uncurry score)) :
    IsProbabilityMeasure (X.algorithmOutput B score hs) := by
  dsimp only [algorithmOutput]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_capOutput (X.M B) X.δ).aemeasurable).mpr inferInstance

end PaperPhysicalInput
end SqrtDiffusion.NovemberGridPadding.SinglePath
