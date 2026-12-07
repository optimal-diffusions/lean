import SqrtDiffusion.Parameters.CoarseTrajectoryCalibration
import SqrtDiffusion.Algorithm.Execution.CoarseStartupResidual

/-! # A compatible constants-only choice for the direct coarse residual

C0 is fixed before CL2. All predecessor choices are made first and CL1 is
raised last. This is a numerical certificate, with no problem data, execution
or desired residual conclusion in its fields.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior Algorithm.Execution

def directCoarseResidualRate : ℝ := Real.log (26/25)
def directCoarseResidualPrefactor : ℝ := 13440*Real.sqrt (6*interpolationRemainderConstant 2)
def directCoarseResidualLogCoefficient (c : Constants) : ℝ := 7/2+2*(c.CL2:ℝ)
def directCoarseResidualLogConstant (c : Constants) : ℝ :=
  max (Real.log (4*directCoarseResidualPrefactor)+3*Real.log (c.C0+1)+Real.log 2/2+4+2*(c.CL2:ℝ))
    (max (Real.log (256*coarseStartupMeanConstant)+3*Real.log 2/2+3+2*(c.CL2:ℝ))
      (Real.log (32/eulerTiltCommonRadius (1/32))+2))

theorem directCoarseResidualRate_pos : 0<directCoarseResidualRate :=
  Real.log_pos (by norm_num)

theorem directCoarseResidualLogCoefficient_nonneg (c : Constants) :
    0≤directCoarseResidualLogCoefficient c := by unfold directCoarseResidualLogCoefficient; positivity

theorem directCoarseResidualLogConstant_nonneg (c : Constants) :
    0≤directCoarseResidualLogConstant c := by
  have hr := eulerTiltCommonRadius_pos (by norm_num : (0:ℝ)<1/32)
  have hr1 := eulerTiltCommonRadius_le_one (1/32:ℝ)
  have hlog := Real.log_nonneg ((le_div_iff₀ hr).mpr (by linarith :
    1*eulerTiltCommonRadius (1/32)≤(32:ℝ)))
  exact (show 0≤Real.log (32/eulerTiltCommonRadius (1/32))+2 by linarith).trans
    ((le_max_right _ _).trans (le_max_right _ _))

/-- A sufficient explicit lower bound on CL1, compatible with all previous choices. -/
def DirectCoarseResidualCalibration (c : Constants) (Cstar : ℝ) : Prop :=
  CoarseTrajectoryCalibration c Cstar ∧
    directCoarseResidualLogConstant c+directCoarseResidualLogCoefficient c*Real.log c.CL1≤
      directCoarseResidualRate*c.C0*c.CL1

private theorem log_le_two_sqrt {x : ℝ} (hx : 0<x) : Real.log x≤2*Real.sqrt x := by
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hh
  linarith

private theorem log_budget_of_lower_bounds {A B theta x : ℝ}
    (hB : 0≤B) (htheta : 0<theta) (hx : 1≤x)
    (ha : 2*A/theta≤x) (hb : (4*B/theta)^2≤x) :
    A+B*Real.log x≤theta*x := by
  have hx0 : 0<x := by linarith
  have hroot : 4*B/theta≤Real.sqrt x := by
    have hq : 0≤4*B/theta := by positivity
    nlinarith [Real.sq_sqrt hx0.le,Real.sqrt_nonneg x]
  have hA' : A≤theta*x/2 := by
    have ha' := (div_le_iff₀ htheta).mp ha
    nlinarith
  have hB' : B≤theta*Real.sqrt x/4 := by
    have hb' := (div_le_iff₀ htheta).mp hroot
    nlinarith
  have hBlog : B*Real.log x≤theta*x/2 := by
    calc _ ≤B*(2*Real.sqrt x) := mul_le_mul_of_nonneg_left (log_le_two_sqrt hx0) hB
         _ = 2*Real.sqrt x*B := by ring
         _ ≤2*Real.sqrt x*(theta*Real.sqrt x/4) :=
            mul_le_mul_of_nonneg_left hB' (by positivity)
         _ = theta*(Real.sqrt x)^2/2 := by ring
         _ = theta*x/2 := by rw [Real.sq_sqrt hx0.le]
  linarith

/-- All fixed scalar fields precede the final CL1 maximum; no data is inspected. -/
def calibrateDirectCoarseResidual (c : Constants) (Cstar : ℝ) : Constants :=
  let base := calibrateCoarseTrajectory c Cstar
  let theta := directCoarseResidualRate*base.C0
  let value := max base.CL1 (max 1 (max
    (2*directCoarseResidualLogConstant base/theta)
    ((4*directCoarseResidualLogCoefficient base/theta)^2)))
  {base with CL1 := value
             one_le_CL1 := base.one_le_CL1.trans (le_max_left _ _)}

theorem calibrateDirectCoarseResidual_calibrated (c : Constants) (Cstar : ℝ) :
    DirectCoarseResidualCalibration (calibrateDirectCoarseResidual c Cstar) Cstar := by
  let base := calibrateCoarseTrajectory c Cstar
  let theta := directCoarseResidualRate*base.C0
  let value := max base.CL1 (max 1 (max
    (2*directCoarseResidualLogConstant base/theta)
    ((4*directCoarseResidualLogCoefficient base/theta)^2)))
  have hb := calibrateCoarseTrajectory_calibrated c Cstar
  have hv : base.CL1≤value := le_max_left _ _
  have htheta : 0<theta := mul_pos directCoarseResidualRate_pos (by linarith [base.one_le_C0])
  have hx : 1≤value := (le_max_left _ _).trans (le_max_right _ _)
  have ha : 2*directCoarseResidualLogConstant base/theta≤value :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hd : (4*directCoarseResidualLogCoefficient base/theta)^2≤value :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  constructor
  · refine ⟨⟨⟨hb.1.1.1,?_⟩,hb.1.2.1,?_⟩,hb.2.1,?_⟩
    · exact hb.1.1.2.trans hv
    · exact hb.1.2.2.trans hv
    · exact hb.2.2.trans hv
  · change directCoarseResidualLogConstant base+directCoarseResidualLogCoefficient base*Real.log value≤
      directCoarseResidualRate*base.C0*value
    exact log_budget_of_lower_bounds (directCoarseResidualLogCoefficient_nonneg base) htheta hx ha hd

/-- The final numerical choice raises CL1 and preserves the already fixed fields. -/
theorem calibrateDirectCoarseResidual_preserves (c : Constants) (Cstar : ℝ) :
    (calibrateDirectCoarseResidual c Cstar).C0=c.C0 ∧
    (calibrateDirectCoarseResidual c Cstar).CL2=(calibrateCoarseTrajectory c Cstar).CL2 ∧
    (calibrateCoarseTrajectory c Cstar).CL1≤(calibrateDirectCoarseResidual c Cstar).CL1 :=
  ⟨rfl,rfl,le_max_left _ _⟩

end SqrtDiffusion.Parameters
