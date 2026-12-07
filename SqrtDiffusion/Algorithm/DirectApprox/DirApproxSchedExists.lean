import SqrtDiffusion.Parameters.DirApproxSchedData
import SqrtDiffusion.Parameters.DirApproxSchedResidual
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxSchedGuards

/-! Existence of the calibration for the direct approximate-score step.  The predicate
`DirApproxCalibration c A X` (retained calibration, coarse and fine residual calibration and the
`DirApproxExtra` lower bounds) is satisfiable for every `A`, `X`, `c0`: all conditions are lower bounds on
`CL1`, `CL2`, `CW`, `Cloc`, composed in the manuscript's order of constants.  `S0` is an inhabitant of
`DirApproxSchedData` with `d* = 1`; there `h_c < h_f`, so the coarse theorems hold there vacuously
(a non-empty coarse range needs `(n0+L1)·L2² ≤ d1`).  Produced by the independent reviewer of the
`DirApproxSched*` batch. -/
open SqrtDiffusion.Parameters SqrtDiffusion

namespace SqrtDiffusion.Algorithm.DirectApprox.SchedExists
noncomputable section

def preC (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) : Constants :=
  { c0 with
    CL2 := max c0.CL2 (max 4 (2 * (A.ml + A.COmega + 4)))
    Cloc := max c0.Cloc 5
    CL1 := max c0.CL1 (max (64 * ((max c0.CL2 (max 4 (2 * (A.ml + A.COmega + 4))) : ℕ) : ℝ) ^ 2)
      (max ((12 * ((max c0.CL2 (max 4 (2 * (A.ml + A.COmega + 4)))  : ℕ) : ℝ) + 4) ^ 2)
      (max (2 * Real.log 60) (max (2 + Real.log (1 / c0.ca)) (Real.log (23 / X.κ))))))
    one_le_CL2 := c0.one_le_CL2.trans (le_max_left _ _)
    one_le_Cloc := c0.one_le_Cloc.trans (le_max_left _ _)
    one_le_CL1 := c0.one_le_CL1.trans (le_max_left _ _) }

def c1 (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) : Constants :=
  calibrateRetained (preC c0 A X) A
def c2 (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) : Constants :=
  calibrateDirectCoarseResidual (c1 c0 A X) X.Cstar
def c3 (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) : Constants :=
  calibrateDirectFineResidual (c2 c0 A X) X.cm X.Cm

theorem c3_CL2 (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    (c3 c0 A X).CL2 = (c1 c0 A X).CL2 := by
  simp [c3, c2, c1, calibrateDirectFineResidual, calibrateDirectCoarseResidual, calibrateCoarseTrajectory,
    calibratePrecorrector, calibrateFullReservation, calibrateRetained, preC]

theorem c1_CL2 (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    (c1 c0 A X).CL2 = max c0.CL2 (max 4 (2 * (A.ml + A.COmega + 4))) := by
  simp [c1, calibrateRetained, calibrateFullReservation, preC]

theorem c3_Cloc (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    (c3 c0 A X).Cloc = (c1 c0 A X).Cloc := by
  simp [c3, c2, c1, calibrateDirectFineResidual, calibrateDirectCoarseResidual, calibrateCoarseTrajectory,
    calibratePrecorrector, calibrateFullReservation, calibrateRetained, preC]

theorem c3_CW (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    (c3 c0 A X).CW = (c1 c0 A X).CW := by
  simp [c3, c2, c1, calibrateDirectFineResidual, calibrateDirectCoarseResidual, calibrateCoarseTrajectory,
    calibratePrecorrector, calibrateFullReservation, calibrateRetained, preC]


theorem c3_CL1_ge_c1 (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    (c1 c0 A X).CL1 ≤ (c3 c0 A X).CL1 := by
  have h1 := calibrateDirectCoarseResidual_preserves (c1 c0 A X) X.Cstar
  have h2 := calibrateCoarseTrajectory_ge (c1 c0 A X) X.Cstar
  have h3 := calibrateDirectFineResidual_preserves (c2 c0 A X) X.cm X.Cm
  exact h2.2.2.2.trans (h1.2.2.trans h3.2.2)

theorem coarse_thr (c : Constants) (Cs : ℝ) :
    2 * directCoarseResidualLogConstant (calibrateDirectCoarseResidual c Cs) /
        (directCoarseResidualRate * (calibrateDirectCoarseResidual c Cs).C0) ≤
      (calibrateDirectCoarseResidual c Cs).CL1 ∧
    (4 * directCoarseResidualLogCoefficient (calibrateDirectCoarseResidual c Cs) /
        (directCoarseResidualRate * (calibrateDirectCoarseResidual c Cs).C0)) ^ 2 ≤
      (calibrateDirectCoarseResidual c Cs).CL1 := by
  constructor
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))


theorem c3_retained (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    RetainedCalibration (c3 c0 A X) A := by
  have hc := calibrateRetained_calibrated (preC c0 A X) A
  exact retainedCal_mono_CL1 (c := c1 c0 A X) hc (c3 c0 A X) rfl (c3_CL2 c0 A X) rfl rfl
    (c3_CW c0 A X) (c3_Cloc c0 A X) (c3_CL1_ge_c1 c0 A X)

theorem c3_coarse (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    DirectCoarseResidualCalibration (c3 c0 A X) X.Cstar := by
  have hc2 := calibrateDirectCoarseResidual_calibrated (c1 c0 A X) X.Cstar
  have hthr := coarse_thr (c1 c0 A X) X.Cstar
  have hle : (c2 c0 A X).CL1 ≤ (c3 c0 A X).CL1 :=
    (calibrateDirectFineResidual_preserves (c2 c0 A X) X.cm X.Cm).2.2
  obtain ⟨⟨⟨⟨hf1, hf2⟩, h5, h18⟩, h4, hB⟩, hlog⟩ := hc2
  refine ⟨⟨⟨⟨hf1, hf2.trans hle⟩, h5, h18.trans hle⟩, h4, hB.trans hle⟩, ?_⟩
  have hC0 : (c3 c0 A X).C0 = (c2 c0 A X).C0 := rfl
  have hx : 1 ≤ (c3 c0 A X).CL1 := (c3 c0 A X).one_le_CL1
  have hθ : 0 < directCoarseResidualRate * (c2 c0 A X).C0 :=
    mul_pos directCoarseResidualRate_pos (by linarith [(c2 c0 A X).one_le_C0])
  have := retainedCal_log_budget (A := directCoarseResidualLogConstant (c2 c0 A X))
    (B := directCoarseResidualLogCoefficient (c2 c0 A X)) (θ := directCoarseResidualRate * (c2 c0 A X).C0)
    (x := (c3 c0 A X).CL1) (directCoarseResidualLogCoefficient_nonneg _) hθ hx
    (hthr.1.trans hle) (hthr.2.trans hle)
  exact this


theorem c3_fine (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    DirectFineResidualCalibration (c3 c0 A X) X.cm X.Cm :=
  calibrateDirectFineResidual_calibrated (c2 c0 A X) X.cm_pos X.Cm_ge

theorem c3_extra (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    DirApproxExtra (c3 c0 A X) X := by
  have h1 : (preC c0 A X).CL1 ≤ (c3 c0 A X).CL1 :=
    (calibrateRetained_ge (preC c0 A X) A).2.2.trans (c3_CL1_ge_c1 c0 A X)
  have hL2 : ((c3 c0 A X).CL2 : ℝ) = ((max c0.CL2 (max 4 (2 * (A.ml + A.COmega + 4))) : ℕ) : ℝ) := by
    rw [c3_CL2, c1_CL2]
  have hca : (c3 c0 A X).ca = c0.ca := rfl
  unfold DirApproxExtra
  rw [hL2, hca]
  have hp : ∀ y, y ≤ (preC c0 A X).CL1 → y ≤ (c3 c0 A X).CL1 := fun y hy => hy.trans h1
  refine ⟨hp _ ?_, hp _ ?_, hp _ ?_, hp _ ?_, hp _ ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))

theorem exists_calibration (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    DirApproxCalibration (c3 c0 A X) A X :=
  ⟨c3_retained c0 A X, c3_coarse c0 A X, c3_fine c0 A X, c3_extra c0 A X⟩


def X0 : DirApproxConsts where
  Cstar := 32
  κ := 1 / 4
  κmix := 1
  cCov := 1 / 48
  κp := 2
  κA := 2
  cm := 1
  Cm := 1
  Cstar_ge := le_rfl
  κ_pos := by norm_num
  κ_le := by norm_num
  κmix_pos := by norm_num
  κmix_le := by norm_num
  cCov_pos := by norm_num
  cCov_le := by norm_num
  κp_gt := by norm_num
  κA_gt := by norm_num
  cm_pos := by norm_num
  Cm_ge := le_rfl

theorem dirApproxKlMin_one_le (X : DirApproxConsts) : 1 ≤ dirApproxKlMin X := by
  have h := (dirApproxM_ge X).1
  unfold dirApproxKlMin
  exact one_le_pow₀ (by nlinarith)

def A0 (X : DirApproxConsts) : RetainedAnalysis where
  Kl := dirApproxKlMin X
  ml := 4
  θ := min (dirApproxThetaMax X) (SqrtDiffusion.Posterior.fineLocalRadius X.cm X.Cm / 32)
  COmega := 8
  cRho := 1
  Cgrid := 48
  CL := 11
  Cest := 176
  Kest := 1
  Cres := 1
  Cpoly := 2
  one_le_Kl := dirApproxKlMin_one_le X
  θ_pos := lt_min (dirApproxThetaMax_pos X) (by
    have := SqrtDiffusion.Posterior.fineLocalRadius_pos X.cm_pos X.Cm_ge; positivity)
  θ_le_quarter := (min_le_left _ _).trans (by
    unfold dirApproxThetaMax
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  cRho_pos := by norm_num
  cRho_le_one := le_rfl
  Cgrid_ge := by norm_num
  CL_pos := by norm_num
  Cest_ge := by norm_num
  Kest_nonneg := by norm_num
  one_le_Cres := le_rfl
  two_le_Cpoly := le_rfl

theorem bounds0 : DirApproxAnalysisBounds (A0 X0) X0 where
  Kl_ge := le_rfl
  Kest_le := dirApproxKlMin_one_le X0
  ml_ge := le_rfl
  COmega_ge := by decide
  θ_le := min_le_left _ _
  θ_le_fine := by
    have := min_le_right (dirApproxThetaMax X0) (SqrtDiffusion.Posterior.fineLocalRadius X0.cm X0.Cm / 32)
    show 32 * min _ _ ≤ _
    linarith

def c00 : Constants where
  CL1 := 1
  C0 := 1
  CT := 1
  Cclip := 1
  ca := 1 / 20
  CL2 := 1
  CW := 1
  Cloc := 1
  one_le_CL1 := le_rfl
  one_le_C0 := le_rfl
  one_le_CT := le_rfl
  Cclip_pos := by norm_num
  ca_pos := by norm_num
  ca_lt_tenth := by norm_num
  one_le_CL2 := le_rfl
  one_le_CW := le_rfl
  one_le_Cloc := le_rfl

def data0 : ProblemData where
  d := 2
  delta := 1 / 2
  xi := 1 / 8
  dstar := 1
  two_le_d := le_rfl
  delta_pos := by norm_num
  delta_le_one := by norm_num
  xi_pos := by norm_num
  xi_lt_quarter := by norm_num
  one_le_dstar := le_rfl
  dstar_le_d := by norm_num

def sched0 : ReferenceSchedule (c3 c00 (A0 X0) X0) data0 where
  n0 := 1
  sqrt_dstar_le := by simp [data0]
  n0_le_dstar := by simp [data0]

def S0 : DirApproxSchedData where
  c := c3 c00 (A0 X0) X0
  data := data0
  sched := sched0
  A := A0 X0
  X := X0
  cal := exists_calibration c00 (A0 X0) X0
  bounds := bounds0

example : 0 < S0.hC := S0.sched.hC_pos
end
end SqrtDiffusion.Algorithm.DirectApprox.SchedExists
