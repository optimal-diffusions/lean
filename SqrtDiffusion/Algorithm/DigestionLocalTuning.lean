import SqrtDiffusion.Algorithm.DigestionAnalyticReserve
import SqrtDiffusion.Algorithm.DigestionCalibration
import SqrtDiffusion.Algorithm.NovemberIndependentPaperPredata

/-! Freeze the local constants before the dimension, score accuracy,
noise levels, and final confidence. The actual parameters below retain
the literal executable definitions rather than separately specifying mesh
or predictor data in the theorem. -/
noncomputable section
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Algorithm.Digestion

structure LocalTuning where
  CJ : ℝ
  Cr : ℝ
  Cm : ℝ
  ca : ℝ
  hCJ : 0 < CJ
  hCr : 0 < Cr
  hCm : 0 < Cm
  hca : 0 < ca
  mesh : PaperFixedMeshRight CJ Cr Cm ca
  analytic : PaperSchedule (32*(16+1)) (160*(16+1)) (1/32) (32*(16+1))
    (1/512) (2/paperFixedSpacing) paperFixedSpacing
  kt : ℝ
  r₀ : ℝ
  rL : ℝ
  clip : ℝ
  localMargins : PaperCommonLocalMargins ca (1/512) 1 analytic.step kt r₀ rL clip
  stepHalf : analytic.step ≤ 1/2
  clipSmall : 4*clip^2*paperFixedSpacing*analytic.step ≤ 1/128
  confSmall : paperFixedSpacing*analytic.step ≤ 2

def LocalTuning.sigmaScale (T : LocalTuning) : ℝ :=
  paperFixedSpacing*T.analytic.step/4

theorem LocalTuning.sigmaScale_pos (T : LocalTuning) : 0 < T.sigmaScale := by
  unfold LocalTuning.sigmaScale
  have h : 0 < paperFixedSpacing := by norm_num [paperFixedSpacing]
  exact div_pos (mul_pos h T.analytic.step_pos) (by norm_num)

theorem LocalTuning.sigmaScale_le_half (T : LocalTuning) : T.sigmaScale ≤ 1/2 := by
  unfold LocalTuning.sigmaScale
  linarith only [T.confSmall]

def LocalTuning.parameters (T : LocalTuning)
    (ds eps δ η Cstar CK CO Csel : ℝ) : Parameters where
  ds := ds
  epsilon := eps
  delta := δ
  eta := η
  Cstar := Cstar
  cSigma := T.sigmaScale
  CK := CK
  CO := CO
  Ca := T.ca⁻¹
  Cclip := T.clip
  Csel := Csel
  CJ := T.CJ
  Cr := T.Cr
  Cm := T.Cm

theorem exists_localTuning_below {room : ℝ} (hroom : 0 < room) :
    ∃ T : LocalTuning, T.sigmaScale ≤ room := by
  obtain ⟨CJ,Cr,Cm,ca,hCJ,hCr,hCm,hca,hMesh⟩ :=
    paper_literal_paid_mesh_calibration (γ := 1/16) (cj := 1/16) (cr := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hF : 0 < paperFixedSpacing := by norm_num [paperFixedSpacing]
  let r := min (4*room/paperFixedSpacing) (2/paperFixedSpacing)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨P,kt,r₀,rL,clip,hM,hstep,hhalf,hclip⟩ :=
    exists_shrunk_native_analytic_packet (amp := 1/512) (ca := ca) (bLog := 2/paperFixedSpacing)
      (Csp := paperFixedSpacing) (C := 1) (room := r)
      (by norm_num) hca (by positivity) hF le_rfl hr
  have hconf : paperFixedSpacing*P.step ≤ 2 := by
    have H := (le_div_iff₀ hF).1 (hstep.trans (min_le_right _ _))
    nlinarith only [H]
  have hr' : paperFixedSpacing*P.step/4 ≤ room := by
    have H := (le_div_iff₀ hF).1 (hstep.trans (min_le_left _ _))
    nlinarith only [H]
  exact ⟨⟨CJ,Cr,Cm,ca,hCJ,hCr,hCm,hca,hMesh,P,kt,r₀,rL,clip,hM,hhalf,hclip,hconf⟩,hr'⟩

theorem LocalTuning.actual_mesh (T : LocalTuning)
    (ds eps δ η Cstar CK CO Csel : ℝ) (d : ℕ) (hη : 0 < η) (hη1 : η ≤ 1) :
    let p := T.parameters ds eps δ η Cstar CK CO Csel
    let c := p.config d
    0 < c.r ∧ 0 < c.Jp ∧ 0 < c.m ∧ 2*c.r^2 ≤ c.m ∧
    8*(c.r:ℝ)^2 ≤ (1/16)*(c.m:ℝ) ∧
    (1/2:ℝ)^c.Jp ≤ (1/16)*η*Real.sqrt η ∧
    (1/2:ℝ)^c.r ≤ 1*Real.sqrt η ∧
    p.Ca⁻¹*η*(c.m:ℝ) ≤ 1 := by
  intro p c
  have H := T.mesh hη hη1
  simpa only [c,p,LocalTuning.parameters,Parameters.config,inv_inv,paperPaidDepth,paperPaidRows] using H

end SqrtDiffusion.Algorithm.Digestion
