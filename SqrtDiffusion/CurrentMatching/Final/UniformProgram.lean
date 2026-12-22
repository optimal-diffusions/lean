import SqrtDiffusion.CurrentMatching.Constants.OperationalMargins
import SqrtDiffusion.CurrentMatching.Constants.InstalledCount
import SqrtDiffusion.CurrentMatching.NativeFamily

/-! The actual source program is fixed from public parameters before any
prior, score-error size or oracle field is supplied. All raw traces are legal. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.CurrentMatching.Constants SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Digestion

structure SamplerInputs where
  d : ℕ
  hd : 1≤d
  ds : ℝ
  hds : 1≤ds
  hdsd : ds≤d
  epsilon : ℝ
  hepsilon : 0<epsilon
  hepsilon_one : epsilon<1
  delta : ℝ
  hdelta : 0<delta
  hdelta_one : delta≤1
  eta : ℝ
  heta : 0<eta
  heta_one : eta≤1

def SamplerInputs.parameters (I : SamplerInputs) (S : PrintedCalibration 4) : Parameters :=
  S.final.common.parameters I.ds I.epsilon I.delta I.eta

theorem SamplerInputs.setup (I : SamplerInputs) (S : PrintedCalibration 4) :
    (I.parameters S).GridSetup I.d :=
  (I.parameters S).gridSetup I.hd I.hds I.heta I.heta_one I.hdelta I.hdelta_one I.hepsilon
    I.hepsilon_one.le S.final.common.tuning.source.tuning.sigmaScale_pos
    S.final.common.tuning.source.tuning.sigmaScale_le_half
    (by
      have H:=S.final.common.confidence.large
      change 2≤S.final.common.Cstar
      linarith only [H])

theorem SamplerInputs.mesh_positive (I : SamplerInputs) (S : PrintedCalibration 4) :
    0<((I.parameters S).config I.d).m ∧
      2*((I.parameters S).config I.d).r^2≤((I.parameters S).config I.d).m := by
  have H := S.final.common.tuning.source.tuning.mesh I.heta I.heta_one
  exact ⟨H.2.2.1,H.2.2.2.1⟩

def SamplerInputs.sampler (I : SamplerInputs) (S : PrintedCalibration 4) : CountedSampler I.d :=
  let p := I.parameters S
  sourceNativeSampler (p.config I.d) I.d (p.gridCount I.d) (p.scaleCount I.d) (p.selectorCount I.d)
    (I.setup S).time (I.setup S).count (I.mesh_positive S).1 (I.mesh_positive S).2

theorem SamplerInputs.sampler_family (I : SamplerInputs) (S : PrintedCalibration 4) :
    let A := I.sampler S
    let : MeasurableSpace A.Tape := A.tapeMeasurable
    DiffusionLower.Companion.ProgramMeasurability.FamilyMeasurable A.program 0 := by
  exact nativeProgramRight_family (sourceProgramConfig ((I.parameters S).config I.d))
    (I.setup S).time (I.setup S).count (I.mesh_positive S).1 (I.mesh_positive S).2

theorem SamplerInputs.sampler_trace (I : SamplerInputs) (S : PrintedCalibration 4)
    (w : (I.sampler S).Tape) {y : EuclideanSpace ℝ (Fin I.d)}
    {tr : List (ScoreEvent (Fin I.d))} (ht : Replies ((I.sampler S).program w) y tr) :
    (tr.length:ℝ)≤(1/2:ℝ)*((I.parameters S).ell I.d)^6*(Real.sqrt I.ds+I.eta*I.ds) ∧
      ∀ e∈tr,I.delta≤e.1.variance := by
  let p := I.parameters S
  let c := p.config I.d
  have hMesh := S.rows_precision I.d I.ds I.epsilon I.delta I.heta I.heta_one
  have hCa : 0≤c.Ca := (inv_pos.mpr S.final.common.tuning.source.tuning.hca).le
  refine ⟨S.final.native_trace_half I.hd I.hds I.hdsd I.hepsilon I.hepsilon_one.le
    I.hdelta I.hdelta_one I.heta I.heta_one (I.setup S).time (I.setup S).count
    (I.mesh_positive S).1 (I.mesh_positive S).2 w ht,?_⟩
  exact (sourceProgramConfig c).nativeSamplerRight_replies_variance_ge I.d
    (p.gridCount I.d) (p.scaleCount I.d) (p.selectorCount I.d)
    (I.setup S).time (I.setup S).count (I.mesh_positive S).1 (I.mesh_positive S).2
    (S.final.common.tuning.source.tuning.mesh I.heta I.heta_one).2.1
    I.heta.le hCa (hMesh.1.trans hMesh.2) (I.setup S).selector I.hdelta rfl w ht

end SqrtDiffusion.CurrentMatching.Final
