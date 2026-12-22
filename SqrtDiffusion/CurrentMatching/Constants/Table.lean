import SqrtDiffusion.CurrentMatching.Constants.Calibration
import SqrtDiffusion.CurrentUpper.SourceProgramConfig

/-! The printed parameter table uses precisely the source executable
configuration, including clipping256 and its rounded corrector order. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding.SinglePath

def CommonCalibration.parameters (S : CommonCalibration) (ds ε δ η : ℝ) : Parameters :=
  sourceProblemParameters S.source.source ds ε δ η

def CommonCalibration.config (S : CommonCalibration) (d : ℕ) (ds ε δ η : ℝ) : ProgramConfig :=
  sourceProgramConfig ((S.parameters ds ε δ η).config d)

theorem CommonCalibration.table (S : CommonCalibration) (d : ℕ) (ds ε δ η h : ℝ) :
    let p := S.parameters ds ε δ η
    let c := S.config d ds ε δ η
    p.Cstar=S.Cstar ∧ p.cSigma=S.tuning.source.tuning.sigmaScale ∧
    c.D=ds+p.ell d ∧ c.sigma=p.cSigma/p.ell d ∧ c.eta=η ∧ c.Cclip=256 ∧
    c.Ca=S.tuning.source.tuning.ca⁻¹ ∧
    c.Jp=Nat.ceil (S.tuning.source.tuning.CJ*Real.log (Real.exp 1/η)) ∧
    c.r=Nat.ceil (S.tuning.source.tuning.Cr*Real.log (Real.exp 1/η)) ∧
    c.m=Nat.ceil (S.tuning.source.tuning.Cm*(c.r:ℝ)^2) ∧
    c.order=Nat.ceil (2*p.ell d) ∧
    c.precision=c.sigma/(c.ell*c.D) ∧
    c.localRadius h=256*Real.sqrt (η*(4*c.sigma/h)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem source_corrector_order_margin {sigma scale ell : ℝ}
    (hσ : 0≤sigma) (he : 1≤ell) (hscale : sigma*ell=scale)
    (hsmall : scale≤1/(2048*256^2)) :
    4*256^2*sigma≤1/(128*((Nat.ceil (2*ell):ℝ)+1)) := by
  have hn : (Nat.ceil (2*ell):ℝ)+1≤4*ell := by
    have H := (Nat.ceil_lt_add_one (by linarith only [he] : 0≤2*ell)).le
    linarith only [H,he]
  have hReserve : 2048*256^2*scale≤1 := by linarith only [hsmall]
  apply (le_div_iff₀ (by positivity : 0<128*((Nat.ceil (2*ell):ℝ)+1))).mpr
  calc
    _ = (512*256^2*sigma)*((Nat.ceil (2*ell):ℝ)+1) := by ring
    _ ≤ (512*256^2*sigma)*(4*ell) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = 2048*256^2*scale := by rw [← hscale]; ring
    _ ≤ _ := hReserve

theorem CommonCalibration.corrector_order_margin (S : CommonCalibration)
    (d : ℕ) (ds ε δ η : ℝ) (he : 1≤(S.parameters ds ε δ η).ell d) :
    let c := S.config d ds ε δ η
    4*c.Cclip^2*c.sigma≤1/(128*((c.order:ℝ)+1)) := by
  let p := S.parameters ds ε δ η
  have hscale : (p.config d).sigma*p.ell d=S.tuning.source.tuning.sigmaScale := by
    change (S.tuning.source.tuning.sigmaScale/p.ell d)*p.ell d=_
    exact div_mul_cancel₀ _ (by linarith only [he])
  exact source_corrector_order_margin (div_nonneg S.tuning.source.tuning.sigmaScale_pos.le
    (by linarith only [he])) he hscale S.tuning.corrector

end SqrtDiffusion.CurrentMatching.Constants
