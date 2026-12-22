import SqrtDiffusion.Algorithm.DigestionRightCounted
import SqrtDiffusion.Algorithm.DigestionNativeKernelLaw

/-! The literal source algorithm fixes Cclip=256. Every grid, cache, mesh,
cap, order and tape parameter is inherited unchanged from the installed table.
Older alternative clipping constants remain separate APIs. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath

def sourceProgramConfig (c : ProgramConfig) : ProgramConfig:={c with Cclip:=256}

@[simp] theorem sourceProgramConfig_a (c : ProgramConfig) : (sourceProgramConfig c).a=c.a:=rfl
@[simp] theorem sourceProgramConfig_b (c : ProgramConfig) : (sourceProgramConfig c).b=c.b:=rfl
@[simp] theorem sourceProgramConfig_eta (c : ProgramConfig) : (sourceProgramConfig c).eta=c.eta:=rfl
@[simp] theorem sourceProgramConfig_sigma (c : ProgramConfig) : (sourceProgramConfig c).sigma=c.sigma:=rfl
@[simp] theorem sourceProgramConfig_ell (c : ProgramConfig) : (sourceProgramConfig c).ell=c.ell:=rfl
@[simp] theorem sourceProgramConfig_D (c : ProgramConfig) : (sourceProgramConfig c).D=c.D:=rfl
@[simp] theorem sourceProgramConfig_ds (c : ProgramConfig) : (sourceProgramConfig c).ds=c.ds:=rfl
@[simp] theorem sourceProgramConfig_CK (c : ProgramConfig) : (sourceProgramConfig c).CK=c.CK:=rfl
@[simp] theorem sourceProgramConfig_CO (c : ProgramConfig) : (sourceProgramConfig c).CO=c.CO:=rfl
@[simp] theorem sourceProgramConfig_Ca (c : ProgramConfig) : (sourceProgramConfig c).Ca=c.Ca:=rfl
@[simp] theorem sourceProgramConfig_m (c : ProgramConfig) : (sourceProgramConfig c).m=c.m:=rfl
@[simp] theorem sourceProgramConfig_Jp (c : ProgramConfig) : (sourceProgramConfig c).Jp=c.Jp:=rfl
@[simp] theorem sourceProgramConfig_r (c : ProgramConfig) : (sourceProgramConfig c).r=c.r:=rfl
@[simp] theorem sourceProgramConfig_Cclip (c : ProgramConfig) : (sourceProgramConfig c).Cclip=256:=rfl
@[simp] theorem sourceProgramConfig_hf (c : ProgramConfig) (N : ℕ) : (sourceProgramConfig c).hf N=c.hf N:=rfl
@[simp] theorem sourceProgramConfig_stepAt (c : ProgramConfig) (N : ℕ) {J : ℕ} (j : Level J) :
    (sourceProgramConfig c).stepAt N j=c.stepAt N j:=rfl
@[simp] theorem sourceProgramConfig_hc (c : ProgramConfig) (N J : ℕ) : (sourceProgramConfig c).hc N J=c.hc N J:=rfl
@[simp] theorem sourceProgramConfig_cap (c : ProgramConfig) (N J : ℕ) : (sourceProgramConfig c).cap N J=c.cap N J:=rfl
@[simp] theorem sourceProgramConfig_order (c : ProgramConfig) : (sourceProgramConfig c).order=c.order:=rfl
@[simp] theorem sourceProgramConfig_precision (c : ProgramConfig) : (sourceProgramConfig c).precision=c.precision:=rfl
@[simp] theorem sourceProgramConfig_localRadius (c : ProgramConfig) (h : ℝ) :
    (sourceProgramConfig c).localRadius h=256*Real.sqrt (c.eta*(4*c.sigma/h)):=rfl

theorem sourceProgramConfig_nativeTape (c : ProgramConfig) (d N J q : ℕ) :
    (sourceProgramConfig c).NativeTape d N J q=c.NativeTape d N J q:=rfl

theorem sourceProgramConfig_nativeInputLaw (c : ProgramConfig) (d N J q : ℕ) :
    (sourceProgramConfig c).nativeInputLaw d N J q=c.nativeInputLaw d N J q:=rfl

theorem sourceProgramConfig_nativeSelector (c : ProgramConfig) {d N J q : ℕ}
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (sourceProgramConfig c).nativeSelector (N:=N) (J:=J) (q:=q) score=c.nativeSelector score:=rfl

theorem sourceProgramConfig_nativeRecorder (c : ProgramConfig) {d N J : ℕ}
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (sourceProgramConfig c).nativeRecorder (N:=N) (J:=J) score=c.nativeRecorder score:=rfl

theorem sourceProgramConfig_draw (c : ProgramConfig) {d N J q : ℕ}
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (sourceProgramConfig c).draw (N:=N) (J:=J) (q:=q) score=c.draw score:=rfl

theorem sourceProgramConfig_nativeReadout (c : ProgramConfig) {d N : ℕ} :
    (sourceProgramConfig c).nativeReadout (N:=N) (d:=d)=c.nativeReadout:=rfl

end SqrtDiffusion.CurrentUpper
