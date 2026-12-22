import SqrtDiffusion.CurrentMatching.DDPM.PhysicalNoiseFormula

/-! The DDPM normalization of an ordinary drift primitive. The noise is
handled by the proved pathwise IBP identity, without differentiating it. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

def clockedPrimitiveState (hab : a≤b) (x : E) (w : VectorPath 0 (ddpmClock a b) ι)
    (g : ℝ → E) (u : ℝ) : E :=
  Real.exp u • (x+physicalSignal hab w u-physicalSignal hab w a+∫ r in (0:ℝ)..ddpmClock a u,g r)

theorem clockedPrimitive_equation (hab : a≤b) (x : E) (w : VectorPath 0 (ddpmClock a b) ι)
    (g : ℝ → E) (hg : Continuous g) (u : Icc a b) :
    clockedPrimitiveState hab x w g u=Real.exp a • x+Real.sqrt 2 • ddpmBrownianPath hab w u+
      ∫ v in a..(u:ℝ),clockedPrimitiveState hab x w g v+(2*Real.exp (-v)) • g (ddpmClock a v) := by
  let Y:=physicalSignal hab w
  let A : ℝ → E:=fun v => x-Y a+∫ r in (0:ℝ)..ddpmClock a v,g r
  let F : ℝ → E:=fun v => Real.exp v • A v
  have hPrimitive (r : ℝ) : HasDerivAt (fun s => ∫ q in (0:ℝ)..s,g q) (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hCoeff (v : ℝ) : Real.exp v*(2*Real.exp (-2*v))=2*Real.exp (-v) := by
    calc
      _ = 2*(Real.exp v*Real.exp (-2*v)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hDeriv (v : ℝ) : HasDerivAt F (F v+(2*Real.exp (-v)) • g (ddpmClock a v)) v := by
    have hA:= (hasDerivAt_const v (x-Y a)).add ((hPrimitive (ddpmClock a v)).scomp v (hasDerivAt_ddpmClock a v))
    have H:=(Real.hasDerivAt_exp v).smul hA
    convert H using 1
    · rfl
    · simp only [zero_add,smul_smul,hCoeff]
      change F v+(2*Real.exp (-v)) • g (ddpmClock a v)=
        (2*Real.exp (-v)) • g (ddpmClock a v)+F v
      exact add_comm _ _
  have hF : Continuous F:=continuous_iff_continuousAt.mpr (fun v => (hDeriv v).continuousAt)
  have hgClock : Continuous (fun v => g (ddpmClock a v)):=hg.comp
    (continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_ddpmClock a v).continuousAt))
  have hFprime : Continuous (fun v => F v+(2*Real.exp (-v)) • g (ddpmClock a v)) :=
    hF.add ((by fun_prop : Continuous (fun v : ℝ => 2*Real.exp (-v))).smul hgClock)
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hDeriv v)
    (hFprime.intervalIntegrable a u)
  have hZA (v : ℝ) : clockedPrimitiveState hab x w g v=F v+Real.exp v • Y v := by
    dsimp [clockedPrimitiveState,F,A,Y]
    module
  have hFa : F a=Real.exp a • (x-Y a) := by simp [F,A,ddpmClock_initial]
  have hYcont : Continuous (fun v => Real.exp v • Y v):=by
    exact Real.continuous_exp.smul (continuous_physicalSignal hab w)
  have hIntegral : (∫ v in a..(u:ℝ),clockedPrimitiveState hab x w g v+(2*Real.exp (-v)) • g (ddpmClock a v))=
      (F u-F a)+(∫ v in a..(u:ℝ),Real.exp v • Y v) := by
    calc
      _ = ∫ v in a..(u:ℝ),(F v+(2*Real.exp (-v)) • g (ddpmClock a v))+Real.exp v • Y v := by
        apply intervalIntegral.integral_congr
        intro v _
        change clockedPrimitiveState hab x w g v+(2*Real.exp (-v)) • g (ddpmClock a v)=_
        rw [hZA]
        module
      _ = _ := by
        rw [intervalIntegral.integral_add (hFprime.intervalIntegrable a u) (hYcont.intervalIntegrable a u),hFTC]
  have hNoise : Real.sqrt 2 • ddpmBrownianPath hab w u=
      Real.exp (u:ℝ) • Y u-Real.exp a • Y a-∫ v in a..(u:ℝ),Real.exp v • Y v := by
    rw [ddpmBrownianPath_formula,smul_smul,mul_inv_cancel₀ (by positivity : Real.sqrt 2≠0),one_smul]
    rw [← physicalSignal_initial hab w]
  rw [hIntegral,hNoise,hZA u,hFa]
  module

end SqrtDiffusion.CurrentMatching.DDPM
