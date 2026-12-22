import SqrtDiffusion.CurrentMatching.DDPM.PhysicalMirror
import SqrtDiffusion.CurrentMatching.DDPM.ReversedClockFormula

/-! Literal causal DDPM Brownian integration-by-parts formula on every finite
interval strictly before terminal variance. It holds for every continuous input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι] {a b : ℝ}

theorem ddpmBrownianPath_formula (hab : a≤b) (w : VectorPath 0 (ddpmClock a b) ι) (u : Icc a b) :
    ddpmBrownianPath hab w u=(Real.sqrt 2)⁻¹ •
      (Real.exp (u:ℝ) • physicalSignal hab w u-Real.exp a • w ⟨0,le_rfl,ddpmClock_nonneg hab⟩-
        ∫ v in a..(u:ℝ),Real.exp v • physicalSignal hab w v) := by
  let hh:=sub_nonneg.mpr hab
  let hk:=correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh
  let scaled:=scalingPath (ddpmScaling_pos b) hk (endpointCast (ddpmClock_final_factor a b) w)
  let M:=clockMirror hh scaled
  let t:=translationNode hab u
  have hMirror (r : Icc (0:ℝ) (b-a)) : M r=(Real.sqrt (ddpmScaling b))⁻¹ • physicalSignal hab w (a+r):=
    physical_clockMirror hab w r
  have ht : a+(t:ℝ)=(u:ℝ) := by dsimp [t,translationNode]; ring
  have hM0 : scaled ⟨0,le_rfl,hk⟩=(Real.sqrt (ddpmScaling b))⁻¹ • w ⟨0,le_rfl,ddpmClock_nonneg hab⟩ := by
    have H:=hMirror ⟨0,le_rfl,hh⟩
    rw [show M ⟨0,le_rfl,hh⟩=scaled ⟨0,le_rfl,hk⟩ from clockMirror_zero hh scaled] at H
    simpa only [Subtype.coe_mk,add_zero,physicalSignal_initial] using H
  have hIntegral : (∫ r in (0:ℝ)..(t:ℝ),Real.exp (r-(b-a)) • forcingExtension hh M r)=
      (Real.sqrt 2)⁻¹ • ∫ v in a..(u:ℝ),Real.exp v • physicalSignal hab w v := by
    calc
      _ = ∫ r in (0:ℝ)..(t:ℝ),(Real.sqrt 2)⁻¹ • (Real.exp (a+r) • physicalSignal hab w (a+r)) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le t.property.1] at hr
        have hr' : r∈Icc (0:ℝ) (b-a):=⟨hr.1,hr.2.trans t.property.2⟩
        change Real.exp (r-(b-a)) • forcingExtension hh M r=
          (Real.sqrt 2)⁻¹ • (Real.exp (a+r) • physicalSignal hab w (a+r))
        rw [forcingExtension_of_mem hh M hr',hMirror ⟨r,hr'⟩,smul_smul,physical_weight_scaling,smul_smul]
      _ = (Real.sqrt 2)⁻¹ • ∫ r in (0:ℝ)..(t:ℝ),Real.exp (a+r) • physicalSignal hab w (a+r) :=
        intervalIntegral.integral_smul _ _
      _ = _ := by
        have Hshift:=intervalIntegral.integral_comp_add_left
          (fun v => Real.exp v • physicalSignal hab w v) (a:=0) (b:=(t:ℝ)) a
        simp only [add_zero,ht] at Hshift
        exact congrArg (fun z : EuclideanSpace ℝ ι => (Real.sqrt 2)⁻¹ • z) Hshift
  have H:=reversedClock_formula hh scaled t
  rw [hMirror t,ht,hM0,hIntegral] at H
  have h0 : Real.exp (-(b-a))*(Real.sqrt (ddpmScaling b))⁻¹=(Real.sqrt 2)⁻¹*Real.exp a := by
    simpa only [zero_sub,add_zero] using physical_weight_scaling a b 0
  change _=_
  calc
    _ = Real.exp (t-(b-a)) • ((Real.sqrt (ddpmScaling b))⁻¹ • physicalSignal hab w u)-
        Real.exp (-(b-a)) • ((Real.sqrt (ddpmScaling b))⁻¹ • w ⟨0,le_rfl,ddpmClock_nonneg hab⟩)-
          (Real.sqrt 2)⁻¹ • ∫ v in a..(u:ℝ),Real.exp v • physicalSignal hab w v := by
      exact H
    _ = _ := by
      rw [smul_smul,physical_weight_scaling,ht,smul_smul,h0]
      module

end SqrtDiffusion.CurrentMatching.DDPM
