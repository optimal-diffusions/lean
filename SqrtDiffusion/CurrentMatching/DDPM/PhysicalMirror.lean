import SqrtDiffusion.CurrentMatching.DDPM.PhysicalBrownian
import SqrtDiffusion.CurrentMatching.DDPM.MirrorClock

/-! Identify the reflected exponential clock with the literal DDPM clock. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι] {a b : ℝ}

theorem physical_mirror_node (hab : a≤b) (w : VectorPath 0 (ddpmClock a b) ι)
    (r : Icc (0:ℝ) (b-a)) :
    endpointCast (ddpmClock_final_factor a b) w
      (scalingNode (ddpmScaling_pos b) (correctorClock_nonneg (by norm_num : (0:ℝ)<1) (sub_nonneg.mpr hab))
        (clockMirrorNode (sub_nonneg.mpr hab) r))=physicalSignal hab w (a+r) := by
  let u : Icc a b:=⟨a+r,by constructor <;> linarith [r.property.1,r.property.2]⟩
  have hNode : (scalingNode (ddpmScaling_pos b)
      (correctorClock_nonneg (by norm_num : (0:ℝ)<1) (sub_nonneg.mpr hab))
      (clockMirrorNode (sub_nonneg.mpr hab) r) : ℝ)=ddpmClock a (a+r) := by
    change ddpmScaling b*(0+correctorClock 1 (b-a)-correctorClock 1
      (projIcc 0 (b-a) (sub_nonneg.mpr hab) (reversalNode (sub_nonneg.mpr hab) r)))=_
    rw [projIcc_of_mem _ (reversalNode (sub_nonneg.mpr hab) r).property]
    have H:=reflected_clock_identity a b (a+r)
    rw [show b-(a+(r:ℝ))=0+(b-a)-(r:ℝ) by ring] at H
    simpa only [zero_add,reversalNode] using H
  rw [endpointCast_apply]
  have hSignal:=physicalSignal_of_mem hab w u
  rw [hSignal]
  apply congrArg w
  exact Subtype.ext hNode

theorem physical_clockMirror (hab : a≤b) (w : VectorPath 0 (ddpmClock a b) ι)
    (r : Icc (0:ℝ) (b-a)) :
    clockMirror (sub_nonneg.mpr hab)
      (scalingPath (ddpmScaling_pos b) (correctorClock_nonneg (by norm_num : (0:ℝ)<1) (sub_nonneg.mpr hab))
        (endpointCast (ddpmClock_final_factor a b) w)) r=
      (Real.sqrt (ddpmScaling b))⁻¹ • physicalSignal hab w (a+r) := by
  change (Real.sqrt (ddpmScaling b))⁻¹ • endpointCast (ddpmClock_final_factor a b) w _=_
  rw [physical_mirror_node hab w r]

theorem physical_weight_scaling (a b r : ℝ) :
    Real.exp (r-(b-a))*(Real.sqrt (ddpmScaling b))⁻¹=(Real.sqrt 2)⁻¹*Real.exp (a+r) := by
  rw [inv_sqrt_ddpmScaling,div_eq_mul_inv]
  calc
    _ = (Real.sqrt 2)⁻¹*(Real.exp (r-(b-a))*Real.exp b) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

end SqrtDiffusion.CurrentMatching.DDPM
