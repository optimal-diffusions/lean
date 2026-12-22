import DiffusionLower.CurrentManuscript.OccupationHistoryMoments
import SqrtDiffusion.November.PhysicalTerminalMoment
import SqrtDiffusion.November.JointSpatialStein

/-! The manuscript weight is occupationWeight with numeric cap argument 3q/2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem occupation_source_weight_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    {s u δ D q rate t : ℝ} (hs : 0<s) (hprec : s^2=1-(1/64:ℝ)) (hδ : 0<δ)
    (hu : u≤-log δ/2) (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) (hq : 2≤q)
    (Z : Ω → E) (mZ : Measurable Z) (law : P.map Z=outputLaw μ u)
    (F : ℝ → Ω → ℝ) (mF : Measurable (Function.uncurry F))
    (ht : 0≤t) (hr : 0≤rate) (hF : ∀v∈Icc 0 t,∀ω,0≤F v ω) :
    let barD := 67108864*(D+q)
    let W := fun ω => occupationWeight (fun v => F v ω) rate (3*q/2) t
    let Y := fun ω => |occupationPotential μ (1/64) s u (Z ω)|+rebuiltTiltTheta μ s u (Z ω)+
      (operatorTrace (posteriorCovariance μ u (Z ω)))^2/barD
    Integrable (fun ω => W ω*Y ω) P ∧
      (∫ω,W ω*Y ω ∂P)≤exp 3*barD*(∫ω,W ω ∂P) := by
  have hA ω : 0≤rate*(∫v in (0:ℝ)..t,F v ω) := mul_nonneg hr
    (intervalIntegral.integral_nonneg ht (fun v hv => hF v hv ω))
  have hh := occupation_history_moment_bound P μ hs hprec hδ hu hD hq Z mZ law
    (fun ω => rate*(∫v in (0:ℝ)..t,F v ω))
    (measurable_const.mul (measurable_covariance_occupation F mF t)) hA
  simpa only [occupationWeight,show 2*(3*q/2)=3*q by ring] using hh

theorem occupation_source_clipped_line_derivative {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : F → ℝ) (rate q : ℝ) (x v : F) {D : ℝ}
    (hS : HasLineDerivAt ℝ S D x v) :
    lineDeriv ℝ (fun z => exp (min (rate*S z) (3*q))) x v=
      (if rate*S x<3*q then rate*exp (rate*S x) else 0)*D := by
  have hh := scaled_clipped_lineDeriv S rate (3*q/2) 1 x v hS
  simpa only [one_pow,one_mul,show 2*(3*q/2)=3*q by ring] using hh

end DiffusionLower.CurrentManuscript
