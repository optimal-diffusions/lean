import DiffusionLower.CurrentManuscript.OccupationCanonicalLiteralMoment
import DiffusionLower.CurrentManuscript.OccupationLiteralTail

/-! The printed occupation threshold and exp(-2q) tail for the actual reverse diffusion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def occupationSourceTailConstant : ℝ := 3*sqrt 67108864/occupationSourceRateConstant

theorem occupation_source_tail_constant_pos : 0<occupationSourceTailConstant := by
  have hc := occupation_source_constant_bounds.2.1
  unfold occupationSourceTailConstant
  positivity

theorem occupation_canonical_literal_tail (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b δ D q : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0<η) (hη1 : η≤1) (hab : a<b) (hδ : 0<δ) (hEnd : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D)
    (hq : 2≤q) (hBalance : q^3≤(b-a)*D) :
    let P := (outputLaw μ a).prod (vectorPathLaw hab.le ι)
    let Z := fun u p => forcingExtension hab.le (reverseSolutionPath μ hD₀ hm hη.le hab.le p) u
    P.real {p | occupationSourceTailConstant*(sqrt ((b-a)*(q+(b-a))*(D+q))+q)≤
      ∫u in a..b,sqrt (covarianceEnergy μ u (Z u p))}≤exp (-2*q) := by
  intro P Z
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let f := rebuiltPhysicalFields μ hD₀ hm hη.le hab.le (sqrt (1-1/64))
  let S := fun p => ∫u in (0:ℝ)..(b-a),f.speed u p
  have hs : 0<sqrt (1-(1/64:ℝ)) := sqrt_pos.2 (by norm_num)
  have hp : (sqrt (1-(1/64:ℝ)))^2=1-1/64 := sq_sqrt (by norm_num)
  have dat := rebuilt_path_data μ hD₀ hm hη.le hη1 hab.le hs hp
  have mS : Measurable S := measurable_covariance_occupation f.speed dat.1 _
  have hD0 : 0≤D := (zero_le_one.trans (one_le_intrinsicDimension (Fintype.card ι) δ μ.support)).trans hD
  have hMoment := occupation_canonical_literal_moment μ hD₀ hm hη hη1 hab hδ hEnd hD hq hBalance
  have hTail := occupation_literal_tail_from_moment P S mS (sub_pos.2 hab) hD0 hq
    (by norm_num : (1:ℝ)≤67108864) occupation_source_constant_bounds.2.1 hMoment
  have hClock p : S p=(∫u in a..b,sqrt (covarianceEnergy μ u (Z u p))) := by
    let speed := fun u => sqrt (covarianceEnergy μ u (Z u p))
    change (∫u in (0:ℝ)..(b-a),speed (a+u))=∫u in a..b,speed u
    simpa only [add_zero,add_sub_cancel] using
      (intervalIntegral.integral_comp_add_left (a:=0) (b:=b-a) speed a)
  simp_rw [hClock] at hTail
  exact hTail

end DiffusionLower.CurrentManuscript
