import SqrtDiffusion.November.CorrectedDriverPrefix
import SqrtDiffusion.November.RebuiltReverseIdentities

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The full-noise occupation tail on the physical reverse trajectory, with
the explicit audited cutoff and no supplied channel, Itô or Fisher identity. -/
theorem full_noise_occupation_tail (π₀ : Measure E) [IsProbabilityMeasure π₀] {D a b δ d q : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hab : a<b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 2≤q) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let Z := fun r p => forcingExtension hab.le (reverseSolutionPath π₀ hD hm zero_le_one hab.le p) r
    P.real {p | 2560000000000*(sqrt ((b-a)*(q+(b-a))*d)+(b-a)*sqrt q+q^2)≤
      ∫ r in a..b,sqrt (covarianceEnergy π₀ r (Z r p))}≤exp (-q) := by
  apply rebuilt_occupation_of_identities π₀ hD hm zero_le_one le_rfl hab hδ endTime hd hq
  · intro r hr
    have eq : (fun w => forcingExtension hab.le (reverseSolutionPath π₀ hD hm zero_le_one hab.le w) r)=
        fun w => reverseSolutionPath π₀ hD hm zero_le_one hab.le w ⟨r,hr⟩ := funext fun _ => forcingExtension_of_mem _ _ hr
    dsimp only
    rw [eq]
    exact physical_channel_marginal π₀ hD hm zero_lt_one hab.le ⟨r,hr⟩
  · intro t ht
    have sc := rebuilt_frozen_side_conditions π₀ hab hδ endTime hd hq ht
    exact full_noise_prefix π₀ hD hm hab.le hδ endTime hd (by linarith) sc.2.1.le
      (by linarith only [sc.1]) t ht

end SqrtDiffusion.November.CorrectedDriver
