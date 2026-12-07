import SqrtDiffusion.November.CorrectedDriverChannelLaw

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The actual weighted Itô prefix, at every allowed noise level, on the
physical process itself. The one-time channel marginal is proved here. -/
theorem weighted_prefix (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b δ d rate q : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (e1 : η≤1) (hab : a≤b) (hδ : 0<δ)
    (endTime : b≤-log δ/2) (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hq : 0≤q) (hr : 0≤rate) (t : ℝ) (ht : t∈Icc 0 (b-a)) :
    let f := rebuiltPhysicalFields π₀ hD hm ep.le hab (sqrt (1-1/64))
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    (∫ y,Function.uncurry (f.drift rate q) y ∂(volume.restrict (Ioc 0 t)).prod P)=
      (∫ w,f.weight rate q t w*f.potential t w ∂P)-(∫ w,f.weight rate q 0 w*f.potential 0 w ∂P) :=
  SamePathPrefix.physical_ito π₀ hD hm ep.le e1 hab (physical_channel_marginal π₀ hD hm ep hab)
    hδ endTime hd hq hr t ht

/-- At full noise, the Fisher coefficient vanishes and both physical prefix
identities hold with only the manuscript cover, schedule and moment conditions. -/
theorem full_noise_prefix (π₀ : Measure E) [IsProbabilityMeasure π₀] {D a b δ d rate q : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hab : a≤b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hq : 0≤q) (hr : 0≤rate) {cut : ℝ} (hc : 0≤cut) (t : ℝ) (ht : t∈Icc 0 (b-a)) :
    let f := rebuiltPhysicalFields π₀ hD hm (zero_le_one : (0:ℝ)≤1) hab (sqrt (1-1/64))
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    f.PrefixIdentities P 1 rate q cut t :=
  SamePathPrefix.endpoint_prefix_identities π₀ hD hm hab (physical_channel_marginal π₀ hD hm zero_lt_one hab)
    hδ endTime hd hq hr hc t ht

end SqrtDiffusion.November.CorrectedDriver
