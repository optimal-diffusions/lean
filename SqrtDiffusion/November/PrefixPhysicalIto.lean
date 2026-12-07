import SqrtDiffusion.November.PrefixPhysicalRows
import SqrtDiffusion.November.PrefixExpectedPath
import SqrtDiffusion.November.PersistenceActualSamplerCap

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The forward field of the original sampler's prefix record. The supplied
channel evaluation law is exactly the separate marginal premise of the cap. -/
theorem physical_ito (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b δ d rate q : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (h1 : η≤1) (hab : a≤b) (marg : ChannelMarginal π₀ hD hm hη hab)
    (hδ : 0<δ) (endTime : b≤-log δ/2) (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hq : 0≤q) (hr : 0≤rate) (t : ℝ) (ht : t∈Icc 0 (b-a)) :
    let f := rebuiltPhysicalFields π₀ hD hm hη hab (sqrt (1-1/64))
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    (∫ y,Function.uncurry (f.drift rate q) y ∂(volume.restrict (Ioc 0 t)).prod P)=
    (∫ ω,f.weight rate q t ω*f.potential t ω ∂P)-(∫ ω,f.weight rate q 0 ω*f.potential 0 ω ∂P) := by
  intro f P
  let s := sqrt (1-1/64:ℝ)
  have hs : 0<s := sqrt_pos.mpr (by norm_num)
  have hs1 : s≤1 := (sqrt_le_iff.mpr ⟨zero_le_one,by norm_num⟩)
  have prec : s^2=1-1/64 := sq_sqrt (by norm_num)
  let j : Icc a b := ⟨a+t,by constructor <;> linarith only [ht.1,ht.2]⟩
  let x := reverseHistoryExtendedValue π₀ hD hm hη hab (id : E→E)
  let F := fun (i : Icc a b) p ↦ sqrt (covarianceEnergy π₀ i (reverseHistoryValue π₀ hD hm hη hab id i p))
  let W := fun i p ↦ exp (min (rate*progressiveOccupation F i p) (2*q))
  let w := prefixOccupationSpeed F rate q
  let v := fun r p ↦ occupationPotential π₀ (1/64) s r (x r p)
  let B := fun r p ↦ intervalZero W r p*occupationGenerator π₀ η (1/64) s (r,x r p)+intervalZero w r p*v r p
  have law := persistence_marginal_clock π₀ hD hm hη hab marg
  have ig := (rebuilt_prefix_integrability π₀ hD hm hη h1 hab hs prec hδ endTime hd hq hr ht law).2
  have expected := (reverse_occupation_expected_path_integral π₀ hD hm hη hab marg (1/64) s hs hs1 (by norm_num) prec rate q hr j).2.2.2
  change (∫ p,W j p*v j p ∂P)-(∫ p,exp (min 0 (2*q))*v a p ∂P)=
    ∫ p,(∫ r in a..j.val,B r p) ∂P at expected
  have rows := prefix_path_terms π₀ hD hm hη hab rate q t ht
  have left (p : E × VectorPath a b ι) : W j p*v j p = f.weight rate q t p*f.potential t p := (rows p).1
  have initial (p : E × VectorPath a b ι) : exp (min 0 (2*q))*v a p = f.weight rate q 0 p*f.potential 0 p := (rows p).2.1
  have integr (p : E × VectorPath a b ι) : (∫ r in a..j.val,B r p)=∫ r in 0..t,f.drift rate q r p := (rows p).2.2
  simp only [left,initial,integr,intervalIntegral.integral_of_le ht.1] at expected
  exact (integral_prod_symm _ ig).trans expected.symm

/-- At full noise the frozen terms with coefficient (1−η)² vanish,
so both fields now follow from the same evaluation-law premise. -/
theorem endpoint_prefix_identities (π₀ : Measure E) [IsProbabilityMeasure π₀] {D a b δ d rate q : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hab : a≤b) (marg : ChannelMarginal π₀ hD hm (zero_le_one : (0:ℝ)≤1) hab)
    (hδ : 0<δ) (endTime : b≤-log δ/2) (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hq : 0≤q) (hr : 0≤rate) {cut : ℝ} (hc : 0≤cut) (t : ℝ) (ht : t∈Icc 0 (b-a)) :
    let f := rebuiltPhysicalFields π₀ hD hm (zero_le_one : (0:ℝ)≤1) hab (sqrt (1-1/64))
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    f.PrefixIdentities P 1 rate q cut t := by
  intro f P
  constructor
  · exact physical_ito π₀ hD hm zero_le_one le_rfl hab marg hδ endTime hd hq hr t ht
  · have w : 0≤∫ p,f.weight rate q t p ∂P := integral_nonneg fun _ ↦ (exp_pos _).le
    simp only [sub_self,zero_pow (by decide : 2≠0),zero_mul,zero_div,zero_sub,neg_nonpos]
    positivity

end SqrtDiffusion.November.SamePathPrefix
