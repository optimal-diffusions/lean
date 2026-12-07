import SqrtDiffusion.November.PrefixPhysicalProduct
import SqrtDiffusion.November.PrefixTransformMean

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem reverse_occupation_weight_data (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (rate q : ℝ) :
    let Z := reverseHistoryValue π₀ hD hm hη hab (id : E → E)
    let F := fun (u : Icc a b) p ↦ sqrt (covarianceEnergy π₀ u (Z u p))
    let W := fun u p ↦ exp (min (rate*progressiveOccupation F u p) (2*q))
    IsProgressive (brownianHistoryFiltration hab) W ∧ ∀ t ω, ‖W t ω‖≤exp (2*q) := by
  intro Z F W
  let ℱ := brownianHistoryFiltration (H := E) (ι := ι) hab
  have hZ := isProgressive_reverseHistoryValue π₀ hD hm hη hab (id : E → E) measurable_id
  have hF : IsProgressive ℱ F := by
    intro t
    let _ : MeasurableSpace (E × VectorPath a b ι) := ℱ t
    have m : Measurable (fun p : Iic t × (E × VectorPath a b ι) ↦ ((p.1.val : ℝ),Z p.1 p.2)) :=
      ((measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst).prodMk (hZ t)
    exact Measurable.comp (g := fun p : ℝ × E ↦ sqrt (covarianceEnergy π₀ p.1 p.2))
      (f := fun p : Iic t × (E × VectorPath a b ι) ↦ ((p.1.val : ℝ),Z p.1 p.2))
      (occupation_continuous_F π₀ (memLp_prior_of_nn_moment π₀ hm)).measurable m
  refine ⟨fun t ↦ ((measurable_const.mul ((isProgressive_occupation ℱ F hF) t)).min measurable_const).exp,?_⟩
  intro t ω
  exact (Real.norm_of_nonneg (exp_pos _).le).le.trans (exp_le_exp.mpr (min_le_right _ _))

/-- The weighted balance with the ordinary pathwise drift integral inside
expectation. Absolute integrability of that random integral follows from
the endpoint moments and mean-zero compensated transform. -/
theorem reverse_occupation_expected_path_integral (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b) (marg : ChannelMarginal π₀ hD hm hη hab)
    (ε s : ℝ) (hs : 0<s) (hs1 : s≤1) (hε : ε≠0) (hprec : s^2=1-ε) (rate q : ℝ) (hr : 0≤rate) (t : Icc a b) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := reverseHistoryValue π₀ hD hm hη hab (id : E → E)
    let F := fun (u : Icc a b) p ↦ sqrt (covarianceEnergy π₀ u (Z u p))
    let W := fun u p ↦ exp (min (rate*progressiveOccupation F u p) (2*q))
    let w := prefixOccupationSpeed F rate q
    let z := reverseHistoryExtendedValue π₀ hD hm hη hab (id : E → E)
    let v := fun u ω ↦ occupationPotential π₀ ε s u (z u ω)
    let B := fun u ω ↦ intervalZero W u ω*occupationGenerator π₀ η ε s (u,z u ω)+intervalZero w u ω*v u ω
    let L := fun ω ↦ ∫ u in a..t.val, B u ω
    Integrable (fun ω ↦ W t ω*v t ω) P ∧ Integrable (fun ω ↦ exp (min 0 (2*q))*v a ω) P ∧ Integrable L P ∧
      (∫ ω, W t ω*v t ω ∂P)-(∫ ω, exp (min 0 (2*q))*v a ω ∂P)=∫ ω, L ω ∂P := by
  intro P Z F W w z v B L
  let V := fun p : ℝ × E ↦ occupationPotential π₀ ε s p.1 p.2
  let M := reverseDynkinProcess π₀ hD hm hη hab (id : E → E) V (occupationGenerator π₀ η ε s)
  let R := fun ω ↦ W t ω*M t ω-∫ u in a..t.val, intervalZero w u ω*intervalZero M u ω
  let x := fun ω ↦ W t ω*v t ω
  let y := fun ω ↦ exp (min 0 (2*q))*v a ω
  let i : Icc a b := ⟨a,le_rfl,hab⟩
  have mom := reverse_occupation_value_moments π₀ hD hm hη hab marg ε s hs hs1 rate q
  have mv (k : Icc a b) : MemLp (v k.val) 2 P := mom.1 k
  have hw := reverse_occupation_weight_data π₀ hD hm hη hab rate q
  have aw : AEStronglyMeasurable (W t) P := ((hw.1.adapted t).mono ((brownianHistoryFiltration hab).le t) le_rfl).aestronglyMeasurable
  have lw : MemLp (W t) 2 P := MemLp.of_bound aw _ (ae_of_all _ (hw.2 t))
  have ix : Integrable x P := ((lw.mul (mv t) : MemLp _ 1 P)).integrable le_rfl
  have iy : Integrable y P := ((mv i).integrable (by norm_num)).const_mul _
  obtain ⟨ir,zero⟩ := reverse_occupation_transform_mean_zero π₀ hD hm hη hab marg ε s hs hε hprec rate q hr t
  have e ω : x ω-y ω=L ω+R ω := reverse_occupation_prefix_product π₀ hD hm hη hab ε s rate q hr t ω
  have rep : L=fun ω ↦ (x ω-y ω)-R ω := funext fun ω ↦ (eq_sub_iff_add_eq.mpr (e ω).symm)
  have il : Integrable L P := rep ▸ (ix.sub iy).sub ir
  refine ⟨ix,iy,il,?_⟩
  change (∫ ω, x ω ∂P)-(∫ ω, y ω ∂P)=∫ ω, L ω ∂P
  rw [←integral_sub ix iy,integral_congr_ae (ae_of_all P e),integral_add (f := L) (g := R) il ir,show (∫ ω, R ω ∂P)=0 from zero,add_zero]

end SqrtDiffusion.November.SamePathPrefix
