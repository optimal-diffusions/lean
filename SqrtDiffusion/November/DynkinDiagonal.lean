import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace SqrtDiffusion.November

/-- Differentiation along the diagonal of a two-clock expectation. J r t uses
test time r and process time t; B r u is the frozen-test generator expectation. -/
theorem dynkin_diagonal_integral {a b : ℝ} (hab : a≤b) (J B : ℝ → ℝ → ℝ) (A : ℝ → ℝ)
    (cJ : Continuous (fun t ↦ J t t)) (cA : Continuous A) (cB : Continuous B.uncurry)
    (hpart : ∀ u ∈ Ioo a b, HasDerivAt (fun v ↦ J v u) (A u) u)
    (frozen : ∀ r, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, J r v-J r u=∫ w in u..v, B r w) :
    J b b - J a a = ∫ u in a..b, A u+B u u := by
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab cJ.continuousOn ?_
    ((cA.add (cB.comp (continuous_id.prodMk continuous_id))).intervalIntegrable _ _)
  intro u hu
  let K := fun v : ℝ ↦ ∫ y in (0:ℝ)..1, B v (u+(v-u)*y)
  have cK : Continuous K := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun v y ↦ B v (u+(v-u)*y)) (cB.comp (show Continuous (fun p : ℝ × ℝ ↦ (p.1,u+(p.1-u)*p.2)) by fun_prop)) 0 1
  have ku : K u = B u u := by simp [K]
  have lim : Tendsto K (𝓝[≠] u) (𝓝 (B u u)) := ku ▸ (cK.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h := (hpart u hu).tendsto_slope.add lim
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine h.congr' ?_
  have inI : ∀ᶠ v in 𝓝[≠] u, v ∈ Ioo a b := Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioo_mem_nhds hu.1 hu.2)
  filter_upwards [inI,self_mem_nhdsWithin] with v hv hne
  have diff := frozen v u ⟨hu.1.le,hu.2.le⟩ v ⟨hv.1.le,hv.2.le⟩
  have sub := intervalIntegral.smul_integral_comp_add_mul (B v) (a := (0:ℝ)) (b := 1) (v-u) u
  change (v-u)*K v = _ at sub
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel] at sub
  change v ≠ u at hne
  simp only [slope_def_field]
  field_simp [sub_ne_zero.mpr hne]
  linarith only [diff,sub]

end SqrtDiffusion.November
