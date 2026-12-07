import SqrtDiffusion.November.PrefixPotentialCutGradient
import SqrtDiffusion.November.ReverseDynkinIsometry
import SqrtDiffusion.November.PrefixPhysicalGradient

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 1000000

private theorem spatial_direction_bound (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) (ε s u : ℝ) (hs : 0<s) (hε : ε≠0) (prec : s^2=1-ε) (z v : E) :
    let V := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
    ‖fderiv ℝ V (u,z) (0,v)‖ ≤ ‖-posteriorSteinVector π₀ u z-(ε⁻¹-1) • noisierMeanOffset π₀ s u z‖*‖v‖ := by
  intro V
  have hV : ContDiff ℝ 2 V := (occupation_contDiff_potential π₀ h₂ ε s).of_le (by simp)
  rw [←(dynkin_slice_derivatives V hV u z v 0).1]
  change ‖(fderiv ℝ (occupationPotential π₀ ε s u) z) v‖ ≤ _
  rw [(occupationPotential_hasFDerivAt π₀ h₂ ε s u hs hε prec z).fderiv]
  exact abs_real_inner_le_norm (-posteriorSteinVector π₀ u z-(ε⁻¹-1) • noisierMeanOffset π₀ s u z) v


/-- Every compact cut has energy dominated by a common integrable function
on the actual reverse law under the cap’s separately specified channel marginals. -/
theorem reverse_occupation_cut_energy_bound (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b) (marg : ChannelMarginal π₀ hD hm hη hab)
    (ε s : ℝ) (hs : 0<s) (hε : ε≠0) (hprec : s^2=1-ε) :
    let φ := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let σ := (volume.restrict (Icc a b)).prod P
    let Z := reverseHistoryExtendedValue π₀ hD hm hη hab (id : E → E)
    ∃ F : ℝ × (E × VectorPath a b ι) → ℝ, Integrable F σ ∧ ∀ n, ∀ᵐ p ∂σ,
      dynkinEnergy η (dynkinCut φ n) (p.1,Z p.1 p.2) ≤ F p := by
  intro φ P σ Z
  let T := fun p : ℝ × (E × VectorPath a b ι) ↦ sqrt (2*η) •
    (-posteriorSteinVector π₀ p.1 (Z p.1 p.2)-(ε⁻¹-1) • noisierMeanOffset π₀ s p.1 (Z p.1 p.2))
  have ht : MemLp T 2 σ := (gradient_two π₀ hD hm hη hab ε s marg).const_smul (sqrt (2*η))
  have hf : ContDiff ℝ 2 φ := (occupation_contDiff_potential π₀ (memLp_prior_of_nn_moment π₀ hm) ε s).of_le (by simp)
  obtain ⟨K,hK,cut⟩ := dynkinCut_direction_bound (ι := ι)
  let r := sqrt (2*η)
  have hr : 0≤r := sqrt_nonneg _
  have hsq : r^2=2*η := sq_sqrt (by positivity)
  let L := fun p ↦ K*(r+‖T p‖)
  have ml : MemLp L 2 σ := ((memLp_const r).add ht.norm).const_mul K
  refine ⟨fun p ↦ (Fintype.card ι:ℝ)*(L p)^2,?_,?_⟩
  · simpa only [Real.norm_eq_abs,sq_abs] using ml.integrable_norm_pow'.const_mul (Fintype.card ι:ℝ)
  intro n
  filter_upwards with p
  let z := Z p.1 p.2
  let e := EuclideanSpace.basisFun ι ℝ
  have pair i : r*‖fderiv ℝ φ (p.1,z) (0,e i)‖ ≤ ‖T p‖ := by
    change r*‖fderiv ℝ φ (p.1,z) (0,e i)‖ ≤
      ‖r • (-posteriorSteinVector π₀ p.1 z-(ε⁻¹-1) • noisierMeanOffset π₀ s p.1 z)‖
    rw [norm_smul,Real.norm_of_nonneg hr]
    apply mul_le_mul_of_nonneg_left _ hr
    simpa only [e.norm_eq_one,mul_one] using
      spatial_direction_bound π₀ (memLp_prior_of_nn_moment π₀ hm) ε s p.1 hs hε hprec z (e i)
  have scale : dynkinCutScale n ≤ 1 := (inv_le_one₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have term i : 2*η*(fderiv ℝ (dynkinCut φ n) (p.1,z) (0,e i))^2 ≤ (L p)^2 := by
    have en : ‖((0:ℝ),e i)‖=1 := by simp [Prod.norm_def,e.norm_eq_one]
    have bnd := mul_le_mul_of_nonneg_left (cut φ hf n (p.1,z) (0,e i)) hr
    rw [en,mul_one] at bnd
    have w : r*‖fderiv ℝ (dynkinCut φ n) (p.1,z) (0,e i)‖ ≤ L p := by
      apply bnd.trans
      rw [mul_left_comm,mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left scale hr) (pair i)) hK
    have sw := pow_le_pow_left₀ (mul_nonneg hr (norm_nonneg _)) w 2
    simpa only [mul_pow,hsq,Real.norm_eq_abs,sq_abs] using sw
  unfold dynkinEnergy
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ ↦ term i)).trans_eq (by simp)

end SqrtDiffusion.November.SamePathPrefix
