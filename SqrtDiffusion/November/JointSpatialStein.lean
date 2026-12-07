import SqrtDiffusion.November.SpatialSteinCutoff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Set Real
open scoped Topology NNReal
noncomputable section
namespace SqrtDiffusion.November

/-- The total line derivative uses the zero slope at an attained cap. This
also handles level sets of positive measure and b=0. -/
theorem scaled_clipped_lineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E → ℝ) (rate q b : ℝ) (x v : E) {D : ℝ} (hS : HasLineDerivAt ℝ S D x v) :
    lineDeriv ℝ (fun z ↦ b^2*exp (min (rate*S z) (2*q))) x v =
      (if rate*S x < 2*q then b^2*rate*exp (rate*S x) else 0)*D := by
  change HasDerivAt (fun t : ℝ ↦ S (x+t • v)) D 0 at hS
  change deriv (fun t : ℝ ↦ b^2*exp (min (rate*S (x+t • v)) (2*q))) 0 = _
  by_cases h : rate*S x < 2*q
  · simp only [h,ite_true]
    have hlt : ∀ᶠ t : ℝ in 𝓝 0, rate*S (x+t • v) < 2*q :=
      (continuousAt_const.mul hS.continuousAt).eventually_lt continuousAt_const (by simpa using h)
    have eq : (fun t : ℝ ↦ b^2*exp (min (rate*S (x+t • v)) (2*q))) =ᶠ[𝓝 0]
        (fun t ↦ b^2*exp (rate*S (x+t • v))) := hlt.mono (fun t ht ↦ by simp only [min_eq_left ht.le])
    rw [eq.deriv_eq,((hS.const_mul rate).exp.const_mul (b^2)).deriv]
    simp; ring
  · simp only [h,ite_false,zero_mul]
    apply IsLocalMax.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro t
    simp only [zero_smul,add_zero,min_eq_right (le_of_not_gt h)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (min_le_right _ _)) (sq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Integrate spatial Stein first on almost every frozen slice and then
under its parameter law (which may include time). All L¹ hypotheses are
on scaled quantities. The derivative of the test itself is local. -/
theorem joint_spatial_stein (P : Measure Ω) [SFinite P] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (v : ι → E) (W : Ω → E → ℝ) (Z : Ω → ι → E → ℝ)
    (energy source cross : Ω × E → ℝ)
    (iE : Integrable energy (P.prod μ)) (iS : Integrable source (P.prod μ))
    (iX : Integrable cross (P.prod μ))
    (flux : ∀ i, Integrable (fun p : Ω × E ↦ W p.1 p.2*Z p.1 i p.2) (P.prod μ))
    (hW : ∀ᵐ ω ∂P, ∃ L, LipschitzWith L (W ω))
    (hZ : ∀ᵐ ω ∂P, ∀ i, ContDiff ℝ 1 (Z ω i))
    (hdiv : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ, energy (ω,x)-source (ω,x) =
      W ω x*∑ i, fderiv ℝ (Z ω i) x (v i))
    (hcross : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ, cross (ω,x) =
      ∑ i, lineDeriv ℝ (W ω) x (v i)*Z ω i x) :
    (∫ p, energy p ∂P.prod μ) = (∫ p, source p ∂P.prod μ)-(∫ p, cross p ∂P.prod μ) := by
  let bulk := fun p : Ω × E ↦ energy p-source p+cross p
  have ib : Integrable bulk (P.prod μ) := (iE.sub iS).add iX
  have iflux : ∀ᵐ ω ∂P, ∀ i, Integrable (fun x ↦ W ω x*Z ω i x) μ :=
    (ae_all_iff.mpr (fun i ↦ (flux i).prod_right_ae))
  have zero : ∀ᵐ ω ∂P, (∫ x, bulk (ω,x) ∂μ) = 0 := by
    filter_upwards [iflux,hW,hZ,hdiv,hcross,ib.prod_right_ae] with ω hf hw hz hd hx hi
    obtain ⟨L,hl⟩ := hw
    apply spatial_stein_divergence μ v (W ω) (Z ω) hl hz hf _ hi
    filter_upwards [hd,hx] with x hd' hx'
    dsimp only [bulk]
    rw [hd',hx',Finset.mul_sum,Finset.sum_add_distrib,add_comm]
  have allzero : (∫ p, bulk p ∂P.prod μ) = 0 := by
    rw [integral_prod _ ib,(integral_congr_ae zero : _ = ∫ _ : Ω, (0:ℝ) ∂P),integral_zero]
  change (∫ p, (energy p-source p)+cross p ∂P.prod μ) = 0 at allzero
  have isub : Integrable (fun p ↦ energy p - source p) (P.prod μ) := iE.sub iS
  rw [integral_add isub iX,integral_sub iE iS] at allzero
  linarith

end SqrtDiffusion.November
