import SqrtDiffusion.CurrentUpper.ParametrixScalar
import SqrtDiffusion.Simulation.PhysicalTimeRenyi

/-! Sharp relative squared error for the actual physical one-coin output,
before the density and weak-solution identification at a source block. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open scoped ENNReal RealInnerProductSpace

/-- The exact source TV constant is retained by using the pre-rounding
geometric tail and centering the same conditional clipping error. -/
theorem parametrix_density_error_sharp (d n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) {beta eta alpha H : ℝ}
    (hb : 0≤beta) (hfb : ∀ u z,‖f u z‖≤beta) (heta : 0<eta) (halpha : 0≤alpha) (hH : 0<H)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (hsmall : momentFactor eta H beta (2*((n:ℝ)+1))≤1/5) (hs : 2*beta^2*H/eta≤1/128)
    (r : ℝ → E d → ℝ) (hr : Measurable (Function.uncurry r))
    (hri : ∀ t∈Ioc (0:ℝ) H,Integrable (r t) volume)
    (hrb : ∀ t∈Ioc (0:ℝ) H,(∫ z,|r t z|)≤1)
    (heq : ∀ t∈Ioc (0:ℝ) H,∀ᵐ y ∂volume,r t y=referenceDensity d eta alpha gamma 0 t (gamma 0) y+
      physicalForwardOperator d eta alpha gamma f r 0 t y) :
    let G := referenceLaw d eta alpha gamma 0 H (gamma 0)
    let F := fun y => r H y/referenceDensity d eta alpha gamma 0 H (gamma 0) y
    let K := realOutputDensity d n f eta alpha H gamma
    Integrable (fun y => (F y-K y)^2) G ∧
      (∫ y,(F y-K y)^2 ∂G)≤(1/4:ℝ)*(1/4:ℝ)^n := by
  intro G F K
  let q := referenceDensity d eta alpha gamma 0 H (gamma 0)
  let seriesPart := physicalForwardPartial d eta alpha gamma f n H
  let T := fun y => (r H y-seriesPart y)/q y
  let C := conditionalSeedClippingError d n f eta alpha H gamma
  let centered := fun y => C y-∫ z,C z ∂G
  have ht : H∈Ioc (0:ℝ) H := ⟨hH,le_rfl⟩
  have hq0 := physicalForwardRatio_nonneg eta H hb
  have hq8 := physicalForwardRatio_le_eighth heta hH.le hb hs
  have htail := physicalForwardTarget_relative_tail d heta halpha hb gamma f hg hf hfb r hr hri hrb heq
    (by linarith only [hq8] : physicalForwardRatio eta H beta<1) ht n
  have hnorm : eLpNorm T 2 G≤ENNReal.ofReal ((1/7:ℝ)*(1/2:ℝ)^n) :=
    htail.trans (ENNReal.ofReal_le_ofReal (geometric_remainder_le_one_seventh hq0 hq8 n))
  have hTsq := integral_sq_le_of_relative_norm_two_le G T ((1/7:ℝ)*(1/2:ℝ)^n) (by positivity) hnorm
  rw [parametrix_tail_square] at hTsq
  have hT : MemLp T 2 G := hnorm.trans_lt ENNReal.ofReal_lt_top
  have hm := seedStatistic_integral_eq_one d n f hf beta hb hfb heta halpha H hH.le gamma hg
  have hcenter := realOutputDensity_centered d n f hf eta alpha H heta halpha hH.le gamma hg hm.1 hm.2
  have hp : 2≤2*((n:ℝ)+1) := by have hn : 0≤(n:ℝ) := Nat.cast_nonneg n; linarith only [hn]
  have hclip := conditionalSeedClippingError_centered_sq_le d n f hf beta (2*((n:ℝ)+1)) hb hp hfb
    heta halpha H ⟨hH.le,le_rfl⟩ gamma hg hsmall
  rw [parametrix_clipping_power] at hclip
  have hEi : Integrable centered G := hcenter.1.sub (integrable_const _)
  have hE : MemLp centered 2 G := (memLp_two_iff_integrable_sq hEi.aestronglyMeasurable).2 hclip.1
  have hseriesPart := conditionalSeedStatistic_eq_partial_ratio d n f hf beta hb hfb heta halpha H ht gamma hg
  have he : (fun y => F y-K y)=ᵐ[G] (fun y => T y-centered y) := by
    filter_upwards [hcenter.2,hseriesPart] with y hcy hpy
    change K y=conditionalSeedStatistic d n f eta alpha H gamma y+C y-∫ z,C z ∂G at hcy
    change conditionalSeedStatistic d n f eta alpha H gamma y=seriesPart y/q y at hpy
    rw [hcy,hpy]
    dsimp only [F,T,centered,q]
    rw [sub_div]
    ring
  have herror := (hT.sub hE).integrable_sq
  have he2 : (fun y => (F y-K y)^2)=ᵐ[G] (fun y => (T y-centered y)^2) :=
    he.fun_comp (fun z => z^2)
  refine ⟨herror.congr he2.symm,?_⟩
  rw [integral_congr_ae he2]
  calc
    _≤∫ y,2*(T y)^2+2*(centered y)^2 ∂G :=
      integral_mono herror ((hTsq.1.const_mul 2).add (hclip.1.const_mul 2))
        (fun y => by
          change (T y-centered y)^2≤2*(T y)^2+2*(centered y)^2
          nlinarith only [sq_nonneg (T y+centered y)])
    _=2*(∫ y,(T y)^2 ∂G)+2*(∫ y,(centered y)^2 ∂G) := by
      rw [integral_add (hTsq.1.const_mul 2) (hclip.1.const_mul 2),integral_const_mul,integral_const_mul]
    _≤(1/4:ℝ)*(1/4:ℝ)^n := by nlinarith only [hTsq.2,hclip.2,pow_nonneg (by norm_num : (0:ℝ)≤1/4) n]

end SqrtDiffusion.CurrentUpper
