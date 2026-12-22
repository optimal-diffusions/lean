import SqrtDiffusion.CurrentUpper.ParametrixVariation

/-! The exact source L1 clipping error at line2761, with genuine conditional
integrability and the explicit half factor in 2^(-p-1). -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open scoped ENNReal

/-- Conditional clipping error in L1 under the actual Gaussian endpoint law.
All moment-factor smallness is derived from the original source budget. -/
theorem parametrix_conditional_clipping_L1 (d n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) {beta p eta alpha H t : ℝ}
    (hb : 0≤beta) (hp : 1≤p) (hfb : ∀ u z,‖f u z‖≤beta)
    (heta : 0<eta) (halpha : 0≤alpha) (ht : t∈Icc (0:ℝ) H)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (hbudget : beta^2*H/eta*p≤1/128) :
    let G:=referenceLaw d eta alpha gamma 0 t (gamma 0)
    let C:=conditionalSeedClippingError d n f eta alpha t gamma
    Integrable C G ∧ (∫ y,|C y| ∂G)≤(2:ℝ)^(-p-1) := by
  intro G C
  have hpo : 2≤2*p := by linarith only [hp]
  have hbudget' : beta^2*H/eta*(2*p)≤1/50 := by nlinarith only [hbudget]
  have hsmall := momentFactor_le_fifth_of_budget heta (ht.1.trans ht.2) hb hpo hbudget'
  have hclip := conditionalSeedClippingError_sq_integral_le d n f hf beta (2*p) hb hpo hfb
    heta halpha t ht gamma hg hsmall
  have hm := seedStatistic_integral_eq_one d n f hf beta hb hfb heta halpha t ht.1 gamma hg
  have hCi : Integrable C G := (realOutputDensity_centered d n f hf eta alpha t heta halpha ht.1 gamma hg hm.1 hm.2).1
  have hCS := probability_integral_abs_le_sqrt G C hCi.aestronglyMeasurable hclip.1
  have hsquare : ((2:ℝ)^(-p-1))^2=(2:ℝ)^(-(2*p)-2) := by
    rw [← Real.rpow_two,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  refine ⟨hCi,hCS.trans ?_⟩
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  rw [hsquare]
  exact hclip.2

end SqrtDiffusion.CurrentUpper
