import SqrtDiffusion.CurrentMatching.ExactPosteriorFour
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A four-draw pointwise decoding floor averages to the original posterior
conditional risk, with the exceptional-separation probability explicit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactPosteriorPair
variable {H U : Type*} [MeasurableSpace H] [MeasurableSpace U] [Nonempty U] [StandardBorelSpace U]

theorem posterior_four_average_lower (ρ : Measure H) [IsProbabilityMeasure ρ]
    (κ : Kernel H U) [IsMarkovKernel κ] (D : Set (U × U)) (hD : MeasurableSet D)
    (g : H × U → ℝ) (hg : Measurable g) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    {a ζ : ℝ} (ha : 0 ≤ a) (hζ : 0 ≤ ζ)
    (hbad : (ρ.compProd (powerKernel κ 4)) (badFour (H:=H) D) ≤ ENNReal.ofReal ζ)
    (hsep : ∀ᵐ p ∂ρ.compProd (powerKernel κ 4), p∉badFour D → a ≤ (∑ i : Fin 4, g (p.1,p.2 i))/4) :
    a*(1-ζ) ≤ ∫ p, g p ∂ρ.compProd κ := by
  let μ := ρ.compProd (powerKernel κ 4)
  let B := badFour (H:=H) D
  have hB : MeasurableSet B := measurable_badFour D hD
  have hgInt : Integrable g (ρ.compProd κ) := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (hg0 p)]; exact hg1 p)
  have hiInt (i : Fin 4) : Integrable (fun p : H × (Fin 4 → U) => g (p.1,p.2 i)) μ :=
    Integrable.of_bound (hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (hg0 _)]; exact hg1 _)
  have hmap (i : Fin 4) : μ.map (Prod.map id (fun u : Fin 4 → U => u i)) = ρ.compProd κ := by
    rw [← Measure.compProd_map (measurable_pi_apply i),powerKernel_eval]
  have hi (i : Fin 4) : (∫ p : H × (Fin 4 → U), g (p.1,p.2 i) ∂μ) = ∫ p, g p ∂ρ.compProd κ := by
    rw [← hmap i,integral_map (measurable_id.prodMap (measurable_pi_apply i)).aemeasurable hg.aestronglyMeasurable]
    rfl
  have havg : (∫ p : H × (Fin 4 → U), (∑ i : Fin 4, g (p.1,p.2 i))/4 ∂μ) =
      ∫ p, g p ∂ρ.compProd κ := by
    rw [integral_div,integral_finsetSum _ (fun i _ => hiInt i)]
    simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have hpoint : ∀ᵐ p ∂μ, Bᶜ.indicator (fun _ => a) p ≤ (∑ i : Fin 4, g (p.1,p.2 i))/4 := by
    filter_upwards [hsep] with p hp
    by_cases hb : p∈B
    · rw [Set.indicator_of_notMem (show p∉Bᶜ from fun h => h hb)]
      exact div_nonneg (Finset.sum_nonneg (fun i _ => hg0 _)) (by norm_num)
    · rw [Set.indicator_of_mem hb]
      exact hp hb
  have hmono := integral_mono_ae ((integrable_const a).indicator hB.compl)
    ((integrable_finsetSum _ (fun i _ => hiInt i)).div_const 4) hpoint
  rw [integral_indicator hB.compl,setIntegral_const,smul_eq_mul,havg] at hmono
  have hmB : μ.real B ≤ ζ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    simpa only [ENNReal.toReal_ofReal hζ, Measure.real, μ, B] using hh
  have hcompl : μ.real Bᶜ = 1-μ.real B := by
    rw [measureReal_compl hB,probReal_univ]
  rw [hcompl] at hmono
  nlinarith

end SqrtDiffusion.CurrentMatching.ExactPosteriorPair
