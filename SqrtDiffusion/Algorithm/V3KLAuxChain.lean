import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Integrated chain rule for KL along Markov chains

`klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ ∫⁻ a, c a ∂μ` whenever `klDiv (κ a) (η a) ≤ c a` for `μ`-a.e. `a`,
and the resulting bound for compositions and for the laws of Markov chains built from
step kernels. The proof uses the `klFun` lintegral representation of KL, so no integrability
of log-likelihood ratios is needed.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL.Aux

section CompProd

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y]

/-- Integrated form of the conditional KL divergence: a pointwise a.e. bound on the kernel
divergences bounds the divergence of the composition products. -/
theorem klDiv_compProd_le_lintegral (μ : Measure X) [IsProbabilityMeasure μ]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (c : X → ℝ≥0∞) (hc : Measurable c) (h : ∀ᵐ a ∂μ, klDiv (κ a) (η a) ≤ c a) :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ ∫⁻ a, c a ∂μ := by
  by_cases hint : ∫⁻ a, c a ∂μ = ∞
  · simp [hint]
  have hlt : ∀ᵐ a ∂μ, c a < ∞ := ae_lt_top hc hint
  have hac : ∀ᵐ a ∂μ, κ a ≪ η a := by
    filter_upwards [h, hlt] with a ha hca
    exact (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top hca.ne ha)).1
  have hac2 : μ ⊗ₘ κ ≪ μ ⊗ₘ η := Measure.AbsolutelyContinuous.compProd_right hac
  have hmeas : Measurable fun p : X × Y =>
      ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) :=
    (measurable_klFun.comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal).ennreal_ofReal
  rw [klDiv_eq_lintegral_klFun_of_ac hac2]
  calc ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η)
      = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) := by
        refine lintegral_congr_ae ?_
        filter_upwards [rnDeriv_measure_compProd_right μ κ η] with p hp
        rw [hp]
    _ = ∫⁻ a, ∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η a y).toReal) ∂(η a) ∂μ :=
        Measure.lintegral_compProd hmeas
    _ ≤ ∫⁻ a, c a ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [h, hac] with a ha haca
        calc ∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η a y).toReal) ∂(η a)
            = ∫⁻ y, ENNReal.ofReal (klFun ((κ a).rnDeriv (η a) y).toReal) ∂(η a) := by
              refine lintegral_congr_ae ?_
              filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)]
                with y hy
              rw [hy]
          _ = klDiv (κ a) (η a) := (klDiv_eq_lintegral_klFun_of_ac haca).symm
          _ ≤ c a := ha

/-- KL bound for compositions of measures with Markov kernels. -/
theorem klDiv_comp_le (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (c : X → ℝ≥0∞) (hc : Measurable c) (h : ∀ᵐ a ∂μ, klDiv (κ a) (η a) ≤ c a) :
    klDiv (κ ∘ₘ μ) (η ∘ₘ ν) ≤ klDiv μ ν + ∫⁻ a, c a ∂μ := by
  rw [← Measure.snd_compProd μ κ, ← Measure.snd_compProd ν η, Measure.snd, Measure.snd]
  calc klDiv ((μ ⊗ₘ κ).map Prod.snd) ((ν ⊗ₘ η).map Prod.snd)
      ≤ klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := klDiv_map_le _ _ measurable_snd
    _ = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := klDiv_compProd_eq_add μ ν κ η
    _ ≤ klDiv μ ν + ∫⁻ a, c a ∂μ := by
        gcongr
        exact klDiv_compProd_le_lintegral μ κ η c hc h

end CompProd

section Chain

variable {S : Type*} [MeasurableSpace S]

/-- Law of a time-inhomogeneous Markov chain with initial law `μ` and step kernels `K n`. -/
noncomputable def chainLaw (μ : Measure S) (K : ℕ → Kernel S S) : ℕ → Measure S
  | 0 => μ
  | n + 1 => (K n) ∘ₘ chainLaw μ K n

@[simp]
theorem chainLaw_zero (μ : Measure S) (K : ℕ → Kernel S S) : chainLaw μ K 0 = μ := rfl

@[simp]
theorem chainLaw_succ (μ : Measure S) (K : ℕ → Kernel S S) (n : ℕ) :
    chainLaw μ K (n + 1) = (K n) ∘ₘ chainLaw μ K n := rfl

theorem isProbabilityMeasure_chainLaw (μ : Measure S) [IsProbabilityMeasure μ]
    (K : ℕ → Kernel S S) [∀ n, IsMarkovKernel (K n)] (n : ℕ) :
    IsProbabilityMeasure (chainLaw μ K n) := by
  induction n with
  | zero => simpa using ‹IsProbabilityMeasure μ›
  | succ n ih => rw [chainLaw_succ]; infer_instance

instance (μ : Measure S) [IsProbabilityMeasure μ] (K : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (K n)] (n : ℕ) : IsProbabilityMeasure (chainLaw μ K n) :=
  isProbabilityMeasure_chainLaw μ K n

/-- KL between the laws of two Markov chains is bounded by the initial divergence plus the
integrated per-step kernel divergences along the first chain. -/
theorem klDiv_chainLaw_le [StandardBorelSpace S] (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K L : ℕ → Kernel S S) [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (L n)]
    (c : ℕ → S → ℝ≥0∞) (hc : ∀ i, Measurable (c i))
    (h : ∀ i, ∀ᵐ a ∂(chainLaw μ K i), klDiv (K i a) (L i a) ≤ c i a) (n : ℕ) :
    klDiv (chainLaw μ K n) (chainLaw ν L n) ≤
      klDiv μ ν + ∑ i ∈ Finset.range n, ∫⁻ a, c i a ∂(chainLaw μ K i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [chainLaw_succ, chainLaw_succ, Finset.sum_range_succ, ← add_assoc]
    calc klDiv ((K n) ∘ₘ chainLaw μ K n) ((L n) ∘ₘ chainLaw ν L n)
        ≤ klDiv (chainLaw μ K n) (chainLaw ν L n) + ∫⁻ a, c n a ∂(chainLaw μ K n) :=
          klDiv_comp_le _ _ (K n) (L n) (c n) (hc n) (h n)
      _ ≤ _ := by gcongr

end Chain

end SqrtDiffusion.Algorithm.V3KL.Aux
