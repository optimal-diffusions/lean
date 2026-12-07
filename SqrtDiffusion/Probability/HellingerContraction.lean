import SqrtDiffusion.Probability.HellingerSingular
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Hellinger contraction under measurable maps and Markov kernels

The finite-measure affinity helper reuses Mathlib conditional Jensen for
negative square root. For non-dominated laws, the AC part is mapped first and
the mapped singular part is then added; no singular mass is discarded.
Same-kernel compProd invariance uses the general Mathlib RN identity.
The probability distance conclusions have no AC or countability assumptions.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Probability
variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

/-- Jensen's inequality for the square-root RN affinity in the dominated case. -/
theorem integral_sqrtDensity_le_map_of_ac (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hQP : Q ≪ P)
    (g : Ω → β) (hg : Measurable g) :
    (∫ x, sqrtDensity Q P x ∂P) ≤
      ∫ y, sqrtDensity (Q.map g) (P.map g) y ∂(P.map g) := by
  have hf : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ - Real.sqrt t) :=
    Real.strictConcaveOn_sqrt.concaveOn.neg
  have hi : Integrable (fun x ↦ - Real.sqrt (Q.rnDeriv P x).toReal) P :=
    ((memLp_sqrtDensity Q P).integrable one_le_two).neg
  have hm : Integrable (sqrtDensity (Q.map g) (P.map g)) (P.map g) :=
    (memLp_sqrtDensity (Q.map g) (P.map g)).integrable one_le_two
  have hj := hf.comp_rnDeriv_map_le hQP hg (by fun_prop) (by fun_prop) hi
  have hc : Integrable (fun x ↦ - Real.sqrt ((Q.map g).rnDeriv (P.map g) (g x)).toReal) P := by
    exact (hm.comp_measurable hg).neg
  have h := integral_mono_ae hc integrable_condExp hj
  rw [integral_condExp hg.comap_le] at h
  have heq : (∫ x, - Real.sqrt ((Q.map g).rnDeriv (P.map g) (g x)).toReal ∂P) =
      - ∫ y, sqrtDensity (Q.map g) (P.map g) y ∂(P.map g) := by
    rw [integral_neg, integral_map hg.aemeasurable
      (measurable_sqrtDensity (Q.map g) (P.map g)).aestronglyMeasurable]
    rfl
  rw [heq, integral_neg] at h
  exact neg_le_neg_iff.mp h

/-- Singular mass is retained: map the AC part, then add the mapped singular part. -/
theorem integral_sqrtDensity_le_map (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (g : Ω → β) (hg : Measurable g) :
    (∫ x, sqrtDensity Q P x ∂P) ≤
      ∫ y, sqrtDensity (Q.map g) (P.map g) y ∂(P.map g) := by
  let R := P.withDensity (Q.rnDeriv P)
  have hR : R ≪ P := withDensity_absolutelyContinuous _ _
  have hr : sqrtDensity R P =ᵐ[P] sqrtDensity Q P := by
    filter_upwards [Measure.rnDeriv_withDensity P (Q.measurable_rnDeriv P)] with x hx
    simp only [sqrtDensity, R, hx]
  have hdecomp : Q.map g = R.map g + (Q.singularPart P).map g := by
    calc
      Q.map g = (R + Q.singularPart P).map g :=
        congrArg (fun μ : Measure Ω ↦ μ.map g) (Q.rnDeriv_add_singularPart P).symm
      _ = _ := Measure.map_add _ _ hg
  have hmono : sqrtDensity (R.map g) (P.map g) ≤ᵐ[P.map g]
      sqrtDensity (Q.map g) (P.map g) := by
    filter_upwards [Measure.rnDeriv_add (R.map g) ((Q.singularPart P).map g) (P.map g),
      Measure.rnDeriv_ne_top (R.map g) (P.map g),
      Measure.rnDeriv_ne_top ((Q.singularPart P).map g) (P.map g)] with y hy hRtop hStop
    simp only [sqrtDensity, hdecomp]
    rw [hy]
    simp only [Pi.add_apply, ENNReal.toReal_add hRtop hStop]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  calc
    _ = ∫ x, sqrtDensity R P x ∂P := integral_congr_ae hr.symm
    _ ≤ ∫ y, sqrtDensity (R.map g) (P.map g) y ∂(P.map g) :=
      integral_sqrtDensity_le_map_of_ac P R hR g hg
    _ ≤ _ := integral_mono_ae
      ((memLp_sqrtDensity (R.map g) (P.map g)).integrable one_le_two)
      ((memLp_sqrtDensity (Q.map g) (P.map g)).integrable one_le_two) hmono

end SqrtDiffusion.Probability
namespace SqrtDiffusion
open Probability
variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

theorem squaredHellinger_map_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (g : Ω → β) (hg : Measurable g) :
    squaredHellinger (P.map g) (Q.map g) ≤ squaredHellinger P Q := by
  simp only [squaredHellinger_eq_two_sub_integral_sqrtDensity]
  linarith [integral_sqrtDensity_le_map P Q g hg]

theorem squaredHellinger_compProd_same (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel Ω β) [IsMarkovKernel K] :
    squaredHellinger (P ⊗ₘ K) (Q ⊗ₘ K) = squaredHellinger P Q := by
  simp only [squaredHellinger_eq_two_sub_integral_sqrtDensity]
  congr 2
  have heq : sqrtDensity (Q ⊗ₘ K) (P ⊗ₘ K) =ᵐ[P ⊗ₘ K]
      fun z ↦ sqrtDensity Q P z.1 := by
    filter_upwards [rnDeriv_measure_compProd_left Q P K] with z hz
    simp only [sqrtDensity, hz]
  calc
    _ = ∫ z, sqrtDensity Q P z.1 ∂(P ⊗ₘ K) := integral_congr_ae heq
    _ = ∫ x, sqrtDensity Q P x ∂P := by
      rw [Measure.integral_compProd]
      · simp
      · have hif : Integrable (sqrtDensity Q P) ((P ⊗ₘ K).map Prod.fst) := by
          change Integrable (sqrtDensity Q P) ((P ⊗ₘ K).fst)
          rw [Measure.fst_compProd]
          exact (memLp_sqrtDensity Q P).integrable one_le_two
        exact hif.comp_measurable measurable_fst

theorem squaredHellinger_comp_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel Ω β) [IsMarkovKernel K] :
    squaredHellinger (K ∘ₘ P) (K ∘ₘ Q) ≤ squaredHellinger P Q := by
  calc
    _ = squaredHellinger ((P ⊗ₘ K).map Prod.snd) ((Q ⊗ₘ K).map Prod.snd) := by
      have hP : (P ⊗ₘ K).map Prod.snd = K ∘ₘ P := Measure.snd_compProd P K
      have hQ : (Q ⊗ₘ K).map Prod.snd = K ∘ₘ Q := Measure.snd_compProd Q K
      simp only [hP, hQ]
    _ ≤ squaredHellinger (P ⊗ₘ K) (Q ⊗ₘ K) :=
      squaredHellinger_map_le _ _ Prod.snd measurable_snd
    _ = _ := squaredHellinger_compProd_same P Q K
end SqrtDiffusion
