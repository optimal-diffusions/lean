import SqrtDiffusion.Diffusion.BrownianDyadicValues
import SqrtDiffusion.Diffusion.BrownianSeedIndices
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # The whole finite value tuple is a linear image of the genuine Gaussian seed prefix -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem seed_eval_hasGaussianLaw (n : ℕ) :
    HasGaussianLaw (fun ω : Seed => ω n) seedMeasure where
  aemeasurable := (measurable_pi_apply n).aemeasurable
  isGaussian_map := by rw [seed_eval_map]; infer_instance

theorem seedPrefix_hasGaussianLaw (N : ℕ) : HasGaussianLaw (seedPrefix N) seedMeasure := by
  exact iIndepFun.hasGaussianLaw (fun i : Fin N => seed_eval_hasGaussianLaw i.val)
    (seed_independent.precomp Fin.val_injective)

def partialEvaluator (m : ℕ) (t : ℝ) : (Fin (2^m) → ℝ) →L[ℝ] ℝ :=
  t • ContinuousLinearMap.proj ⟨0,by positivity⟩ +
    ∑ n : Fin m, amplitude n.val • ∑ j : Fin (2^n.val),
      levelTent n.val j.val t • ContinuousLinearMap.proj
        ⟨2^n.val+j.val,seedIndex_lt_of_lt n.isLt j⟩

theorem partialEvaluator_apply (m : ℕ) (t : ℝ) (ω : Seed) :
    partialEvaluator m t (seedPrefix (2^m) ω) = partialValue m ω t := by
  classical
  simp only [partialEvaluator,add_apply,smul_apply,
    sum_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,seedPrefix,
    partialValue,levelValue]
  rw [Fin.sum_univ_eq_sum_range (fun n => amplitude n *
    ∑ j : Fin (2^n), levelTent n j.val t * ω (2^n+j.val)) m]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem partialValues_hasGaussianLaw {ι : Type*} [Fintype ι]
    (m : ℕ) (t : ι → ℝ) :
    HasGaussianLaw (fun ω : Seed => fun i => partialValue m ω (t i)) seedMeasure := by
  let L : (Fin (2^m) → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi (fun i => partialEvaluator m (t i))
  have h := (seedPrefix_hasGaussianLaw (2^m)).map_fun L
  have he : (fun ω => L (seedPrefix (2^m) ω)) =
      (fun ω : Seed => fun i => partialValue m ω (t i)) := by
    funext ω i
    exact partialEvaluator_apply m (t i) ω
  rwa [he] at h

theorem dyadicValues_hasGaussianLaw (m : ℕ) :
    HasGaussianLaw (fun ω : Seed => fun r : Fin (2^m+1) => dyadicValue m ω r.val)
      seedMeasure :=
  partialValues_hasGaussianLaw m (fun r : Fin (2^m+1) => gridPoint m r.val)

end SqrtDiffusion.Diffusion.Brownian
