import SqrtDiffusion.Diffusion.BrownianDyadicValues
import SqrtDiffusion.Diffusion.BrownianSeedIndices
import SqrtDiffusion.Diffusion.BrownianSeedMoments

/-! # Genuine integrability and fresh-coordinate covariance of the finite paths -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

theorem levelValue_memLp (n : ℕ) (t : ℝ) (p : ℝ≥0) :
    MemLp (fun ω => levelValue n ω t) p seedMeasure := by
  exact (memLp_finsetSum (Finset.univ : Finset (Fin (2^n))) (fun j _ =>
    (seed_eval_memLp (2^n+j.val) p).mul_const (levelTent n j.val t))).const_mul (amplitude n)

theorem partialValue_memLp (m : ℕ) (t : ℝ) (p : ℝ≥0) :
    MemLp (fun ω => partialValue m ω t) p seedMeasure := by
  exact ((seed_eval_memLp 0 p).const_mul t).add
    (memLp_finsetSum (Finset.range m) (fun n _ => levelValue_memLp n t p))

theorem dyadicValue_memLp (m r : ℕ) (p : ℝ≥0) :
    MemLp (fun ω => dyadicValue m ω r) p seedMeasure :=
  partialValue_memLp m (gridPoint m r) p

theorem levelValue_mean (n : ℕ) (t : ℝ) :
    (∫ ω, levelValue n ω t ∂seedMeasure) = 0 := by
  unfold levelValue
  rw [integral_const_mul,integral_finsetSum]
  · simp only [integral_mul_const,seed_mean,zero_mul,Finset.sum_const_zero,mul_zero]
  · intro j _
    exact ((seed_eval_memLp (2^n+j.val) 1).integrable (by norm_num)).mul_const _

theorem partialValue_mean (m : ℕ) (t : ℝ) :
    (∫ ω, partialValue m ω t ∂seedMeasure) = 0 := by
  unfold partialValue
  rw [integral_add,integral_const_mul,integral_finsetSum]
  · simp only [seed_mean,levelValue_mean,Finset.sum_const_zero,mul_zero,add_zero]
  · intro n _
    exact (levelValue_memLp n t 1).integrable (by norm_num)
  · exact ((seed_eval_memLp 0 1).integrable (by norm_num)).const_mul t
  · exact (memLp_finsetSum (Finset.range m)
      (fun n _ => levelValue_memLp n t 1)).integrable (by norm_num)

theorem levelValue_covariance_future {n m k : ℕ} (hnm : n < m) (hk : 2^m ≤ k)
    (t : ℝ) :
    cov[fun ω => levelValue n ω t,fun ω : Seed => ω k;seedMeasure] = 0 := by
  unfold levelValue
  rw [covariance_const_mul_left,covariance_fun_sum_left]
  · have hne (j : Fin (2^n)) : 2^n+j.val ≠ k := by
      have := seedIndex_lt_of_lt hnm j
      omega
    simp only [covariance_mul_const_left,seed_covariance,ite_eq_right (hne _),zero_mul,
      Finset.sum_const_zero,mul_zero]
  · intro j
    exact (seed_eval_memLp (2^n+j.val) 2).mul_const _
  · exact seed_eval_memLp k 2

theorem partialValue_covariance_future {m k : ℕ} (hk : 2^m ≤ k) (t : ℝ) :
    cov[fun ω => partialValue m ω t,fun ω : Seed => ω k;seedMeasure] = 0 := by
  have hk0 : 0 ≠ k := by
    have : 0 < (2:ℕ)^m := by positivity
    omega
  change cov[(fun ω : Seed => t*ω 0) +
    (fun ω : Seed => ∑ n ∈ Finset.range m, levelValue n ω t),
    fun ω : Seed => ω k;seedMeasure] = 0
  rw [covariance_add_left ((seed_eval_memLp 0 2).const_mul t)
    (memLp_finsetSum (Finset.range m) (fun n _ => levelValue_memLp n t 2))
    (seed_eval_memLp k 2)]
  rw [covariance_const_mul_left,seed_covariance,ite_eq_right hk0,mul_zero,zero_add,
    covariance_fun_sum_left']
  · apply Finset.sum_eq_zero
    intro n hn
    exact levelValue_covariance_future (Finset.mem_range.mp hn) hk t
  · intro n _
    exact levelValue_memLp n t 2
  · exact seed_eval_memLp k 2

theorem dyadicValue_covariance_future {m k : ℕ} (hk : 2^m ≤ k) (r : ℕ) :
    cov[fun ω => dyadicValue m ω r,fun ω : Seed => ω k;seedMeasure] = 0 :=
  partialValue_covariance_future hk (gridPoint m r)

end SqrtDiffusion.Diffusion.Brownian
