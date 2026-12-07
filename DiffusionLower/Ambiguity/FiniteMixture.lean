import DiffusionLower.Model.PointMass

/-!
# Finite physical Gaussian mixtures

The finite carrier need not consist of distinct atoms. Zero weights are allowed.
The density and score in this module are the actual definitions from
`DiffusionLower.Model.Basic`, not an alternative oracle model.

Reuse: the physical point-kernel derivative is supplied by `Model.PointMass`;
atomic integrability and integration use Mathlib's finite-sum measure API.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Ambiguity
noncomputable section

structure FiniteMixture (ι : Type*) [Fintype ι] (d : ℕ) where
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  atom : ι → Euc d

namespace FiniteMixture

variable {ι : Type*} [Fintype ι] {d : ℕ}
variable (P : FiniteMixture ι d)

def prior : Measure (Euc d) := ∑ i, ENNReal.ofReal (P.weight i) • Measure.dirac (P.atom i)

theorem integrable_prior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc d → F) : Integrable f P.prior := by
  classical
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem integral_prior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Euc d → F) : ∫ y, f y ∂P.prior = ∑ i, P.weight i • f (P.atom i) := by
  classical
  rw [prior, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (P.weight_nonneg _)]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

instance isProbabilityMeasure_prior : IsProbabilityMeasure P.prior := by
  classical
  constructor
  simp only [prior, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
    Set.mem_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.weight_nonneg i), P.weight_sum]
  simp

def density (t : ℝ) (x : Euc d) : ℝ :=
  ∑ i, P.weight i * gaussianKernel d t (x - P.atom i)

theorem smoothedDensity_eq (t : ℝ) (x : Euc d) :
    smoothedDensity P.prior t x = P.density t x := by
  rw [smoothedDensity, P.integral_prior]
  rfl

theorem density_pos {t : ℝ} (ht : 0 < t) (x : Euc d) : 0 < P.density t x := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, 0 < P.weight i := by
    by_contra h
    have hz : ∀ i, P.weight i = 0 := fun i =>
      le_antisymm (le_of_not_gt (fun hp => h ⟨i, hp⟩)) (P.weight_nonneg i)
    have := P.weight_sum
    simp [hz] at this
  exact Finset.sum_pos' (fun j _ => mul_nonneg (P.weight_nonneg j)
    (gaussianKernel_pos ht _).le) ⟨i, Finset.mem_univ i, mul_pos hi (gaussianKernel_pos ht _)⟩

def posteriorWeight (t : ℝ) (x : Euc d) (i : ι) : ℝ :=
  P.weight i * gaussianKernel d t (x - P.atom i) / P.density t x

theorem posteriorWeight_nonneg {t : ℝ} (ht : 0 < t) (x : Euc d) (i : ι) :
    0 ≤ P.posteriorWeight t x i :=
  div_nonneg (mul_nonneg (P.weight_nonneg i) (gaussianKernel_pos ht _).le)
    (P.density_pos ht x).le

theorem posteriorWeight_sum {t : ℝ} (ht : 0 < t) (x : Euc d) :
    ∑ i, P.posteriorWeight t x i = 1 := by
  simp only [posteriorWeight, ← Finset.sum_div]
  exact div_self (P.density_pos ht x).ne'

def posteriorMean (t : ℝ) (x : Euc d) : Euc d :=
  ∑ i, P.posteriorWeight t x i • P.atom i

theorem hasFDerivAt_density {t : ℝ} (ht : 0 < t) (x : Euc d) :
    HasFDerivAt (P.density t)
      ((toDual ℝ (Euc d)) (∑ i, (P.weight i * gaussianKernel d t (x - P.atom i)) •
        (t⁻¹ • (P.atom i - x)))) x := by
  classical
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hasFDerivAt_smoothedDensity_dirac ht (P.atom i) x).const_mul (P.weight i))
  simp only [smoothedDensity_dirac] at h
  convert h using 1
  · rfl
  · simp only [map_sum, map_smul, mul_smul]

theorem exactScore_eq {t : ℝ} (ht : 0 < t) (x : Euc d) :
    exactScore P.prior t x = t⁻¹ • (P.posteriorMean t x - x) := by
  classical
  have hgrad : gradient (P.density t) x =
      ∑ i, (P.weight i * gaussianKernel d t (x - P.atom i)) •
        (t⁻¹ • (P.atom i - x)) := HasGradientAt.gradient (P.hasFDerivAt_density ht x)
  have hfun : smoothedDensity P.prior t = P.density t := funext (P.smoothedDensity_eq t)
  rw [exactScore, hfun, hgrad, Finset.smul_sum]
  calc
    _ = t⁻¹ • ∑ i, P.posteriorWeight t x i • (P.atom i - x) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [posteriorWeight, smul_smul, div_eq_inv_mul]
      congr 1
      ring
    _ = t⁻¹ • (P.posteriorMean t x - x) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        P.posteriorWeight_sum ht x, one_smul, posteriorMean]

theorem measurable_density : Measurable (fun q : Query d => P.density q.1 q.2) := by
  unfold density gaussianKernel
  fun_prop

theorem measurable_posteriorWeight (i : ι) :
    Measurable (fun q : Query d => P.posteriorWeight q.1 q.2 i) := by
  unfold posteriorWeight gaussianKernel
  exact (measurable_const.mul (by fun_prop)).div P.measurable_density

theorem measurable_posteriorMean :
    Measurable (fun q : Query d => P.posteriorMean q.1 q.2) := by
  classical
  exact Finset.measurable_sum _ (fun i _ => (P.measurable_posteriorWeight i).smul measurable_const)

/-- The globally measurable extension of the actual positive-time mixture score. -/
def scoreField : Field d := fun t x =>
  if 0 < t then t⁻¹ • (P.posteriorMean t x - x) else 0

theorem scoreField_eq_exactScore {t : ℝ} (ht : 0 < t) (x : Euc d) :
    P.scoreField t x = exactScore P.prior t x := by
  rw [scoreField, ite_eq_left ht, P.exactScore_eq ht x]

theorem measurable_scoreField : Measurable (P.scoreField.onQueries) := by
  unfold scoreField Field.onQueries
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_fst.inv.smul (P.measurable_posteriorMean.sub measurable_snd)) measurable_const

end FiniteMixture
end
end DiffusionLower.Ambiguity
