import SqrtDiffusion.Posterior.TwoPointDensity

/-! # Pointwise complex interpolation with arbitrary imaginary coefficients -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

def twoPointComparisonConstant (K : ℝ) : ℝ := K * Real.exp K + 3

theorem re_sum_eq_one_of_sum_eq_one (w : ι → ℂ) (hw : ∑ i, w i = 1) :
    ∑ i, (w i).re = 1 := by
  have h := congrArg Complex.re hw
  simpa using h

theorem nonempty_index_of_sum_eq_one (w : ι → ℂ) (hw : ∑ i, w i = 1) : Nonempty ι := by
  classical
  by_cases h : Nonempty ι
  · exact h
  · have : IsEmpty ι := ⟨fun i => h ⟨i⟩⟩
    simp at hw

theorem one_le_normCoefficientCap (w : ι → ℂ) (hw : ∑ i, w i = 1)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K) : 1 ≤ K := by
  have h := norm_sum_le Finset.univ w
  rw [hw, norm_one] at h
  exact h.trans hK

theorem complex_exp_sub_one_le_norm_exp_norm (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1

/-- A sum-gap argument avoids a maximum and introduces no sector premise. -/
theorem twoPoint_exp_sum_gap_bound (w : ι → ℂ) (ℓ : ι → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re) (hℓ : ∀ i, 0 ≤ ℓ i)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K) :
    ‖Complex.exp (∑ i, w i * (ℓ i : ℂ)) - 1‖ ≤
      twoPointComparisonConstant K * ∑ i, (Real.exp (ℓ i) - 1) := by
  classical
  let S := ∑ i, (Real.exp (ℓ i) - 1)
  let z := ∑ i, w i * (ℓ i : ℂ)
  have hα := re_sum_eq_one_of_sum_eq_one w hw
  have hKpos : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_normCoefficientCap w hw K hK)
  have he : ∀ i, 0 ≤ Real.exp (ℓ i) - 1 := fun i => by
    have h := Real.exp_monotone (hℓ i)
    simpa using h
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => he i)
  have hαle : ∀ i, (w i).re ≤ 1 := fun i => by
    rw [← hα]
    exact Finset.single_le_sum (fun j _ => hre j) (Finset.mem_univ i)
  have hℓS : ∀ i, ℓ i ≤ S := fun i =>
    (by linarith [Real.add_one_le_exp (ℓ i)] : ℓ i ≤ Real.exp (ℓ i) - 1).trans
      (Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ i))
  have hz : ‖z‖ ≤ K * S := by
    calc
      _ ≤ ∑ i, ‖w i * (ℓ i : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i, ‖w i‖ * ℓ i := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hℓ _)]
      _ ≤ ∑ i, ‖w i‖ * S := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hℓS i) (norm_nonneg _))
      _ = (∑ i, ‖w i‖) * S := (Finset.sum_mul _ _ _).symm
      _ ≤ K * S := mul_le_mul_of_nonneg_right hK hS
  have hexp : ‖Complex.exp z‖ ≤ 1 + S := by
    have h := complex_exp_sum_norm_le Finset.univ w ℓ (fun i _ => hre i) hα.le
    rw [hα] at h
    simp only [sub_self, zero_add] at h
    refine h.trans ?_
    calc
      _ = (∑ i, (w i).re) + ∑ i, (w i).re * (Real.exp (ℓ i) - 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 1 + ∑ i, (w i).re * (Real.exp (ℓ i) - 1) := by rw [hα]
      _ ≤ 1 + S := by
        gcongr
        apply Finset.sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_right (hαle i) (he i)).trans_eq (one_mul _)
  by_cases hsmall : S ≤ 1
  · have hzK : ‖z‖ ≤ K := hz.trans (by nlinarith)
    have h := complex_exp_sub_one_le_norm_exp_norm z
    refine h.trans ?_
    calc
      _ ≤ (K * S) * Real.exp K := mul_le_mul hz (Real.exp_monotone hzK)
        (Real.exp_nonneg _) (mul_nonneg hKpos hS)
      _ ≤ _ := by unfold twoPointComparisonConstant; nlinarith
  · have hSone : 1 < S := lt_of_not_ge hsmall
    have h := norm_sub_le (Complex.exp z) 1
    simp only [norm_one] at h
    unfold twoPointComparisonConstant
    have hkexp : 0 ≤ K * Real.exp K := mul_nonneg hKpos (Real.exp_nonneg _)
    nlinarith [mul_nonneg hkexp hS]

variable {Ω : Type*}

def twoPointWeight (w : ι → ℂ) (ψ : ι → Ω → ℝ) (x : Ω) : ℂ :=
  Complex.exp (∑ i, w i * (Real.log (ψ i x) : ℂ))

theorem twoPointWeight_norm_domination (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re) (hpos : ∀ i x, 0 < ψ i x) (x : Ω) :
    ‖twoPointWeight w ψ x‖ ≤ ∑ i, (w i).re * ψ i x := by
  have hα := re_sum_eq_one_of_sum_eq_one w hw
  have h := complex_exp_sum_norm_le Finset.univ w (fun i => Real.log (ψ i x))
    (fun i _ => hre i) hα.le
  simpa only [hα, sub_self, zero_add, Real.exp_log (hpos _ x), twoPointWeight] using h

theorem twoPointWeight_eq_positive_common_factor (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hpos : ∀ i x, 0 < ψ i x) (x : Ω) (g : ℝ) (hg : 0 < g) :
    twoPointWeight w ψ x = (g : ℂ) *
      Complex.exp (∑ i, w i * (Real.log (ψ i x / g) : ℂ)) := by
  have heq : (∑ i, w i * (Real.log (ψ i x) : ℂ)) =
      (Real.log g : ℂ) + ∑ i, w i * (Real.log (ψ i x / g) : ℂ) := by
    simp_rw [Real.log_div (hpos _ x).ne' hg.ne', Complex.ofReal_sub, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    ring
  unfold twoPointWeight
  rw [heq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hg]

theorem twoPointWeight_gap_bound (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re) (hpos : ∀ i x, 0 < ψ i x)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K) (x : Ω) (g : ℝ) (hg : 0 < g)
    (hgle : ∀ i, g ≤ ψ i x) :
    ‖twoPointWeight w ψ x - (g : ℂ)‖ ≤ twoPointComparisonConstant K * ∑ i, (ψ i x - g) := by
  have hℓ : ∀ i, 0 ≤ Real.log (ψ i x / g) := fun i => Real.log_nonneg
    ((le_div_iff₀ hg).2 (by simpa using hgle i))
  have h := twoPoint_exp_sum_gap_bound w (fun i => Real.log (ψ i x / g)) hw hre hℓ K hK
  have heq : twoPointWeight w ψ x - (g : ℂ) = (g : ℂ) *
      (Complex.exp (∑ i, w i * (Real.log (ψ i x / g) : ℂ)) - 1) := by
    rw [twoPointWeight_eq_positive_common_factor w ψ hw hpos x g hg]
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  refine (mul_le_mul_of_nonneg_left h hg.le).trans_eq ?_
  simp_rw [Real.exp_log (div_pos (hpos _ x) hg)]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp

variable [Nonempty ι]

theorem twoPointWeight_minimum_gap_bound (w : ι → ℂ) (ψ : ι → Ω → ℝ)
    (hw : ∑ i, w i = 1) (hre : ∀ i, 0 ≤ (w i).re) (hpos : ∀ i x, 0 < ψ i x)
    (K : ℝ) (hK : ∑ i, ‖w i‖ ≤ K) (x : Ω) :
    ‖twoPointWeight w ψ x - (twoPointMinimum ψ x : ℂ)‖ ≤
      twoPointComparisonConstant K * ∑ i, (ψ i x - twoPointMinimum ψ x) :=
  twoPointWeight_gap_bound w ψ hw hre hpos K hK x _ (twoPointMinimum_pos ψ hpos x)
    (fun i => twoPointMinimum_le ψ i x)

end SqrtDiffusion.Posterior
