import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Exact mass preservation by periodization, without Poisson summation
or an informal infinite exchange. Arbitrary phase translations are allowed. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section

def wrappedPhaseLaw (ℓ : ℝ) : Measure ℝ :=
  (ENNReal.ofReal ℓ)⁻¹ • volume.restrict (Ico 0 ℓ)

theorem wrappedPhaseLaw_probability {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsProbabilityMeasure (wrappedPhaseLaw ℓ) := by
  constructor
  rw [wrappedPhaseLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ico,
    sub_zero,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hℓ).ne' ENNReal.ofReal_ne_top]

def periodicOneDimWeight (ℓ : ℝ) (F : ℝ → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ℓ * ∑' n : ℤ, F (u+ℓ*n)

theorem measurable_periodicOneDimWeight (ℓ : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (periodicOneDimWeight ℓ F) := by
  apply measurable_const.mul
  apply Measurable.tsum
  intro i
  exact hF.comp (measurable_id.add measurable_const)

private theorem translated_period_partition {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) :
    let T := fun k : ℤ => Ico (c+ℓ*k) (c+ℓ*(k+1))
    (⋃ k, T k)=(univ : Set ℝ) ∧ Pairwise (fun i j => Disjoint (T i) (T j)) := by
  intro T
  constructor
  · apply eq_univ_of_forall
    intro x
    let k := ⌊(x-c)/ℓ⌋
    have hLow := Int.floor_le ((x-c)/ℓ)
    have hHigh := Int.lt_floor_add_one ((x-c)/ℓ)
    apply mem_iUnion.2
    refine ⟨k,?_⟩
    change (c+ℓ*(k:ℝ) ≤ x ∧ x < c+ℓ*((k:ℝ)+1))
    constructor
    · have H := (le_div_iff₀ hℓ).1 hLow
      nlinarith
    · have H := (div_lt_iff₀ hℓ).1 hHigh
      nlinarith
  · intro i j hij
    apply disjoint_left.2
    intro x hI hJ
    change c+ℓ*(i:ℝ) ≤ x ∧ x < c+ℓ*((i:ℝ)+1) at hI
    change c+ℓ*(j:ℝ) ≤ x ∧ x < c+ℓ*((j:ℝ)+1) at hJ
    rcases lt_or_gt_of_ne hij with h | h
    · have hC : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      nlinarith [mul_le_mul_of_nonneg_left hC hℓ.le]
    · have hC : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      nlinarith [mul_le_mul_of_nonneg_left hC hℓ.le]

private theorem setLIntegral_period_shift {ℓ : ℝ} (F : ℝ → ℝ≥0∞) (hF : Measurable F) (c : ℝ) :
    (∫⁻ u in Ico 0 ℓ, F (u+c))=∫⁻ x in Ico c (c+ℓ), F x := by
  let q := fun x : ℝ => x+c
  have hq : Measurable q := measurable_id.add measurable_const
  have hMap : (volume : Measure ℝ).map q=volume := map_add_right_eq_self _ _
  have hPre : q ⁻¹' Ico c (c+ℓ)=Ico 0 ℓ := by
    ext x
    simp only [mem_preimage,mem_Ico,q]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have he := setLIntegral_map (μ:=(volume : Measure ℝ)) (s:=Ico c (c+ℓ)) measurableSet_Ico hF hq
  rw [hMap,hPre] at he
  exact he.symm

theorem periodicOneDimWeight_mean {ℓ : ℝ} (hℓ : 0 < ℓ) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) (c : ℝ) :
    (∫⁻ u, periodicOneDimWeight ℓ F (u+c) ∂wrappedPhaseLaw ℓ)=∫⁻ x, F x := by
  unfold wrappedPhaseLaw periodicOneDimWeight
  have hm (i : ℤ) : Measurable (fun u : ℝ => F (u+c+ℓ*i)) :=
    hF.comp ((measurable_id.add measurable_const).add measurable_const)
  rw [lintegral_smul_measure,lintegral_const_mul _ (Measurable.tsum hm),smul_eq_mul,
    ← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hℓ).ne' ENNReal.ofReal_ne_top,one_mul,
    lintegral_tsum (fun i => (hm i).aemeasurable)]
  let T := fun k : ℤ => Ico (c+ℓ*k) (c+ℓ*(k+1))
  have hP := translated_period_partition hℓ c
  change (⋃ k, T k)=univ ∧ Pairwise (fun i j => Disjoint (T i) (T j)) at hP
  have hI : ∀ i : ℤ, (∫⁻ u in Ico 0 ℓ, F (u+c+ℓ*i))=∫⁻ x in T i, F x := by
    intro i
    simp only [add_assoc _ c (ℓ*(i:ℝ))]
    rw [setLIntegral_period_shift F hF]
    have hT : Ico (c+ℓ*(i:ℝ)) (c+ℓ*(i:ℝ)+ℓ) = T i := by
      unfold T
      congr 1
      ring
    rw [hT]
  simp_rw [hI]
  rw [← lintegral_iUnion (fun _ => measurableSet_Ico) hP.2 F,hP.1,Measure.restrict_univ]

theorem wrapped_gaussian_phase_mean {ℓ : ℝ} (hℓ : 0 < ℓ) {s : ℝ≥0} (hs : s ≠ 0) (c : ℝ) :
    (∫⁻ u, periodicOneDimWeight ℓ (gaussianPDF 0 s) (u+c) ∂wrappedPhaseLaw ℓ)=1 := by
  rw [periodicOneDimWeight_mean hℓ _ (measurable_gaussianPDF _ _)]
  exact lintegral_gaussianPDF_eq_one _ hs

end
end DiffusionLower.Revision20261203
