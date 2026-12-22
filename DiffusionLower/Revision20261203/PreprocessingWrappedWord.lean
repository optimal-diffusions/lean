import DiffusionLower.Revision20261203.PreprocessingWrappedPhaseProduct
import DiffusionLower.Revision20261203.PreprocessingWrappedProduct
import DiffusionLower.Revision20261203.PreprocessingWrappedSup
import DiffusionLower.Revision20261203.PreprocessingWrappedSmoothing

/-! The direct product formula for the actual one-word torus weight,
its real normalized mean, and the exact empirical average. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m n : ℕ}

def wrappedScalarUpper (ell : ℝ) (s : ℝ≥0) : ℝ :=
  1+2*(ell*(sqrt (2*π*(s:ℝ)))⁻¹)

def wrappedWordENN (ell : ℝ) (s : ℝ≥0) (p : Euc m) (u : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ i, periodicOneDimWeight ell (gaussianPDF 0 s) (u i-p i)

def wrappedWordReal (ell : ℝ) (s : ℝ≥0) (p : Euc m) (u : Fin m → ℝ) : ℝ :=
  (wrappedWordENN ell s p u).toReal

theorem wrappedScalarUpper_nonneg {ell : ℝ} (hL : 0 < ell) (s : ℝ≥0) :
    0 ≤ wrappedScalarUpper ell s := by
  unfold wrappedScalarUpper
  positivity

theorem wrappedWordENN_le {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (u : Fin m → ℝ) :
    wrappedWordENN ell s p u ≤ ENNReal.ofReal ((wrappedScalarUpper ell s)^m) := by
  have hScalar (y : ℝ) : periodicOneDimWeight ell (gaussianPDF 0 s) y ≤
      ENNReal.ofReal (wrappedScalarUpper ell s) := by
    unfold wrappedScalarUpper
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_mul hL.le]
    simpa only [ENNReal.ofReal_ofNat] using wrapped_gaussian_uniform_envelope hL hs y
  unfold wrappedWordENN
  rw [ENNReal.ofReal_pow (wrappedScalarUpper_nonneg hL s)]
  calc
    _ ≤ ∏ _i : Fin m, ENNReal.ofReal (wrappedScalarUpper ell s) := by
      exact Finset.prod_le_prod (fun i _ => hScalar _)
    _ = _ := by simp

theorem wrappedWordENN_ne_top {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (u : Fin m → ℝ) : wrappedWordENN ell s p u ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wrappedWordENN_le hL hs p u)

theorem wrappedWordReal_mem_Icc {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (u : Fin m → ℝ) : wrappedWordReal ell s p u ∈ Icc 0 ((wrappedScalarUpper ell s)^m) := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  unfold wrappedWordReal
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (wrappedWordENN_le hL hs p u)).trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg (wrappedScalarUpper_nonneg hL s) _))

theorem wrappedWordENN_measurable (ell : ℝ) (s : ℝ≥0) (p : Euc m) :
    Measurable (wrappedWordENN ell s p) := by
  unfold wrappedWordENN
  exact Finset.measurable_prod Finset.univ (fun i _ =>
    (measurable_periodicOneDimWeight ell (measurable_gaussianPDF _ _)).comp
      (by fun_prop : Measurable (fun u : Fin m → ℝ => u i-p i)))

theorem wrappedWordReal_measurable (ell : ℝ) (s : ℝ≥0) (p : Euc m) :
    Measurable (wrappedWordReal ell s p) :=
  (wrappedWordENN_measurable ell s p).ennreal_toReal

theorem wrappedWordReal_phase_mean {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) : (∫ u, wrappedWordReal ell s p u ∂Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) = 1 := by
  let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let F := wrappedWordENN ell s p
  have hMean : (∫⁻ u, F u ∂mu)=1 := by
    unfold F wrappedWordENN
    simp_rw [sub_eq_add_neg]
    exact normalized_torus_wrapped_product_mean hL hs.ne' (fun i => -p i)
  have hF : Integrable (fun u => (F u).toReal) mu :=
    integrable_toReal_of_lintegral_ne_top (wrappedWordENN_measurable ell s p).aemeasurable (by rw [hMean]; simp)
  have h0 (u : Fin m → ℝ) : 0 ≤ (F u).toReal := ENNReal.toReal_nonneg
  have hOne := (ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall h0)).trans
    ((lintegral_congr (fun u => ENNReal.ofReal_toReal (wrappedWordENN_ne_top hL hs p u))).trans hMean)
  have hR := congrArg ENNReal.toReal hOne
  change (∫ u, (F u).toReal ∂mu) = 1
  simpa only [ENNReal.toReal_ofReal (integral_nonneg h0),ENNReal.toReal_one] using hR

theorem empirical_wrapped_average_ennreal {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    {U : Fin n → Euc m} (_hn : 0 < n) (p : Euc m) :
    empiricalWrappedKernel U ell (s:ℝ) p =
      ∑ i, ENNReal.ofReal ((n:ℝ)⁻¹)*wrappedWordENN ell s p (fun j => U i j) := by
  unfold empiricalWrappedKernel
  rw [ENNReal.tsum_prod',tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  unfold wrappedWordENN
  rw [← raw_wrapped_word_is_torus_product hs hL.le (U i) p]
  simp_rw [ENNReal.tsum_mul_left]
  rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n))]
  congr 2
  rw [div_eq_inv_mul]

theorem empirical_wrapped_average_real {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    {U : Fin n → Euc m} (hn : 0 < n) (p : Euc m) :
    empiricalWrappedReal U ell (s:ℝ) p =
      (n:ℝ)⁻¹*∑ i, wrappedWordReal ell s p (fun j => U i j) := by
  unfold empiricalWrappedReal
  rw [empirical_wrapped_average_ennreal hL hs hn,
    ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wrappedWordENN_ne_top hL hs p _))]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.2 (Nat.cast_nonneg n)),
    wrappedWordReal,Finset.mul_sum]

theorem empirical_wrapped_ne_top {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    {U : Fin n → Euc m} (hn : 0 < n) (p : Euc m) :
    empiricalWrappedKernel U ell (s:ℝ) p ≠ ∞ := by
  rw [empirical_wrapped_average_ennreal hL hs hn]
  exact ENNReal.sum_ne_top.2 (fun i _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wrappedWordENN_ne_top hL hs p _))

theorem empirical_wrapped_integer_period {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    {U : Fin n → Euc m} (hn : 0 < n) (p : Euc m) (q : Fin m → ℤ) :
    empiricalWrappedReal U ell (s:ℝ) (p+latticeShift ell q) =
      empiricalWrappedReal U ell (s:ℝ) p := by
  rw [empirical_wrapped_average_real hL hs hn,empirical_wrapped_average_real hL hs hn]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold wrappedWordReal wrappedWordENN
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [show U i j-(p+latticeShift ell q) j=(U i j-p j)+ell*((-q j : ℤ):ℝ) by
    change U i j-(p j+ell*(q j:ℝ))=_
    push_cast
    ring]
  exact periodicOneDimWeight_integer_shift ell (gaussianPDF 0 s) _ _

end
end DiffusionLower.Revision20261203
