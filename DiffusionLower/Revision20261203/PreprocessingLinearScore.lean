import DiffusionLower.Dense.Oracle

/-! The exact-score floor in A.4 uses the signed paired prior below. This
file verifies the literal prior and affine simulation of its full score by
one density measurement plus `d` numerator-coordinate measurements. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

variable {d M : ℕ}

def signWeight (M : ℕ) (B u : ℝ) (s : Bool) : ℝ :=
  (1 + (if s then 1 else -1)*u/B)/(2*M)

theorem signWeight_nonneg {B u : ℝ} (hB : 0 < B) (hu : |u| ≤ B) (s : Bool) :
    0 ≤ signWeight M B u s := by
  have h₁ := (abs_le.1 hu).1
  have h₂ := (abs_le.1 hu).2
  unfold signWeight
  cases s
  · have h' := (le_div_iff₀ hB).2 (show (-1:ℝ)*B ≤ -1*u by linarith)
    exact div_nonneg (by simp only [Bool.false_eq_true,ite_false]; linarith)
      (by positivity)
  · have h := (le_div_iff₀ hB).2 (show (-1:ℝ)*B ≤ 1*u by linarith)
    exact div_nonneg (by simp only [ite_true]; linarith) (by positivity)

def signedPairPrior (zPlus zMinus : Fin M → Euc d) (B : ℝ) (u : Fin M → ℝ) : Measure (Euc d) :=
  ∑ i, (ENNReal.ofReal (signWeight M B (u i) true) • Measure.dirac (zPlus i) +
       ENNReal.ofReal (signWeight M B (u i) false) • Measure.dirac (zMinus i))

theorem signedPair_probability (hM : 0 < M) (zPlus zMinus : Fin M → Euc d)
    {B : ℝ} (hB : 0 < B) (u : Fin M → ℝ) (hu : ∀ i, |u i| ≤ B) :
    IsProbabilityMeasure (signedPairPrior zPlus zMinus B u) := by
  have hw (i : Fin M) (s : Bool) := signWeight_nonneg (M:=M) hB (hu i) s
  constructor
  simp only [signedPairPrior,Measure.finsetSum_apply,Measure.add_apply,Measure.smul_apply,
    smul_eq_mul,measure_univ,mul_one]
  simp_rw [← ENNReal.ofReal_add (hw _ true) (hw _ false)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (hw i true) (hw i false))]
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h (i : Fin M) : signWeight M B (u i) true+signWeight M B (u i) false = (M:ℝ)⁻¹ := by
    unfold signWeight
    simp only [ite_true,one_mul,Bool.false_eq_true,ite_false]
    field_simp
    ring
  simp_rw [h]
  simp [Finset.sum_const, nsmul_eq_mul, hM'.ne', ENNReal.ofReal_one]

private theorem signedPair_integral (zPlus zMinus : Fin M → Euc d) {B : ℝ} (hB : 0 < B)
    (u : Fin M → ℝ) (hu : ∀ i, |u i| ≤ B) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (f : Euc d → V) :
    (∫ y, f y ∂signedPairPrior zPlus zMinus B u) = ∑ i,
      (signWeight M B (u i) true • f (zPlus i) + signWeight M B (u i) false • f (zMinus i)) := by
  have hw (i : Fin M) (s : Bool) := signWeight_nonneg (M:=M) hB (hu i) s
  have hI (p : Euc d) (w : ℝ) : Integrable f (ENNReal.ofReal w • Measure.dirac p) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold signedPairPrior
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_add_measure (hI _ _) (hI _ _)]
    simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i true),
      ENNReal.toReal_ofReal (hw i false)]
  · intro i hi
    exact (hI _ _).add_measure (hI _ _)

private theorem signedPair_memLp (zPlus zMinus : Fin M → Euc d) (B : ℝ) (u : Fin M → ℝ)
    [IsFiniteMeasure (signedPairPrior zPlus zMinus B u)] :
    MemLp id 2 (signedPairPrior zPlus zMinus B u) := by
  let R := ∑ i, (‖zPlus i‖+‖zMinus i‖)
  apply MemLp.of_bound (by fun_prop) R
  rw [signedPairPrior,ae_finsetSum_measure_iff]
  intro i hi
  have hR : ‖zPlus i‖+‖zMinus i‖ ≤ R :=
    Finset.single_le_sum (f := fun j : Fin M => ‖zPlus j‖+‖zMinus j‖)
      (fun j _ => by positivity) hi
  apply ae_add_measure_iff.2
  constructor <;> apply Measure.ae_smul_measure _ _ <;> rw [ae_dirac_eq] <;>
    change ‖id _‖ ≤ R <;> simp only [id_eq] <;>
    linarith [norm_nonneg (zPlus i),norm_nonneg (zMinus i)]

private theorem signedPair_affine_integral (hM : 0 < M) (zPlus zMinus : Fin M → Euc d)
    {B : ℝ} (hB : 0 < B) (u : Fin M → ℝ) (hu : ∀ i, |u i| ≤ B) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (f : Euc d → V) :
    (∫ y, f y ∂signedPairPrior zPlus zMinus B u) =
      (∑ i, (2*M : ℝ)⁻¹ • (f (zPlus i)+f (zMinus i))) +
        ∑ i, u i • ((2*M*B : ℝ)⁻¹ • (f (zPlus i)-f (zMinus i))) := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  rw [signedPair_integral zPlus zMinus hB u hu f,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : signWeight M B (u i) true = (2*M:ℝ)⁻¹ + u i*(2*M*B:ℝ)⁻¹ := by
    unfold signWeight
    simp only [ite_true,one_mul]
    field_simp
  have hn : signWeight M B (u i) false = (2*M:ℝ)⁻¹ - u i*(2*M*B:ℝ)⁻¹ := by
    unfold signWeight
    simp only [Bool.false_eq_true,ite_false]
    field_simp
    ring
  rw [hp,hn]
  module

def affineScoreFeature (t : ℝ) (x y : Euc d) : ℝ × Euc d :=
  (gaussianKernel d t (x-y),gaussianKernel d t (x-y) • (y-x))

def affineScoreBase (zPlus zMinus : Fin M → Euc d) (t : ℝ) (x : Euc d) : ℝ × Euc d :=
  ∑ i, (2*M:ℝ)⁻¹ • (affineScoreFeature t x (zPlus i)+affineScoreFeature t x (zMinus i))

def affineScoreCoeff (zPlus zMinus : Fin M → Euc d) (B t : ℝ) (x : Euc d) (i : Fin M) :
    ℝ × Euc d :=
  (2*M*B:ℝ)⁻¹ • (affineScoreFeature t x (zPlus i)-affineScoreFeature t x (zMinus i))

/-- The density and weighted centered displacement used to evaluate the
exact score are one explicitly computed affine vector in `ℝ × ℝ^d`.
The coefficients depend only on the known centers and the chosen query. -/
theorem signedPair_exact_score_explicit_measurements (hM : 0 < M) (zPlus zMinus : Fin M → Euc d)
    {B : ℝ} (hB : 0 < B) {t : ℝ} (ht : 0 < t) (x : Euc d)
    (u : Fin M → ℝ) (hu : ∀ i, |u i| ≤ B) :
    let a := affineScoreBase zPlus zMinus t x+∑ i, u i • affineScoreCoeff zPlus zMinus B t x i
    smoothedDensity (signedPairPrior zPlus zMinus B u) t x = a.1 ∧
    0 < a.1 ∧ exactScore (signedPairPrior zPlus zMinus B u) t x = (t*a.1)⁻¹ • a.2 := by
  intro a
  let f := affineScoreFeature t x
  let π := signedPairPrior zPlus zMinus B u
  let _ := signedPair_probability hM zPlus zMinus hB u hu
  have hMoment := signedPair_memLp zPlus zMinus B u
  have hI := signedPair_affine_integral hM zPlus zMinus hB u hu f
  change (∫ y, f y ∂π)=a at hI
  have hF1 : (∫ y, (f y).1 ∂π)=a.1 := by
    rw [signedPair_integral zPlus zMinus hB u hu (fun y => (f y).1), ← hI,
      signedPair_integral zPlus zMinus hB u hu f]
    simp only [Prod.fst_sum,Prod.fst_add]
    rfl
  have hF2 : (∫ y, (f y).2 ∂π)=a.2 := by
    rw [signedPair_integral zPlus zMinus hB u hu (fun y => (f y).2), ← hI,
      signedPair_integral zPlus zMinus hB u hu f]
    simp only [Prod.snd_sum,Prod.snd_add]
    rfl
  have hP := Dense.PhysicalChannel.smoothedDensity_pos π ht x
  change smoothedDensity π t x = a.1 at hF1
  refine ⟨hF1,hF1 ▸ hP,?_⟩
  rw [Dense.PhysicalChannel.exactScore_eq π hMoment ht,
    Dense.posteriorMean_eq_weighted_integral π hMoment ht]
  have hD : (∫ y, (f y).2 ∂π) =
      (∫ y, gaussianKernel d t (x-y) • y ∂π) - (smoothedDensity π t x) • x := by
    unfold f affineScoreFeature smoothedDensity
    simp_rw [smul_sub]
    rw [integral_sub (Dense.integrable_gaussianKernel_smul_id π hMoment ht x)
      ((Dense.PhysicalChannel.integrable_gaussianKernel π ht x).smul_const x), integral_smul_const]
  rw [hF2] at hD
  rw [hD,← hF1]
  have hInv : (t*smoothedDensity π t x)⁻¹ = t⁻¹*(smoothedDensity π t x)⁻¹ := by
    field_simp [ht.ne',hP.ne']
  have hc : (smoothedDensity π t x)⁻¹ • (smoothedDensity π t x • x) = x := by
    rw [smul_smul,inv_mul_cancel₀ hP.ne',one_smul]
  rw [hInv,← smul_smul]
  simp only [smul_sub,hc]

theorem signedPair_exact_score_affine_measurements (hM : 0 < M) (zPlus zMinus : Fin M → Euc d)
    {B : ℝ} (hB : 0 < B) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    ∃ c : ℝ × Euc d, ∃ v : Fin M → ℝ × Euc d,
      ∀ (u : Fin M → ℝ), (∀ i, |u i| ≤ B) →
        let a := c + ∑ i, u i • v i
        smoothedDensity (signedPairPrior zPlus zMinus B u) t x = a.1 ∧
        0 < a.1 ∧ exactScore (signedPairPrior zPlus zMinus B u) t x = (t*a.1)⁻¹ • a.2 :=
  ⟨affineScoreBase zPlus zMinus t x,affineScoreCoeff zPlus zMinus B t x,
    fun u hu => signedPair_exact_score_explicit_measurements hM zPlus zMinus hB ht x u hu⟩

end
end DiffusionLower.Revision20261203
