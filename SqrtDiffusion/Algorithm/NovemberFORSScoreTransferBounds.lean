import SqrtDiffusion.Algorithm.NovemberFORSScoreTransfer
import SqrtDiffusion.Probability.EntropyDistance

/-! Scalar bounded-function tools for physical FORS score transfer. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {Ω : Type*} [MeasurableSpace Ω]

theorem fors_integral_sq_le_bound (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x, (f x)^2 ∂P) ≤ B^2 := by
  have hpoint (x : Ω) : (f x)^2 ≤ B^2 := by
    rw [←sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have hi := fors_integrable_of_bound P (hf.pow_const 2) (fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hpoint x)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const (B^2)) hpoint

/-- Two bounded means are perturbative in the input entropy. -/
theorem fors_bounded_mean_difference_sq_le_kl (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hfin : klDiv P Q ≠ ∞)
    (f : Ω → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ((∫ x, f x ∂P) - ∫ x, f x ∂Q)^2 ≤ 4*B^2*(klDiv P Q).toReal := by
  have hmem (M : Measure Ω) [IsProbabilityMeasure M] : MemLp f 2 M := by
    apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    apply fors_integrable_of_bound M (hf.pow_const 2) (b:=B^2)
    intro x
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have h := Probability.integral_sub_sq_le_two_hellinger_mul_integral_sq_add P Q f (hmem P) (hmem Q)
  apply h.trans
  have hH := squaredHellinger_nonneg P Q
  have eP := fors_integral_sq_le_bound P hf hb
  have eQ := fors_integral_sq_le_bound Q hf hb
  calc
    _ ≤ 2 * squaredHellinger P Q * (B^2+B^2) :=
      mul_le_mul_of_nonneg_left (add_le_add eP eQ) (by positivity)
    _ = 4*B^2*squaredHellinger P Q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (squaredHellinger_le_toReal_klDiv P Q hfin) (by positivity)

set_option maxHeartbeats 1200000 in
/-- Test the entropy with `-f/M`: a bounded nonnegative cost under the
reference is controlled by its true expectation and forward KL.
This does not require the reverse KL nor any moment of an unclipped cost. -/
theorem fors_bounded_cost_reference_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hfin : klDiv P Q ≠ ∞)
    (f : Ω → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0 < M)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    (∫ x, f x ∂Q) ≤ 2*(∫ x, f x ∂P)+2*M*(klDiv P Q).toReal := by
  let t : Ω → ℝ := fun x => -(f x / M)
  have ht : Measurable t := (hf.div_const M).neg
  have hq0 (x : Ω) : 0 ≤ f x / M := div_nonneg (hf0 x) hM.le
  have hq1 (x : Ω) : f x / M ≤ 1 := (div_le_one hM).2 (hfM x)
  have htB (x : Ω) : ‖t x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,show t x = -(f x/M) from rfl,abs_neg,abs_of_nonneg (hq0 x)]
    exact hq1 x
  have h := (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (Probability.bounded_exp_test_le_klDiv P Q t ht 1 htB)
  have hfP := fors_integrable_of_bound P hf (fun x => by rw [abs_of_nonneg (hf0 x)]; exact hfM x)
  have hfQ := fors_integrable_of_bound Q hf (fun x => by rw [abs_of_nonneg (hf0 x)]; exact hfM x)
  have htQ : Integrable (fun x => Real.exp (t x)-1) Q :=
    (fors_integrable_exp_of_bound Q ht (fun x => (le_abs_self _).trans (htB x))).sub (integrable_const 1)
  have hp (x : Ω) : f x/M/2 ≤ -(Real.exp (t x)-1) := by
    let a := f x/M
    have ha0 : 0≤a := hq0 x
    have ha1 : a≤1 := hq1 x
    have hEa : 1+a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
    have hEa' : Real.exp (-a) ≤ 1/(1+a) := by
      rw [Real.exp_neg]
      simpa only [one_div] using inv_anti₀ (by positivity : 0<1+a) hEa
    have hh : 1/(1+a) ≤ 1-a/2 := by
      apply (div_le_iff₀ (by positivity : 0<1+a)).2
      nlinarith only [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
    change a/2 ≤ -(Real.exp (-a)-1)
    linarith only [hEa',hh]
  have hm := integral_mono ((hfQ.div_const M).div_const 2) htQ.neg hp
  change (∫ x,f x/M/2 ∂Q) ≤ ∫ x,-(Real.exp (t x)-1) ∂Q at hm
  rw [integral_div,integral_div,integral_neg] at hm
  have hm' : (∫ x,t x ∂P) = -((∫ x,f x ∂P)/M) := by
    simp only [t, integral_neg,integral_div]
  rw [hm'] at h
  have hfin' := mul_le_mul_of_nonneg_right (show
      (∫ x, f x ∂Q)/M/2 ≤ (∫ x, f x ∂P)/M+(klDiv P Q).toReal by linarith only [hm,h])
      (show 0≤2*M by positivity)
  calc
    _ = (∫ x, f x ∂Q)/M/2*(2*M) := by rw [div_mul_eq_mul_div]; field_simp
    _ ≤ _ := hfin'
    _ = _ := by ring_nf; field_simp

set_option maxHeartbeats 1500000 in
/-- Bilateral bounded-tilt comparison for a bounded nonnegative cost.
Both sides use the actual normalization of the tilted law. -/
theorem fors_bounded_tilt_cost (G : Measure Ω) [IsProbabilityMeasure G]
    {h f : Ω → ℝ} (hh : Measurable h) {B : ℝ} (hb : ∀ x, |h x| ≤ B)
    (hf : Measurable f) {M : ℝ} (hf0 : ∀ x,0≤f x) (hfM : ∀ x,f x≤M) :
    ((∫ x, f x ∂G.tilted h) ≤ Real.exp (2*B)*(∫ x,f x ∂G)) ∧
    ((∫ x, f x ∂G) ≤ Real.exp (2*B)*(∫ x,f x ∂G.tilted h)) := by
  let Z := ∫ x, Real.exp (h x) ∂G
  let w := fun x => Real.exp (h x)/Z
  obtain ⟨hzLo,hzHi⟩ := fors_partition_bounds G hh hb
  have hZ : 0<Z := (Real.exp_pos _).trans_le hzLo
  have hw0 (x : Ω) : 0 ≤ w x := div_nonneg (Real.exp_nonneg _) hZ.le
  have hw : Measurable w := hh.exp.div_const _
  have heHi (x : Ω) : w x ≤ Real.exp (2*B) := by
    change Real.exp (h x)/Z≤_
    calc
      _ ≤ Real.exp B/Real.exp (-B) := div_le_div₀ (Real.exp_nonneg _)
        (Real.exp_le_exp.mpr (abs_le.mp (hb x)).2) (Real.exp_pos _) hzLo
      _ = _ := by rw [←Real.exp_sub,show B - -B=2*B by ring]
  have heLo (x : Ω) : Real.exp (-(2*B)) ≤ w x := by
    change _ ≤ Real.exp (h x)/Z
    rw [show -(2*B)=-B-B by ring,Real.exp_sub]
    exact div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (abs_le.mp (hb x)).1) hZ hzHi
  have hfd : Integrable f G := fors_integrable_of_bound G hf (fun x => by
    rw [abs_of_nonneg (hf0 x)]; exact hfM x)
  have hfp : Integrable (fun x => w x*f x) G := by
    refine (hfd.const_mul (Real.exp (2*B))).mono' (hw.mul hf).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 x) (hf0 x))]
    exact mul_le_mul_of_nonneg_right (heHi x) (hf0 x)
  change ((∫ x, f x ∂G.withDensity (fun x => ENNReal.ofReal (w x))) ≤ _) ∧
    ((∫ x, f x ∂G) ≤ Real.exp (2*B)*(∫ x,f x ∂G.withDensity (fun x => ENNReal.ofReal (w x))))
  simp only [fors_integral_withDensity_ofReal G hw hw0]
  constructor
  · rw [←integral_const_mul]
    exact integral_mono hfp (hfd.const_mul _) (fun x => mul_le_mul_of_nonneg_right (heHi x) (hf0 x))
  · rw [←integral_const_mul]
    apply integral_mono hfd (hfp.const_mul _)
    intro x
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (heLo x) (hf0 x))
      (Real.exp_nonneg (2*B))
    rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h
    exact h

/-- Same-covariance physical Gaussian mean change, sufficient for the
auxiliary-anchor bound. No small mean-shift premise is imposed. -/
theorem fors_kl_gaussian_shift_le {ι : Type*} [Fintype ι]
    (m₀ m₁ : EuclideanSpace ℝ ι) {τ : ℝ} (hτ : 0 < τ) :
    klDiv (forsGaussian m₀ τ) (forsGaussian m₁ τ) ≠ ∞ ∧
    (klDiv (forsGaussian m₀ τ) (forsGaussian m₁ τ)).toReal ≤ ‖m₀-m₁‖^2/τ := by
  let G₀ := forsGaussian m₀ τ
  let G₁ := forsGaussian m₁ τ
  let r := forsGaussianShiftWeight m₀ m₁ τ
  have hh := fors_kl_reference_transfer G₀ G₀ G₁ r (forsGaussianShiftWeight_measurable m₀ m₁ τ)
    (fun x => (forsGaussianShiftWeight_pos m₀ m₁ τ x).le)
    (forsGaussian_eq_withDensity_shift m₀ m₁ hτ)
    (integrable_forsGaussianShiftWeight_sq m₀ m₁ hτ)
    (L:=‖m₀-m₁‖^2/τ)
  -- For the self test the same density input contributes zero entropy.
  have h := hh (by positivity) (integral_forsGaussianShiftWeight_sq m₀ m₁ hτ).le (by simp)
  simpa only [klDiv_self,ENNReal.toReal_zero,mul_zero,zero_add] using h

end SqrtDiffusion.Simulation.CCDR
