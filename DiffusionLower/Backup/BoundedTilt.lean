import SqrtDiffusion.Probability.EntropyDistance
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Bounded changes of measure

Source: CCDR26 v2, `lem:KL-perturb` and `lem:Hels-var`, with explicitly
proved constants and the actual reference-measure second moment. The KL
bound retains infinity; Hellinger uses this project's unhalved convention.
The exact statements were independently reviewed by `backup_source` and
released by the coordinator on 2026-10-17 (local KL proof plan, Section 1).
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
namespace DiffusionLower.Backup

/-- Second-order Taylor bound with the exact factorial constant. -/
theorem exp_le_quadratic_of_abs_le {u B : ℝ} (hB : 0 ≤ B) (hu : |u| ≤ B) :
    Real.exp u ≤ 1+u+(Real.exp B/2)*u^2 := by
  by_cases hz : u=0
  · simp [hz]
  have hneq : (0 : ℝ) ≠ u := Ne.symm hz
  have hdiff : UniqueDiffOn ℝ (uIcc (0:ℝ) u) := uniqueDiffOn_uIcc hneq
  have hfirst : iteratedDerivWithin 1 Real.exp (uIcc (0:ℝ) u) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff Real.contDiff_exp.contDiffAt left_mem_uIcc]
    simp [iteratedDeriv_eq_iterate]
  have hpoly : taylorWithinEval Real.exp 1 (uIcc (0:ℝ) u) 0 u = 1+u := by
    rw [show (1:ℕ)=0+1 from rfl, taylorWithinEval_succ]
    simp [hfirst]
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    hneq Real.contDiff_exp.contDiffOn
  rw [hpoly] at he
  simp only [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, sub_zero,
    Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
    mul_one] at he
  have hyB : y ≤ B := by
    change min (0:ℝ) u < y ∧ y < max (0:ℝ) u at hy
    exact hy.2.le.trans (max_le hB (abs_le.mp hu).2)
  have hb := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hyB) (sq_nonneg u)
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem integrable_of_abs_bounded (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

theorem integrable_sq_of_abs_bounded (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, |f x| ≤ B) : Integrable (fun x => f x^2) μ := by
  apply Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (B^2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hb x)

theorem integrable_exp_of_abs_bounded (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun x => Real.exp (f x)) μ := by
  apply Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp B)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hb x))

theorem bounded_tilt_log_normalizers (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, |f x| ≤ B) :
    Real.log (∫ x, Real.exp (f x) ∂μ) + Real.log (∫ x, Real.exp (-f x) ∂μ) ≤
      Real.exp B * ∫ x, f x^2 ∂μ := by
  have hsq := integrable_sq_of_abs_bounded μ hf hB hb
  have hp := integrable_exp_of_abs_bounded μ hf hb
  have hn : Integrable (fun x => Real.exp (-f x)) μ :=
    integrable_exp_of_abs_bounded μ (f := fun x => -f x) hf.neg (fun x => by simpa using hb x)
  have hsum : (∫ x, Real.exp (f x)+Real.exp (-f x) ∂μ) ≤
      ∫ x, 2+Real.exp B*f x^2 ∂μ := by
    apply integral_mono (hp.add hn) ((integrable_const 2).add (hsq.const_mul (Real.exp B)))
    intro x
    change Real.exp (f x)+Real.exp (-f x) ≤ 2+Real.exp B*f x^2
    have hplus := exp_le_quadratic_of_abs_le hB (hb x)
    have hminus := exp_le_quadratic_of_abs_le (u := -f x) hB (by simpa using hb x)
    simp only [neg_sq] at hminus
    linarith
  rw [integral_add hp hn, integral_add (integrable_const 2) (hsq.const_mul (Real.exp B)),
    integral_const_mul] at hsum
  simp only [integral_const, probReal_univ, one_smul] at hsum
  have hlogp := Real.log_le_sub_one_of_pos (integral_exp_pos hp)
  have hlogn := Real.log_le_sub_one_of_pos (integral_exp_pos hn)
  linarith

/-- Exact finite-KL change-of-reference identity; the tilt is a genuine probability. -/
theorem bounded_tilt_kl_identity (ν μ : Measure Ω) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (hKL : klDiv ν μ ≠ ∞) :
    klDiv ν (μ.tilted f) ≠ ∞ ∧
      (klDiv ν (μ.tilted f)).toReal = (klDiv ν μ).toReal -
        (∫ x, f x ∂ν) + Real.log (∫ x, Real.exp (f x) ∂μ) := by
  obtain ⟨hac,hi⟩ := klDiv_ne_top_iff.mp hKL
  have hfv := integrable_of_abs_bounded ν hf hb
  have he := integrable_exp_of_abs_bounded μ hf hb
  have ht : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted he
  let := ht
  have hac' := hac.trans (absolutelyContinuous_tilted he)
  have hi' := integrable_llr_tilted_right hac hfv hi he
  refine ⟨klDiv_ne_top hac' hi', ?_⟩
  rw [toReal_klDiv hac' hi', toReal_klDiv hac hi,
    integral_llr_tilted_right hac hfv he hi]
  simp

/-- Bounded perturbation with its second moment under the original reference. -/
theorem klDiv_bounded_tilt_le (ν μ : Measure Ω) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) :
    klDiv ν (μ.tilted f) ≤ 2*klDiv ν μ +
      ENNReal.ofReal (Real.exp B * ∫ x, f x^2 ∂μ) := by
  by_cases htop : klDiv ν μ = ∞
  · simp [htop]
  have hp := bounded_tilt_kl_identity ν μ hf hb htop
  have hn := bounded_tilt_kl_identity ν μ hf.neg (fun x => by simpa using hb x) htop
  have hnormal := bounded_tilt_log_normalizers μ hf hB hb
  have hnonneg := ENNReal.toReal_nonneg (a := klDiv ν (μ.tilted (-f)))
  rw [hn.2] at hnonneg
  simp only [Pi.neg_apply, integral_neg] at hnonneg
  have hr : (klDiv ν (μ.tilted f)).toReal ≤ 2*(klDiv ν μ).toReal+
      Real.exp B*(∫ x, f x^2 ∂μ) := by rw [hp.2]; linarith
  calc
    klDiv ν (μ.tilted f) = ENNReal.ofReal ((klDiv ν (μ.tilted f)).toReal) :=
      (ENNReal.ofReal_toReal hp.1).symm
    _ ≤ ENNReal.ofReal (2*(klDiv ν μ).toReal+Real.exp B*(∫ x, f x^2 ∂μ)) :=
      ENNReal.ofReal_le_ofReal hr
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_toReal htop]
      norm_num
      exact mul_nonneg (Real.exp_pos B).le (integral_nonneg fun x => sq_nonneg _)

/-- Bounded nonnegative tests transfer without mutual absolute continuity. -/
theorem integral_bounded_test_le_hellinger (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {g : Ω → ℝ} (hg : Measurable g)
    {M : ℝ} (_hM : 0 ≤ M) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ M) :
    (∫ x, g x ∂P) ≤ 2*(∫ x, g x ∂Q)+2*M*SqrtDiffusion.squaredHellinger P Q := by
  let ρ := P+Q
  have hP : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hbound (x : Ω) : |g x| ≤ M := by rw [abs_of_nonneg (h0 x)]; exact h1 x
  have hiP := (integrable_toReal_rnDeriv_mul_iff hP).mpr (integrable_of_abs_bounded P hg hbound)
  have hiQ := (integrable_toReal_rnDeriv_mul_iff hQ).mpr (integrable_of_abs_bounded Q hg hbound)
  have hiH := SqrtDiffusion.Probability.integrable_sq_sub_sqrtDensity P Q ρ
  calc
    (∫ x, g x ∂P) = ∫ x, (P.rnDeriv ρ x).toReal*g x ∂ρ :=
      (integral_toReal_rnDeriv_mul hP).symm
    _ ≤ ∫ x, 2*((Q.rnDeriv ρ x).toReal*g x)+
        (2*M)*(SqrtDiffusion.Probability.sqrtDensity P ρ x-
          SqrtDiffusion.Probability.sqrtDensity Q ρ x)^2 ∂ρ := by
      apply integral_mono hiP ((hiQ.const_mul 2).add (hiH.const_mul (2*M)))
      intro x
      let p := SqrtDiffusion.Probability.sqrtDensity P ρ x
      let q := SqrtDiffusion.Probability.sqrtDensity Q ρ x
      have hp : (P.rnDeriv ρ x).toReal=p^2 := (SqrtDiffusion.Probability.sqrtDensity_sq P ρ x).symm
      have hq : (Q.rnDeriv ρ x).toReal=q^2 := (SqrtDiffusion.Probability.sqrtDensity_sq Q ρ x).symm
      have hbase : p^2 ≤ 2*q^2+2*(p-q)^2 := by nlinarith [sq_nonneg (p-2*q)]
      have hm := mul_le_mul_of_nonneg_right hbase (h0 x)
      have hb := mul_le_mul_of_nonneg_right (h1 x) (sq_nonneg (p-q))
      change (P.rnDeriv ρ x).toReal*g x ≤ 2*((Q.rnDeriv ρ x).toReal*g x)+(2*M)*(p-q)^2
      rw [hp,hq]
      nlinarith
    _ = _ := by
      rw [integral_add (hiQ.const_mul 2) (hiH.const_mul (2*M)), integral_const_mul,
        integral_const_mul, integral_toReal_rnDeriv_mul hQ]
      rfl

theorem integral_bounded_test_le_forward_kl (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {g : Ω → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ M)
    (hKL : klDiv P Q ≠ ∞) :
    (∫ x, g x ∂P) ≤ 2*(∫ x, g x ∂Q)+2*M*(klDiv P Q).toReal := by
  have h := integral_bounded_test_le_hellinger P Q hg hM h0 h1
  have hH := SqrtDiffusion.squaredHellinger_le_toReal_klDiv P Q hKL
  nlinarith

theorem integral_bounded_test_le_reverse_kl (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {g : Ω → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ M)
    (hKL : klDiv Q P ≠ ∞) :
    (∫ x, g x ∂P) ≤ 2*(∫ x, g x ∂Q)+2*M*(klDiv Q P).toReal := by
  have h := integral_bounded_test_le_hellinger P Q hg hM h0 h1
  have hH := SqrtDiffusion.squaredHellinger_le_toReal_klDiv Q P hKL
  rw [SqrtDiffusion.squaredHellinger_comm Q P] at hH
  nlinarith

end DiffusionLower.Backup
