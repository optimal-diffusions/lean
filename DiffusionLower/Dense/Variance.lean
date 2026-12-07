import DiffusionLower.Dense.External.EfronStein.BoundedEfronStein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite-product replacement variance

The law in these statements is the actual independent product of the word law.
Genuine boundedness supplies square integrability before variance is used.
The underlying Efron–Stein proof is an attributed compatible upstream port.
-/

namespace DiffusionLower.Dense

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]

omit [DecidableEq ι] in
/-- A measurable globally bounded finite-book loss is genuinely square integrable. -/
theorem bounded_book_memLp_two {f : (ι → α) → ℝ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ v, |f v| ≤ C) :
    MemLp f 2 (Measure.pi (fun _ : ι => μ)) :=
  External.EfronStein.bounded_memLp_two hf C hC

/-- Efron–Stein on the actual iid finite-word law, with its replacement integral. -/
theorem variance_le_sum_replacement_integral {f : (ι → α) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v, |f v| ≤ C) :
    variance f (Measure.pi (fun _ : ι => μ)) ≤
      ∑ i : ι, ∫ z : (ι → α) × (ι → α),
        (f (Function.update z.1 i (z.2 i)) - f z.1)^2
        ∂(Measure.pi (fun _ : ι => μ)).prod (Measure.pi (fun _ : ι => μ)) :=
  External.EfronStein.bounded_efron_stein μ hf hC0 hC

/-- Pointwise one-word replacement bounds imply variance under the actual product
law. The global bound is used to establish genuine square integrability. -/
theorem variance_le_sum_sq_replacement {f : (ι → α) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v, |f v| ≤ C)
    (c : ι → ℝ)
    (hc : ∀ (v : ι → α) (i : ι) (y : α),
      |f (Function.update v i y) - f v| ≤ c i) :
    variance f (Measure.pi (fun _ : ι => μ)) ≤ ∑ i : ι, (c i)^2 := by
  apply (variance_le_sum_replacement_integral μ hf hC0 hC).trans
  apply Finset.sum_le_sum
  intro i _
  let P := (Measure.pi (fun _ : ι => μ)).prod (Measure.pi (fun _ : ι => μ))
  let G := fun z : (ι → α) × (ι → α) =>
    (f (Function.update z.1 i (z.2 i)) - f z.1)^2
  have hGm : Measurable G := by dsimp [G]; fun_prop
  have hGb : ∀ z, |G z| ≤ (2*C)^2 := by
    intro z
    have hb : |f (Function.update z.1 i (z.2 i)) - f z.1| ≤ 2*C :=
      (abs_sub _ _).trans (by linarith [hC (Function.update z.1 i (z.2 i)), hC z.1])
    dsimp [G]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_le.mp hb]
  have hGi : Integrable G P :=
    (External.EfronStein.bounded_memLp_two hGm ((2*C)^2) hGb).integrable (by norm_num)
  have hle : ∀ z, G z ≤ (c i)^2 := by
    intro z
    have hb := hc z.1 i (z.2 i)
    dsimp [G]
    nlinarith [abs_le.mp hb]
  have hi := integral_mono hGi (integrable_const ((c i)^2) :
    Integrable (fun _ : (ι → α) × (ι → α) => (c i)^2) P) hle
  simpa [P, G] using hi

section Perspective

/-- The scalar quadratic perspective has the source's derivative bound on its cone.
The proof is the supporting-line inequality obtained by completing a square. -/
private theorem quadratic_div_sub_le {a b l k R : ℝ}
    (hl : 0 < l) (hk : 0 < k) (hR : 0 ≤ R) (ha0 : 0 ≤ a)
    (ha : a ≤ R*l) :
    a^2/l - b^2/k ≤ 2*R*|a-b| + R^2*|l-k| := by
  have hl0 : l ≠ 0 := ne_of_gt hl
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hsupport : a^2/l - b^2/k ≤ 2*(a/l)*(a-b) - (a/l)^2*(l-k) := by
    have hsq : 0 ≤ (a*k-b*l)^2/(l^2*k) := by positivity
    have he : 2*(a/l)*(a-b) - (a/l)^2*(l-k) - (a^2/l-b^2/k) =
        (a*k-b*l)^2/(l^2*k) := by
      field_simp [hl0, hk0]
      ring
    rw [← he] at hsq
    linarith
  have har : a/l ≤ R := (div_le_iff₀ hl).2 ha
  have ha0' : 0 ≤ a/l := div_nonneg ha0 hl.le
  have hcoef : (a/l)^2 ≤ R^2 := by nlinarith
  have hfirst : 2*(a/l)*(a-b) ≤ 2*R*|a-b| := by
    calc
      _ ≤ 2*(a/l)*|a-b| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ 2*R*|a-b| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hsecond : -(a/l)^2*(l-k) ≤ R^2*|l-k| := by
    calc
      _ = (a/l)^2*(-(l-k)) := by ring
      _ ≤ (a/l)^2*|l-k| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)
      _ ≤ R^2*|l-k| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
  linarith

/-- An algebraic substitute for integrating the perspective's derivative along
its cone. Both positive denominators and the true cone bounds are required. -/
theorem abs_quadratic_div_sub_le {a b l k R : ℝ}
    (hl : 0 < l) (hk : 0 < k) (hR : 0 ≤ R)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ R*l) (hb : b ≤ R*k) :
    |a^2/l-b^2/k| ≤ 2*R*|a-b| + R^2*|l-k| := by
  apply abs_le.mpr
  constructor
  · have h := quadratic_div_sub_le (b := a) hk hl hR hb0 hb
    rw [abs_sub_comm b a, abs_sub_comm k l] at h
    linarith
  · exact quadratic_div_sub_le hl hk hR ha0 ha

/-- The quadratic-over-linear integrand is Lipschitz on the actual aggregate cone. -/
theorem abs_norm_sq_div_sub_le {E : Type*} [NormedAddCommGroup E]
    {V V' : E} {l k R : ℝ} (hl : 0 < l) (hk : 0 < k) (hR : 0 ≤ R)
    (hV : ‖V‖ ≤ R*l) (hV' : ‖V'‖ ≤ R*k) :
    |‖V‖^2/l-‖V'‖^2/k| ≤ 2*R*‖V-V'‖ + R^2*|l-k| := by
  apply (abs_quadratic_div_sub_le hl hk hR (norm_nonneg V) (norm_nonneg V')
    hV hV').trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le V V') (by positivity : 0 ≤ 2*R)) le_rfl

/-- The source's scaled integrand bound, including `ω = 0` without division by ω. -/
theorem abs_scaled_norm_sq_div_sub_le {E : Type*} [NormedAddCommGroup E]
    {V V' : E} {l k R ω d : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hR : 0 ≤ R) (hω : 0 ≤ ω) (hd : 0 < d)
    (hV : ω*‖V‖ ≤ R*l) (hV' : ω*‖V'‖ ≤ R*k) :
    |ω^2*‖V‖^2/(d*l)-ω^2*‖V'‖^2/(d*k)| ≤
      (2*ω*R*‖V-V'‖ + R^2*|l-k|)/d := by
  have h := abs_quadratic_div_sub_le hl hk hR
    (mul_nonneg hω (norm_nonneg V)) (mul_nonneg hω (norm_nonneg V')) hV hV'
  have hn : |ω*‖V‖-ω*‖V'‖| ≤ ω*‖V-V'‖ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hω]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le V V') hω
  have hbound : |(ω*‖V‖)^2/l-(ω*‖V'‖)^2/k| ≤
      2*ω*R*‖V-V'‖ + R^2*|l-k| := by
    apply h.trans
    nlinarith [mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0:ℝ)≤2) hR)]
  have he : ω^2*‖V‖^2/(d*l)-ω^2*‖V'‖^2/(d*k) =
      ((ω*‖V‖)^2/l-(ω*‖V'‖)^2/k)/d := by
    field_simp [ne_of_gt hl, ne_of_gt hk, ne_of_gt hd]
  rw [he, abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right hbound hd.le

/-- One-word aggregate changes give the manuscript's factor-three pointwise
replacement bound before integration against the reference noisy density. -/
theorem abs_scaled_loss_integrand_sub_le {E : Type*} [NormedAddCommGroup E]
    {V V' : E} {l k R ω d S : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hR : 0 ≤ R) (hω : 0 ≤ ω) (hd : 0 < d)
    (hV : ω*‖V‖ ≤ R*l) (hV' : ω*‖V'‖ ≤ R*k)
    (hchangeV : ‖V-V'‖ ≤ R*S) (hchangeΛ : |l-k| ≤ ω*S) :
    |ω^2*‖V‖^2/(d*l)-ω^2*‖V'‖^2/(d*k)| ≤ 3*ω*R^2*S/d := by
  apply (abs_scaled_norm_sq_div_sub_le hl hk hR hω hd hV hV').trans
  apply (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hchangeV (by positivity : 0 ≤ 2*ω*R))
    (mul_le_mul_of_nonneg_left hchangeΛ (sq_nonneg R))) hd.le).trans_eq
  ring

end Perspective

end DiffusionLower.Dense
