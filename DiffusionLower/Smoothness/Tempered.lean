import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tempered families of time derivatives

Milestone M7.6e.  `Dense.loss` is a parametric integral over all of `ℝ^m`, so
`IsDominatedDerivFamily` asks for a dominating function at *every* order of
differentiation in the noise variance.  Term-wise differentiation of
`Dense.lossIntegrand` does not produce them: the likelihood weights carry
`1 / referenceDensity`, and the product rule turns that into negative powers of
the density that no Gaussian dominates.  The cancellation has to be kept, and
the bookkeeping that keeps it is the growth class of this file.

`Tempered w f` says that `f t x` is smooth in `t` on `(0,∞)` and that, on every
compact range of noise variances, each `t`-derivative obeys

  `‖∂ₜᵏ f t x‖ ≤ C e^{b‖x‖} w t x`

with constants depending on the order.  The exponential factor absorbs all
polynomial losses, so the class is closed under sums and products — the weights
multiply — and, trivially, under `∂ₜ`.  Two further closure properties carry
the whole argument:

* `Tempered.inv`: a positive function bounded *relative to itself* has an
  inverse bounded relative to *its* inverse.  This is what keeps the order of
  the pole at `referenceDensity` stable under differentiation.
* `Tempered.of_logDeriv`: a positive function whose logarithmic `t`-derivative
  is bounded is bounded relative to itself.  This is how the Gaussian kernel
  enters.
-/

open Set
open scoped ContDiff Topology RealInnerProductSpace

namespace DiffusionLower

/-! ### Iterated derivatives on an open set -/

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every iterated derivative of a smooth function is smooth on an open set. -/
theorem contDiffOn_iteratedDeriv {s : Set ℝ} (hs : IsOpen s) {f : ℝ → F}
    (hf : ContDiffOn ℝ ∞ f s) (k : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv k f) s := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ((contDiffOn_infty_iff_deriv_of_isOpen hs).1 ih).2

/-- On an open set, the next iterated derivative is the derivative of this
one. -/
theorem hasDerivAt_iteratedDeriv {s : Set ℝ} (hs : IsOpen s) {f : ℝ → F}
    (hf : ContDiffOn ℝ ∞ f s) {t : ℝ} (ht : t ∈ s) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  have h1 : DifferentiableOn ℝ (iteratedDeriv k f) s :=
    ((contDiffOn_infty_iff_deriv_of_isOpen hs).1 (contDiffOn_iteratedDeriv hs hf k)).1
  have h2 : DifferentiableAt ℝ (iteratedDeriv k f) t :=
    (h1 t ht).differentiableAt (hs.mem_nhds ht)
  rw [iteratedDeriv_succ]
  exact h2.hasDerivAt

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A Leibniz bound for one-variable iterated derivatives of a bilinear
expression, in the form the inductions below use: bounds valid up to order `k`
for both factors give a bound at order `k`. -/
theorem norm_iteratedDeriv_bilinear_le (B : E →L[ℝ] G →L[ℝ] F) (hB : ‖B‖ ≤ 1)
    {s : Set ℝ} (hs : IsOpen s) {f : ℝ → E} {g : ℝ → G}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) {t : ℝ} (ht : t ∈ s) {k : ℕ}
    {A C : ℝ} (hA : ∀ i ≤ k, ‖iteratedDeriv i f t‖ ≤ A)
    (hC : ∀ i ≤ k, ‖iteratedDeriv i g t‖ ≤ C) :
    ‖iteratedDeriv k (fun y => B (f y) (g y)) t‖ ≤ 2 ^ k * (A * C) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le k))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le k))
  have key := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hf hg hs.uniqueDiffOn ht
    (by simp : (k : WithTop ℕ∞) ≤ ∞) hB
  have hconvE : ∀ (j : ℕ) (u : ℝ → E),
      ‖iteratedFDerivWithin ℝ j u s t‖ = ‖iteratedDeriv j u t‖ := fun j u => by
    rw [iteratedFDerivWithin_of_isOpen j hs ht, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hconvG : ∀ (j : ℕ) (u : ℝ → G),
      ‖iteratedFDerivWithin ℝ j u s t‖ = ‖iteratedDeriv j u t‖ := fun j u => by
    rw [iteratedFDerivWithin_of_isOpen j hs ht, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hconvF : ‖iteratedFDerivWithin ℝ k (fun y => B (f y) (g y)) s t‖
      = ‖iteratedDeriv k (fun y => B (f y) (g y)) t‖ := by
    rw [iteratedFDerivWithin_of_isOpen k hs ht, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rw [hconvF] at key
  refine key.trans ?_
  have hsum : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f s t‖ *
          ‖iteratedFDerivWithin ℝ (k - i) g s t‖ ≤ (k.choose i : ℝ) * (A * C) := by
    intro i hi
    rw [hconvE i f, hconvG (k - i) g, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_mul (hA i (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))
      (hC (k - i) (Nat.sub_le k i)) (norm_nonneg _) hA0
  refine (Finset.sum_le_sum hsum).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_sum]
  exact_mod_cast (Nat.sum_range_choose k).le

end Calculus

/-! ### The growth class -/

variable {X : Type*} [NormedAddCommGroup X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f` is smooth in the noise variance and, on every compact range of
variances, each of its `t`-derivatives is bounded by `C e^{b‖x‖} w t x`. -/
structure Tempered (w : ℝ → X → ℝ) (f : ℝ → X → F) : Prop where
  smooth : ∀ x, ContDiffOn ℝ ∞ (fun t => f t x) (Ioi 0)
  weight_nonneg : ∀ t, 0 < t → ∀ x, 0 ≤ w t x
  bound : ∀ t₁ t₂ : ℝ, 0 < t₁ → ∀ k : ℕ, ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧
    ∀ t ∈ Icc t₁ t₂, ∀ x : X, ‖iteratedDeriv k (fun s => f s x) t‖ ≤
      C * Real.exp (b * ‖x‖) * w t x

/-- Enlarging the constants in a bound of the shape `C e^{b‖x‖} W`. -/
theorem tempered_bound_mono {C b C' b' W : ℝ} {x : X} (hC : 0 ≤ C) (hCC : C ≤ C')
    (hbb : b ≤ b') (hW : 0 ≤ W) :
    C * Real.exp (b * ‖x‖) * W ≤ C' * Real.exp (b' * ‖x‖) * W :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul hCC (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hbb (norm_nonneg x)))
      (Real.exp_pos _).le (hC.trans hCC)) hW

namespace Tempered

variable {w w' : ℝ → X → ℝ} {f g : ℝ → X → F}

theorem contDiffAt (h : Tempered w f) {t : ℝ} (ht : 0 < t) (x : X) :
    ContDiffAt ℝ ∞ (fun s => f s x) t :=
  (h.smooth x).contDiffAt (Ioi_mem_nhds ht)

theorem mem_Ioi_of_mem_Icc {t₁ t₂ t : ℝ} (ht₁ : 0 < t₁) (ht : t ∈ Icc t₁ t₂) : 0 < t :=
  lt_of_lt_of_le ht₁ ht.1

theorem hasDerivAt (h : Tempered w f) {t : ℝ} (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => f s x) (_root_.deriv (fun s => f s x) t) t :=
  DifferentiableAt.hasDerivAt ((h.contDiffAt ht x).differentiableAt (by simp))

/-- The same bounds, with one pair of constants for all orders up to `k`. -/
theorem boundUpTo (h : Tempered w f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (k : ℕ) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ i ≤ k, ∀ t ∈ Icc t₁ t₂, ∀ x : X,
      ‖iteratedDeriv i (fun s => f s x) t‖ ≤ C * Real.exp (b * ‖x‖) * w t x := by
  induction k with
  | zero =>
      obtain ⟨C, b, hC, hb, hbd⟩ := h.bound t₁ t₂ ht₁ 0
      exact ⟨C, b, hC, hb, fun i hi => by rw [Nat.le_zero.1 hi]; exact hbd⟩
  | succ k ih =>
      obtain ⟨C₁, b₁, hC₁, hb₁, h₁⟩ := ih
      obtain ⟨C₂, b₂, hC₂, hb₂, h₂⟩ := h.bound t₁ t₂ ht₁ (k + 1)
      refine ⟨max C₁ C₂, max b₁ b₂, le_max_of_le_left hC₁, le_max_of_le_left hb₁, ?_⟩
      intro i hi t ht x
      have hw : 0 ≤ w t x := h.weight_nonneg t (mem_Ioi_of_mem_Icc ht₁ ht) x
      rcases Nat.lt_or_ge i (k + 1) with hik | hik
      · exact (h₁ i (Nat.le_of_lt_succ hik) t ht x).trans
          (tempered_bound_mono hC₁ (le_max_left _ _) (le_max_left _ _) hw)
      · have : i = k + 1 := le_antisymm hi hik
        subst this
        exact (h₂ t ht x).trans
          (tempered_bound_mono hC₂ (le_max_right _ _) (le_max_right _ _) hw)

/-- Replacing the weight by one equal to it. -/
theorem congr_weight (h : Tempered w f) (hw : ∀ t x, w t x = w' t x) : Tempered w' f := by
  have hww : w = w' := funext fun t => funext fun x => hw t x
  exact hww ▸ h

/-- Enlarging the weight. -/
theorem mono (h : Tempered w f) (hww : ∀ t, 0 < t → ∀ x, w t x ≤ w' t x) : Tempered w' f where
  smooth := h.smooth
  weight_nonneg := fun t ht x => (h.weight_nonneg t ht x).trans (hww t ht x)
  bound := by
    intro t₁ t₂ ht₁ k
    obtain ⟨C, b, hC, hb, hbd⟩ := h.bound t₁ t₂ ht₁ k
    refine ⟨C, b, hC, hb, fun t ht x => (hbd t ht x).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hww t (mem_Ioi_of_mem_Icc ht₁ ht) x) (by positivity)

/-- Replacing the function by one that agrees at positive noise variances. -/
theorem congr (h : Tempered w f) (hfg : ∀ t, 0 < t → ∀ x, f t x = g t x) : Tempered w g where
  smooth := fun x => (h.smooth x).congr fun t ht => (hfg t ht x).symm
  weight_nonneg := h.weight_nonneg
  bound := by
    intro t₁ t₂ ht₁ k
    obtain ⟨C, b, hC, hb, hbd⟩ := h.bound t₁ t₂ ht₁ k
    refine ⟨C, b, hC, hb, fun t ht x => ?_⟩
    have ht0 : 0 < t := mem_Ioi_of_mem_Icc ht₁ ht
    have heq : (fun s => g s x) =ᶠ[nhds t] fun s => f s x := by
      filter_upwards [Ioi_mem_nhds ht0] with s hs using (hfg s hs x).symm
    rw [heq.iteratedDeriv_eq k]
    exact hbd t ht x

theorem add (hf : Tempered w f) (hg : Tempered w g) :
    Tempered w (fun t x => f t x + g t x) where
  smooth := fun x => (hf.smooth x).add (hg.smooth x)
  weight_nonneg := hf.weight_nonneg
  bound := by
    intro t₁ t₂ ht₁ k
    obtain ⟨C₁, b₁, hC₁, hb₁, h₁⟩ := hf.bound t₁ t₂ ht₁ k
    obtain ⟨C₂, b₂, hC₂, hb₂, h₂⟩ := hg.bound t₁ t₂ ht₁ k
    refine ⟨C₁ + C₂, max b₁ b₂, by linarith, le_max_of_le_left hb₁, fun t ht x => ?_⟩
    have ht0 : 0 < t := mem_Ioi_of_mem_Icc ht₁ ht
    have hw : 0 ≤ w t x := hf.weight_nonneg t ht0 x
    rw [iteratedDeriv_fun_add ((hf.contDiffAt ht0 x).of_le (by simp))
      ((hg.contDiffAt ht0 x).of_le (by simp))]
    refine (norm_add_le _ _).trans ?_
    have e₁ := (h₁ t ht x).trans
      (tempered_bound_mono hC₁ (le_refl C₁) (le_max_left b₁ b₂) hw)
    have e₂ := (h₂ t ht x).trans
      (tempered_bound_mono hC₂ (le_refl C₂) (le_max_right b₁ b₂) hw)
    have : C₁ * Real.exp (max b₁ b₂ * ‖x‖) * w t x +
        C₂ * Real.exp (max b₁ b₂ * ‖x‖) * w t x =
        (C₁ + C₂) * Real.exp (max b₁ b₂ * ‖x‖) * w t x := by ring
    linarith

theorem neg (hf : Tempered w f) : Tempered w (fun t x => -f t x) where
  smooth := fun x => (hf.smooth x).neg
  weight_nonneg := hf.weight_nonneg
  bound := by
    intro t₁ t₂ ht₁ k
    obtain ⟨C, b, hC, hb, hbd⟩ := hf.bound t₁ t₂ ht₁ k
    refine ⟨C, b, hC, hb, fun t ht x => ?_⟩
    rw [iteratedDeriv_fun_neg, norm_neg]
    exact hbd t ht x

theorem sub (hf : Tempered w f) (hg : Tempered w g) :
    Tempered w (fun t x => f t x - g t x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A function of `x` alone, bounded by `C e^{b‖x‖}`. -/
theorem of_timeIndep {φ : X → F} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hφ : ∀ x, ‖φ x‖ ≤ C * Real.exp (b * ‖x‖)) :
    Tempered (fun _ _ => (1 : ℝ)) (fun _ x => φ x) where
  smooth := fun _ => contDiffOn_const
  weight_nonneg := fun _ _ _ => zero_le_one
  bound := by
    intro t₁ t₂ _ht₁ k
    refine ⟨C, b, hC, hb, fun t _ x => ?_⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simpa using hφ x
    · have hz : iteratedDeriv k (fun _ : ℝ => φ x) t = 0 := by
        simp [iteratedDeriv_const, hk.ne']
      rw [hz, norm_zero, mul_one]
      positivity

theorem const (c : F) : Tempered (fun _ _ => (1 : ℝ)) (fun (_ : ℝ) (_ : X) => c) :=
  of_timeIndep (C := ‖c‖) (b := 0) (norm_nonneg c) le_rfl (fun _ => by simp)

/-- The `t`-derivative stays in the class, with the same weight. -/
theorem deriv (hf : Tempered w f) :
    Tempered w (fun t x => _root_.deriv (fun s => f s x) t) where
  smooth := fun x => ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 (hf.smooth x)).2
  weight_nonneg := hf.weight_nonneg
  bound := by
    intro t₁ t₂ ht₁ k
    obtain ⟨C, b, hC, hb, hbd⟩ := hf.bound t₁ t₂ ht₁ (k + 1)
    refine ⟨C, b, hC, hb, fun t ht x => ?_⟩
    have : iteratedDeriv k (fun s => _root_.deriv (fun r => f r x) s) t
        = iteratedDeriv (k + 1) (fun s => f s x) t := by
      rw [iteratedDeriv_succ']
    rw [this]
    exact hbd t ht x

end Tempered

/-! ### Products -/

namespace Tempered

variable {w w' : ℝ → X → ℝ}

/-- A bilinear expression in two tempered functions is tempered, with the
weights multiplied. -/
theorem bilinear {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] G →L[ℝ] F) (hB : ‖B‖ ≤ 1)
    {f : ℝ → X → E} {g : ℝ → X → G} (hf : Tempered w f) (hg : Tempered w' g)
    (hsmooth : ∀ x, ContDiffOn ℝ ∞ (fun t => B (f t x) (g t x)) (Ioi 0)) :
    Tempered (fun t x => w t x * w' t x) (fun t x => B (f t x) (g t x)) where
  smooth := hsmooth
  weight_nonneg := fun t ht x =>
    mul_nonneg (hf.weight_nonneg t ht x) (hg.weight_nonneg t ht x)
  bound := by
    intro t₁ t₂ ht₁ k
    obtain ⟨C₁, b₁, hC₁, hb₁, h₁⟩ := hf.boundUpTo ht₁ k
    obtain ⟨C₂, b₂, hC₂, hb₂, h₂⟩ := hg.boundUpTo ht₁ k
    refine ⟨2 ^ k * (C₁ * C₂), b₁ + b₂, by positivity, by linarith, fun t ht x => ?_⟩
    have ht0 : 0 < t := mem_Ioi_of_mem_Icc ht₁ ht
    have key := norm_iteratedDeriv_bilinear_le B hB isOpen_Ioi (hf.smooth x) (hg.smooth x)
      (show t ∈ Ioi (0 : ℝ) from ht0) (k := k)
      (A := C₁ * Real.exp (b₁ * ‖x‖) * w t x) (C := C₂ * Real.exp (b₂ * ‖x‖) * w' t x)
      (fun i hi => h₁ i hi t ht x) (fun i hi => h₂ i hi t ht x)
    refine key.trans (le_of_eq ?_)
    rw [add_mul, Real.exp_add]
    ring

theorem mul {f g : ℝ → X → ℝ} (hf : Tempered w f) (hg : Tempered w' g) :
    Tempered (fun t x => w t x * w' t x) (fun t x => f t x * g t x) := by
  have h := bilinear (X := X) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hf hg
    (fun x => (hf.smooth x).mul (hg.smooth x))
  exact h

theorem smul {f : ℝ → X → ℝ} {g : ℝ → X → F} (hf : Tempered w f) (hg : Tempered w' g) :
    Tempered (fun t x => w t x * w' t x) (fun t x => f t x • g t x) := by
  have h := bilinear (X := X) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)
    ContinuousLinearMap.opNorm_lsmul_le hf hg (fun x => (hf.smooth x).smul (hg.smooth x))
  exact h

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

theorem inner {f g : ℝ → X → F'} (hf : Tempered w f) (hg : Tempered w' g) :
    Tempered (fun t x => w t x * w' t x) (fun t x => ⟪f t x, g t x⟫) :=
  bilinear (innerSL ℝ) (norm_innerSL_le ℝ) hf hg
    (fun x => (hf.smooth x).inner ℝ (hg.smooth x))

/-- The squared norm of a tempered function, with the weight squared. -/
theorem normSq {f : ℝ → X → F'} (hf : Tempered w f) :
    Tempered (fun t x => w t x * w t x) (fun t x => ‖f t x‖ ^ 2) :=
  (hf.inner hf).congr fun t _ x => real_inner_self_eq_norm_sq (f t x)


/-! ### Inverses, logarithmic derivatives, and the time variable -/

variable {f g : ℝ → X → F}

/-- Comparing weights on each compact range of noise variances, which is all
the bounds see. -/
theorem mono' (h : Tempered w f) (hw' : ∀ t, 0 < t → ∀ x, 0 ≤ w' t x)
    (hww : ∀ t₁ t₂ : ℝ, 0 < t₁ → ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc t₁ t₂, ∀ x, w t x ≤ M * w' t x) :
    Tempered w' f where
  smooth := h.smooth
  weight_nonneg := hw'
  bound := by
    intro t₁ t₂ ht₁ k
    obtain ⟨C, b, hC, hb, hbd⟩ := h.bound t₁ t₂ ht₁ k
    obtain ⟨M, hM, hMb⟩ := hww t₁ t₂ ht₁
    refine ⟨C * M, b, by positivity, hb, fun t ht x => (hbd t ht x).trans ?_⟩
    have := hMb t ht x
    have hCe : (0 : ℝ) ≤ C * Real.exp (b * ‖x‖) := by positivity
    calc C * Real.exp (b * ‖x‖) * w t x ≤ C * Real.exp (b * ‖x‖) * (M * w' t x) :=
          mul_le_mul_of_nonneg_left this hCe
      _ = C * M * Real.exp (b * ‖x‖) * w' t x := by ring

/-- A positive function bounded relative to itself has an inverse bounded
relative to that inverse.  This is the step that keeps the order of the pole
at `referenceDensity` stable under differentiation. -/
theorem inv {f : ℝ → X → ℝ} (hpos : ∀ t, 0 < t → ∀ x, 0 < f t x) (hf : Tempered f f) :
    Tempered (fun t x => (f t x)⁻¹) (fun t x => (f t x)⁻¹) where
  smooth := fun x => (hf.smooth x).inv fun t ht => (hpos t ht x).ne'
  weight_nonneg := fun t ht x => (inv_pos.2 (hpos t ht x)).le
  bound := by
    intro t₁ t₂ ht₁ k
    suffices H : ∀ n : ℕ, ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ i ≤ n, ∀ t ∈ Icc t₁ t₂, ∀ x : X,
        ‖iteratedDeriv i (fun s => (f s x)⁻¹) t‖ ≤ C * Real.exp (b * ‖x‖) * (f t x)⁻¹ by
      obtain ⟨C, b, hC, hb, h⟩ := H k
      exact ⟨C, b, hC, hb, fun t ht x => h k le_rfl t ht x⟩
    intro n
    induction n with
    | zero =>
        refine ⟨1, 0, zero_le_one, le_rfl, fun i hi t ht x => ?_⟩
        have hp := hpos t (mem_Ioi_of_mem_Icc ht₁ ht) x
        rw [Nat.le_zero.1 hi, iteratedDeriv_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
        simp
    | succ n ih =>
        obtain ⟨C₁, b₁, hC₁, hb₁, h₁⟩ := ih
        obtain ⟨C₂, b₂, hC₂, hb₂, h₂⟩ := hf.boundUpTo ht₁ (n + 1)
        refine ⟨max C₁ (2 ^ (n + 1) * (C₁ * C₂)), b₁ + b₂, le_max_of_le_left hC₁,
          by linarith, fun i hi t ht x => ?_⟩
        have ht0 : 0 < t := mem_Ioi_of_mem_Icc ht₁ ht
        have hp := hpos t ht0 x
        have hinv : (0 : ℝ) ≤ (f t x)⁻¹ := (inv_pos.2 hp).le
        rcases Nat.lt_or_ge i (n + 1) with hik | hik
        · exact (h₁ i (Nat.le_of_lt_succ hik) t ht x).trans
            (tempered_bound_mono hC₁ (le_max_left _ _) (by linarith) hinv)
        · have hieq : i = n + 1 := le_antisymm hi hik
          subst hieq
          have hcdu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun s => (f s x)⁻¹) t :=
            ContDiffAt.of_le (((hf.smooth x).inv fun s hs => (hpos s hs x).ne').contDiffAt
              (Ioi_mem_nhds ht0)) (by simp)
          have hcdF : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun s => f s x) t :=
            (hf.contDiffAt ht0 x).of_le (by simp)
          have hzero : iteratedDeriv (n + 1) (fun s => (f s x)⁻¹ * f s x) t = 0 := by
            have heq : (fun s => (f s x)⁻¹ * f s x) =ᶠ[nhds t] fun _ => (1 : ℝ) := by
              filter_upwards [Ioi_mem_nhds ht0] with s hs
              exact inv_mul_cancel₀ (hpos s hs x).ne'
            rw [heq.iteratedDeriv_eq (n + 1)]
            simp [iteratedDeriv_const]
          rw [iteratedDeriv_fun_mul hcdu hcdF, Finset.sum_range_succ] at hzero
          simp only [Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one,
            one_mul] at hzero
          have hid : iteratedDeriv (n + 1) (fun s => (f s x)⁻¹) t * f t x
              = -∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) *
                  iteratedDeriv j (fun s => (f s x)⁻¹) t *
                  iteratedDeriv (n + 1 - j) (fun s => f s x) t := by linarith
          have hsum : |∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) *
                iteratedDeriv j (fun s => (f s x)⁻¹) t *
                iteratedDeriv (n + 1 - j) (fun s => f s x) t|
              ≤ 2 ^ (n + 1) * (C₁ * C₂) * Real.exp ((b₁ + b₂) * ‖x‖) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm : ∀ j ∈ Finset.range (n + 1),
                |((n + 1).choose j : ℝ) * iteratedDeriv j (fun s => (f s x)⁻¹) t *
                    iteratedDeriv (n + 1 - j) (fun s => f s x) t|
                ≤ ((n + 1).choose j : ℝ) * ((C₁ * Real.exp (b₁ * ‖x‖) * (f t x)⁻¹) *
                    (C₂ * Real.exp (b₂ * ‖x‖) * f t x)) := by
              intro j hj
              have e1 := h₁ j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) t ht x
              have e2 := h₂ (n + 1 - j) (Nat.sub_le _ _) t ht x
              rw [Real.norm_eq_abs] at e1 e2
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
            refine (Finset.sum_le_sum hterm).trans ?_
            rw [← Finset.sum_mul]
            have hcs : (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ)) ≤ 2 ^ (n + 1) := by
              have hsub : (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ))
                  ≤ ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (show Finset.range (n + 1) ⊆ Finset.range (n + 2) from
                    Finset.range_subset_range.2 (by omega)) fun j _ _ => Nat.cast_nonneg _
              refine hsub.trans (le_of_eq ?_)
              rw [← Nat.cast_sum]
              exact_mod_cast Nat.sum_range_choose (n + 1)
            have hmul : (C₁ * Real.exp (b₁ * ‖x‖) * (f t x)⁻¹) *
                (C₂ * Real.exp (b₂ * ‖x‖) * f t x) = C₁ * C₂ * Real.exp ((b₁ + b₂) * ‖x‖) := by
              rw [add_mul, Real.exp_add]
              field_simp
            rw [hmul]
            refine mul_le_mul_of_nonneg_right hcs (by positivity) |>.trans (le_of_eq ?_)
            ring
          have habs : |iteratedDeriv (n + 1) (fun s => (f s x)⁻¹) t| * f t x
              ≤ 2 ^ (n + 1) * (C₁ * C₂) * Real.exp ((b₁ + b₂) * ‖x‖) := by
            rw [← abs_of_pos hp, ← abs_mul, hid, abs_neg]
            exact hsum
          rw [Real.norm_eq_abs]
          have h' := (le_div_iff₀ hp).2 habs
          rw [div_eq_mul_inv] at h'
          exact h'.trans (tempered_bound_mono (by positivity) (le_max_right _ _) le_rfl hinv)

/-- A positive function whose logarithmic `t`-derivative is bounded is bounded
relative to itself.  This is how the Gaussian kernel enters the class. -/
theorem of_logDeriv {f g : ℝ → X → ℝ}
    (hsmooth : ∀ x, ContDiffOn ℝ ∞ (fun t => f t x) (Ioi 0))
    (hpos : ∀ t, 0 < t → ∀ x, 0 < f t x)
    (hd : ∀ t, 0 < t → ∀ x, _root_.deriv (fun s => f s x) t = f t x * g t x)
    (hg : Tempered (fun _ _ => (1 : ℝ)) g) : Tempered f f where
  smooth := hsmooth
  weight_nonneg := fun t ht x => (hpos t ht x).le
  bound := by
    intro t₁ t₂ ht₁ k
    suffices H : ∀ n : ℕ, ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ i ≤ n, ∀ t ∈ Icc t₁ t₂, ∀ x : X,
        ‖iteratedDeriv i (fun s => f s x) t‖ ≤ C * Real.exp (b * ‖x‖) * f t x by
      obtain ⟨C, b, hC, hb, h⟩ := H k
      exact ⟨C, b, hC, hb, fun t ht x => h k le_rfl t ht x⟩
    intro n
    induction n with
    | zero =>
        refine ⟨1, 0, zero_le_one, le_rfl, fun i hi t ht x => ?_⟩
        have hp := hpos t (mem_Ioi_of_mem_Icc ht₁ ht) x
        rw [Nat.le_zero.1 hi, iteratedDeriv_zero, Real.norm_eq_abs, abs_of_pos hp]
        simp
    | succ n ih =>
        obtain ⟨C₁, b₁, hC₁, hb₁, h₁⟩ := ih
        obtain ⟨C₂, b₂, hC₂, hb₂, h₂⟩ := hg.boundUpTo ht₁ n
        refine ⟨max C₁ (2 ^ n * (C₁ * C₂)), b₁ + b₂, le_max_of_le_left hC₁,
          by linarith, fun i hi t ht x => ?_⟩
        have ht0 : 0 < t := mem_Ioi_of_mem_Icc ht₁ ht
        have hp := hpos t ht0 x
        rcases Nat.lt_or_ge i (n + 1) with hik | hik
        · exact (h₁ i (Nat.le_of_lt_succ hik) t ht x).trans
            (tempered_bound_mono hC₁ (le_max_left _ _) (by linarith) hp.le)
        · have hieq : i = n + 1 := le_antisymm hi hik
          subst hieq
          have hstep : iteratedDeriv (n + 1) (fun s => f s x) t
              = iteratedDeriv n (fun s => f s x * g s x) t := by
            rw [iteratedDeriv_succ']
            refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
            filter_upwards [Ioi_mem_nhds ht0] with s hs using hd s hs x
          rw [hstep]
          have key := norm_iteratedDeriv_bilinear_le (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) isOpen_Ioi (hsmooth x) (hg.smooth x)
            (show t ∈ Ioi (0 : ℝ) from ht0) (k := n)
            (A := C₁ * Real.exp (b₁ * ‖x‖) * f t x) (C := C₂ * Real.exp (b₂ * ‖x‖) * 1)
            (fun j hj => h₁ j hj t ht x) (fun j hj => h₂ j hj t ht x)
          refine key.trans ?_
          have heq : 2 ^ n * (C₁ * Real.exp (b₁ * ‖x‖) * f t x * (C₂ * Real.exp (b₂ * ‖x‖) * 1))
              = 2 ^ n * (C₁ * C₂) * Real.exp ((b₁ + b₂) * ‖x‖) * f t x := by
            rw [add_mul, Real.exp_add]; ring
          rw [heq]
          exact tempered_bound_mono (by positivity) (le_max_right _ _) le_rfl hp.le

/-- The noise variance itself, bounded relative to itself. -/
theorem time : Tempered (fun t (_ : X) => t) (fun t (_ : X) => t) where
  smooth := fun _ => contDiffOn_id
  weight_nonneg := fun _ ht _ => ht.le
  bound := by
    intro t₁ t₂ ht₁ k
    refine ⟨max 1 t₁⁻¹, 0, le_max_of_le_left zero_le_one, le_rfl, fun t ht x => ?_⟩
    have ht0 : 0 < t := mem_Ioi_of_mem_Icc ht₁ ht
    have h1 : (1 : ℝ) ≤ max 1 t₁⁻¹ := le_max_left _ _
    have hM : (0 : ℝ) ≤ max 1 t₁⁻¹ := le_trans zero_le_one h1
    rw [iteratedDeriv_fun_id, zero_mul, Real.exp_zero, mul_one]
    rcases eq_or_ne k 0 with hk | hk
    · subst hk
      have hif : (if (0 : ℕ) = 0 then t else if (0 : ℕ) = 1 then (1 : ℝ) else 0) = t := by simp
      rw [hif, Real.norm_eq_abs, abs_of_pos ht0]
      nlinarith
    · rcases eq_or_ne k 1 with hk1 | hk1
      · subst hk1
        have hif : (if (1 : ℕ) = 0 then t else if (1 : ℕ) = 1 then (1 : ℝ) else 0) = 1 := by simp
        rw [hif, Real.norm_eq_abs, abs_one]
        have hmul : t₁⁻¹ * t₁ ≤ max 1 t₁⁻¹ * t :=
          mul_le_mul (le_max_right _ _) ht.1 ht₁.le hM
        rw [inv_mul_cancel₀ ht₁.ne'] at hmul
        exact hmul
      · have hif : (if k = 0 then t else if k = 1 then (1 : ℝ) else 0) = 0 := by simp [hk, hk1]
        rw [hif, norm_zero]
        positivity

/-- The reciprocal of the noise variance is bounded on compact ranges. -/
theorem inv_time : Tempered (fun _ (_ : X) => (1 : ℝ)) (fun t (_ : X) => t⁻¹) := by
  refine (time (X := X).inv (fun t ht _ => ht)).mono' (fun _ _ _ => zero_le_one) ?_
  intro t₁ t₂ ht₁
  refine ⟨t₁⁻¹, by positivity, fun t ht x => ?_⟩
  rw [mul_one]
  exact inv_anti₀ ht₁ ht.1

/-- Comparing weights up to an exponential factor, which the class absorbs. -/
theorem mono_exp (h : Tempered w f) (hw' : ∀ t, 0 < t → ∀ x, 0 ≤ w' t x)
    (hww : ∀ t₁ t₂ : ℝ, 0 < t₁ → ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ t ∈ Icc t₁ t₂, ∀ x,
      w t x ≤ M * Real.exp (B * ‖x‖) * w' t x) : Tempered w' f where
  smooth := h.smooth
  weight_nonneg := hw'
  bound := by
    intro t₁ t₂ ht₁ k
    obtain ⟨C, b, hC, hb, hbd⟩ := h.bound t₁ t₂ ht₁ k
    obtain ⟨M, B, hM, hB, hMb⟩ := hww t₁ t₂ ht₁
    refine ⟨C * M, b + B, by positivity, by linarith, fun t ht x => (hbd t ht x).trans ?_⟩
    have hCe : (0 : ℝ) ≤ C * Real.exp (b * ‖x‖) := by positivity
    calc C * Real.exp (b * ‖x‖) * w t x
        ≤ C * Real.exp (b * ‖x‖) * (M * Real.exp (B * ‖x‖) * w' t x) :=
          mul_le_mul_of_nonneg_left (hMb t ht x) hCe
      _ = C * M * Real.exp ((b + B) * ‖x‖) * w' t x := by
          rw [add_mul, Real.exp_add]; ring

/-- The zero function. -/
theorem zero (hw : ∀ t, 0 < t → ∀ x, 0 ≤ w t x) :
    Tempered w (fun (_ : ℝ) (_ : X) => (0 : F)) where
  smooth := fun _ => contDiffOn_const
  weight_nonneg := hw
  bound := by
    intro t₁ t₂ _ k
    refine ⟨0, 0, le_rfl, le_rfl, fun t ht x => ?_⟩
    have hz : iteratedDeriv k (fun _ : ℝ => (0 : F)) t = 0 := by simp
    rw [hz, norm_zero, zero_mul, zero_mul]

/-- Finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {F' : ι → ℝ → X → F} (hw : ∀ t, 0 < t → ∀ x, 0 ≤ w t x)
    (h : ∀ i ∈ s, Tempered w (F' i)) : Tempered w (fun t x => ∑ i ∈ s, F' i t x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Tempered.zero (F := F) hw
  | insert a s ha ih =>
      have hmem : ∀ i ∈ s, Tempered w (F' i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have hsum := ih hmem
      have hterm := h a (Finset.mem_insert_self a s)
      refine (hterm.add hsum).congr fun t _ x => ?_
      rw [Finset.sum_insert ha]

/-- **A family closed under `∂ₜ` up to bounded coefficients is tempered.**
Each `u j` is bounded, and differentiating `u j` in `t` produces `u (j+1)` and
`u j` again, times a tempered factor.  This is the shape of the derivatives of
the suppression factor of `Dense.removedNumerator`, where the support of the
cutoff makes every member of the family bounded. -/
theorem of_family {u : ℕ → ℝ → X → ℝ} {g : ℝ → X → ℝ}
    (hsmooth : ∀ (j : ℕ) (x : X), ContDiffOn ℝ ∞ (fun t => u j t x) (Ioi 0))
    (hbdd : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t, 0 < t → ∀ x, ‖u j t x‖ ≤ M)
    (hd : ∀ (j : ℕ) (t : ℝ), 0 < t → ∀ x : X,
      _root_.deriv (fun s => u j s x) t = (u (j + 1) t x + (j : ℝ) * u j t x) * g t x)
    (hg : Tempered (fun _ _ => (1 : ℝ)) g) (j : ℕ) :
    Tempered (fun _ (_ : X) => (1 : ℝ)) (u j) where
  smooth := hsmooth j
  weight_nonneg := fun _ _ _ => zero_le_one
  bound := by
    intro t₁ t₂ ht₁ k
    suffices H : ∀ n : ℕ, ∀ i : ℕ, ∃ C b : ℝ, 0 ≤ C ∧ 0 ≤ b ∧ ∀ l ≤ n, ∀ t ∈ Icc t₁ t₂,
        ∀ x : X, ‖iteratedDeriv l (fun s => u i s x) t‖ ≤ C * Real.exp (b * ‖x‖) by
      obtain ⟨C, b, hC, hb, h⟩ := H k j
      exact ⟨C, b, hC, hb, fun t ht x => by simpa using h k le_rfl t ht x⟩
    intro n
    induction n with
    | zero =>
        intro i
        obtain ⟨M, hM, hbd⟩ := hbdd i
        refine ⟨M, 0, hM, le_rfl, fun l hl t ht x => ?_⟩
        rw [Nat.le_zero.1 hl, iteratedDeriv_zero, zero_mul, Real.exp_zero, mul_one]
        exact hbd t (mem_Ioi_of_mem_Icc ht₁ ht) x
    | succ n ih =>
        intro i
        obtain ⟨C₁, b₁, hC₁, hb₁, h₁⟩ := ih (i + 1)
        obtain ⟨C₂, b₂, hC₂, hb₂, h₂⟩ := ih i
        obtain ⟨C₃, b₃, hC₃, hb₃, h₃⟩ := hg.boundUpTo ht₁ n
        refine ⟨max C₂ (2 ^ n * ((C₁ + i * C₂) * C₃)), max b₁ b₂ + b₃, le_max_of_le_left hC₂,
          by positivity, fun l hl t ht x => ?_⟩
        have ht0 : 0 < t := mem_Ioi_of_mem_Icc ht₁ ht
        rcases Nat.lt_or_ge l (n + 1) with hln | hln
        · refine (h₂ l (Nat.le_of_lt_succ hln) t ht x).trans ?_
          have hb₂' : b₂ ≤ max b₁ b₂ + b₃ := by
            have := le_max_right b₁ b₂; linarith
          have hC₂' : C₂ ≤ max C₂ (2 ^ n * ((C₁ + i * C₂) * C₃)) := le_max_left _ _
          exact mul_le_mul hC₂'
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hb₂' (norm_nonneg x)))
            (Real.exp_pos _).le (le_trans hC₂ hC₂')
        · have hleq : l = n + 1 := le_antisymm hl hln
          subst hleq
          -- the derivative of `u i` is `(u (i+1) + i • u i) * g`
          have hstep : iteratedDeriv (n + 1) (fun s => u i s x) t
              = iteratedDeriv n (fun s => (u (i + 1) s x + (i : ℝ) * u i s x) * g s x) t := by
            rw [iteratedDeriv_succ']
            refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
            filter_upwards [Ioi_mem_nhds ht0] with s hs using hd i s hs x
          rw [hstep]
          have hvsmooth : ContDiffOn ℝ ∞
              (fun s => u (i + 1) s x + (i : ℝ) * u i s x) (Ioi 0) :=
            (hsmooth (i + 1) x).add (contDiffOn_const.mul (hsmooth i x))
          have hvbd : ∀ l ≤ n, ‖iteratedDeriv l (fun s => u (i + 1) s x + (i : ℝ) * u i s x) t‖
              ≤ (C₁ + i * C₂) * Real.exp (max b₁ b₂ * ‖x‖) := by
            intro l hl
            have hcd1 : ContDiffAt ℝ (l : WithTop ℕ∞) (fun s => u (i + 1) s x) t :=
              ((hsmooth (i + 1) x).contDiffAt (Ioi_mem_nhds ht0)).of_le (by simp)
            have hcd2 : ContDiffAt ℝ (l : WithTop ℕ∞) (fun s => (i : ℝ) * u i s x) t :=
              ((contDiffOn_const.mul (hsmooth i x)).contDiffAt (Ioi_mem_nhds ht0)).of_le (by simp)
            rw [iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_const_mul_field]
            refine (norm_add_le _ _).trans ?_
            have e₁ := h₁ l hl t ht x
            have e₂ := h₂ l hl t ht x
            have hmono₁ : Real.exp (b₁ * ‖x‖) ≤ Real.exp (max b₁ b₂ * ‖x‖) :=
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
            have hmono₂ : Real.exp (b₂ * ‖x‖) ≤ Real.exp (max b₁ b₂ * ‖x‖) :=
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
            have hn₁ : ‖iteratedDeriv l (fun s => u (i + 1) s x) t‖
                ≤ C₁ * Real.exp (max b₁ b₂ * ‖x‖) := by
              refine e₁.trans ?_
              exact mul_le_mul_of_nonneg_left hmono₁ hC₁
            have hn₂ : ‖(i : ℝ) * iteratedDeriv l (fun s => u i s x) t‖
                ≤ (i : ℝ) * (C₂ * Real.exp (max b₁ b₂ * ‖x‖)) := by
              rw [norm_mul, Real.norm_natCast]
              refine mul_le_mul_of_nonneg_left (e₂.trans ?_) (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_left hmono₂ hC₂
            calc ‖iteratedDeriv l (fun s => u (i + 1) s x) t‖ +
                  ‖(i : ℝ) * iteratedDeriv l (fun s => u i s x) t‖
                ≤ C₁ * Real.exp (max b₁ b₂ * ‖x‖) +
                    (i : ℝ) * (C₂ * Real.exp (max b₁ b₂ * ‖x‖)) := add_le_add hn₁ hn₂
              _ = (C₁ + i * C₂) * Real.exp (max b₁ b₂ * ‖x‖) := by ring
          have key := norm_iteratedDeriv_bilinear_le (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) isOpen_Ioi hvsmooth (hg.smooth x)
            (show t ∈ Ioi (0 : ℝ) from ht0) (k := n)
            (A := (C₁ + i * C₂) * Real.exp (max b₁ b₂ * ‖x‖))
            (C := C₃ * Real.exp (b₃ * ‖x‖) * 1) hvbd (fun l hl => h₃ l hl t ht x)
          refine key.trans ?_
          have heq : 2 ^ n * ((C₁ + i * C₂) * Real.exp (max b₁ b₂ * ‖x‖) *
                (C₃ * Real.exp (b₃ * ‖x‖) * 1))
              = 2 ^ n * ((C₁ + i * C₂) * C₃) * Real.exp ((max b₁ b₂ + b₃) * ‖x‖) := by
            rw [show (max b₁ b₂ + b₃) * ‖x‖ = max b₁ b₂ * ‖x‖ + b₃ * ‖x‖ from by ring,
              Real.exp_add]
            ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (le_max_right C₂ _) (Real.exp_pos _).le

end Tempered

end DiffusionLower
