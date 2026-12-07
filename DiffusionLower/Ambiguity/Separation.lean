import DiffusionLower.Ambiguity.GaussianDecoder
import SqrtDiffusion.Probability.MeanHellinger
import SqrtDiffusion.Probability.TotalVariationDensity

/-!
# Terminal decoder geometry and rare-mass Hellinger separation

The nearest-atom decoder resolves ties by the fixed order of the finite
carrier. Its cells are measurable. The Hellinger comparison below uses the
decoder's second moment, retaining the rare mass rather than squaring it.
-/

open MeasureTheory

namespace DiffusionLower.Ambiguity

section Decoder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- The Voronoi cell of an atom, with earlier indices taking boundary ties. -/
def nearestCell (a : ι → ℝ) (i : ι) (x : ℝ) : Prop :=
  (∀ j, |x - a i| ≤ |x - a j|) ∧ (∀ j, j < i → |x - a i| < |x - a j|)

theorem exists_nearestCell (a : ι → ℝ) (x : ℝ) : ∃ i, nearestCell a i x := by
  obtain ⟨i, _, hi⟩ := Set.exists_min_image Set.univ (fun i => |x - a i|)
    Set.finite_univ Set.univ_nonempty
  let s : Set ι := {i | ∀ j, |x - a i| ≤ |x - a j|}
  have hsi : i ∈ s := fun j => hi j (Set.mem_univ _)
  obtain ⟨k, hk, hkle⟩ := Set.exists_min_image s id (Set.toFinite s) ⟨i, hsi⟩
  refine ⟨k, hk, ?_⟩
  intro j hj
  refine lt_of_le_of_ne (hk j) ?_
  intro heq
  have hjs : j ∈ s := by intro l; rw [← heq]; exact hk l
  exact (not_le_of_gt hj) (hkle j hjs)

omit [Fintype ι] [Nonempty ι] in
theorem nearestCell_unique {a : ι → ℝ} {i j : ι} {x : ℝ}
    (hi : nearestCell a i x) (hj : nearestCell a j x) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge (hi.1 j)) (hj.2 i h))
  · exact h
  · exact False.elim ((not_lt_of_ge (hj.1 i)) (hi.2 j h))

/-- The actual nearest atom. -/
noncomputable def nearestAtom (a : ι → ℝ) (x : ℝ) : ι :=
  Classical.choose (exists_nearestCell a x)

theorem nearestAtom_spec (a : ι → ℝ) (x : ℝ) : nearestCell a (nearestAtom a x) x :=
  Classical.choose_spec (exists_nearestCell a x)

theorem nearestAtom_eq_iff (a : ι → ℝ) (x : ℝ) (i : ι) :
    nearestAtom a x = i ↔ nearestCell a i x := by
  constructor
  · intro h; simpa only [← h] using nearestAtom_spec a x
  · intro h; exact nearestCell_unique (nearestAtom_spec a x) h

omit [Nonempty ι] in
theorem measurableSet_nearestCell (a : ι → ℝ) (i : ι) :
    MeasurableSet {x | nearestCell a i x} := by
  simp only [nearestCell, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop))

/-- The nearest-atom decoder is measurable for any finite scalar atom family. -/
theorem measurable_nearestAtom [MeasurableSpace ι] (a : ι → ℝ) :
    Measurable (nearestAtom a) := by
  apply measurable_to_countable'
  intro i
  convert measurableSet_nearestCell a i using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, nearestAtom_eq_iff]

/-- A perturbation smaller than half the minimum atom spacing is decoded
correctly; the strict radius removes all boundary ties. -/
theorem nearestAtom_eq_of_close (a : ι → ℝ) (i : ι) {r x : ℝ}
    (hsep : ∀ j, j ≠ i → 2 * r ≤ |a j - a i|) (hx : |x - a i| < r) :
    nearestAtom a x = i := by
  apply (nearestAtom_eq_iff a x i).2
  have hdist : ∀ j, j ≠ i → |x - a i| < |x - a j| := by
    intro j hj
    have htri := abs_sub_le (a j) x (a i)
    rw [abs_sub_comm (a j) x] at htri
    have hs := hsep j hj
    linarith
  constructor
  · intro j; by_cases hj : j = i
    · simp [hj]
    · exact (hdist j hj).le
  · intro j hj; exact hdist j (ne_of_lt hj)

/-- Scalar decoder returning the label of the nearest atom. -/
noncomputable def decodedLabel (a : ι → ℝ) (label : ι → ℝ) (x : ℝ) : ℝ :=
  label (nearestAtom a x)

/-- A finite-valued decoded label is measurable. -/
theorem measurable_decodedLabel [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (a label : ι → ℝ) : Measurable (decodedLabel a label) :=
  (measurable_of_finite label).comp (measurable_nearestAtom a)

/-- The original Gaussian correctness interval gives a uniform positive
correlation with the sign of any nonbackground atom. -/
theorem atom_decoder_correlation [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (a label : ι → ℝ) (i : ι) {σ : ℝ} (hσ : 0 < σ)
    (hlabel : ∀ j, |label j| ≤ 1) (hi : label i ^ 2 = 1)
    (hsep : ∀ j, j ≠ i → 2 * σ ≤ |a j - a i|) :
    (1 / 4 : ℝ) ≤ ∫ g, label i * decodedLabel a label (a i + σ * g)
      ∂(ProbabilityTheory.gaussianReal 0 1) := by
  let f : ℝ → ℝ := fun g => label i * decodedLabel a label (a i + σ * g)
  have hfm : Measurable f := measurable_const.mul
    ((measurable_decodedLabel a label).comp (by fun_prop))
  have hfb : ∀ g, |f g| ≤ 1 := by
    intro g
    dsimp [f, decodedLabel]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hlabel i) (abs_nonneg _)).trans
      (by simpa only [one_mul] using hlabel (nearestAtom a (a i + σ * g)))
  have hfi : Integrable f (ProbabilityTheory.gaussianReal 0 1) :=
    (MemLp.of_bound hfm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun g => by simpa only [Real.norm_eq_abs] using hfb g)) :
      MemLp f 2 _).integrable one_le_two
  let E : Set ℝ := Set.Ioo (-1) 1
  have hgood : ∀ g ∈ E, f g = 1 := by
    intro g hg
    have hg' : |g| < 1 := abs_lt.mpr hg
    have hclose : |a i + σ * g - a i| < σ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hσ]
      nlinarith
    dsimp [f, decodedLabel]
    rw [nearestAtom_eq_of_close a i hsep hclose, ← pow_two, hi]
  have hei : Integrable (E.indicator (fun _ : ℝ => (1 : ℝ)))
      (ProbabilityTheory.gaussianReal 0 1) :=
    (integrable_const 1).indicator measurableSet_Ioo
  have hb : (∫ g, 2 * E.indicator (fun _ : ℝ => (1 : ℝ)) g - 1
      ∂(ProbabilityTheory.gaussianReal 0 1)) ≤ ∫ g, f g ∂(ProbabilityTheory.gaussianReal 0 1) := by
    apply integral_mono ((hei.const_mul 2).sub (integrable_const 1)) hfi
    intro g
    change 2 * E.indicator (fun _ : ℝ => (1 : ℝ)) g - 1 ≤ f g
    by_cases hg : g ∈ E
    · norm_num [hg, hgood g hg]
    · simp only [Set.indicator_of_notMem hg, mul_zero, zero_sub]
      exact (abs_le.mp (hfb g)).1
  rw [integral_sub (hei.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_const 1 measurableSet_Ioo, integral_const] at hb
  simp only [probReal_univ, smul_eq_mul, one_mul] at hb
  have hc := gaussian_central_mass_lower
  change (5 / 8 : ℝ) ≤ (ProbabilityTheory.gaussianReal 0 1).real E at hc
  change (1 / 4 : ℝ) ≤ ∫ g, f g ∂(ProbabilityTheory.gaussianReal 0 1)
  linarith

end Decoder

section Separation

variable {X : Type*} [MeasurableSpace X]

/-- A rare decoder's mean gap and second moments give Hellinger separation
linear in rare mass. Every integral has its genuine L2 hypothesis. -/
theorem hellinger_lower_of_decoder (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → ℝ) (hfP : MemLp f 2 P) (hfQ : MemLp f 2 Q)
    (α β c : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hc : 0 ≤ c)
    (hgap : 2 * α * c * β ≤ (∫ x, f x ∂P) - (∫ x, f x ∂Q))
    (hsecond : (∫ x, f x ^ 2 ∂P) + (∫ x, f x ^ 2 ∂Q) ≤ 4 * β) :
    α ^ 2 * c ^ 2 * β / 2 ≤ SqrtDiffusion.squaredHellinger P Q := by
  have h := SqrtDiffusion.Probability.integral_sub_sq_le_two_hellinger_mul_integral_sq_add
    P Q f hfP hfQ
  have hH := SqrtDiffusion.squaredHellinger_nonneg P Q
  have hb := mul_le_mul_of_nonneg_left hsecond (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)
  have hprod : 0 ≤ 2 * α * c * β := by positivity
  have hsq : (2 * α * c * β) ^ 2 ≤ ((∫ x, f x ∂P) - (∫ x, f x ∂Q)) ^ 2 :=
    pow_le_pow_left₀ hprod hgap 2
  have hdiv : α ^ 2 * c ^ 2 * β / 2 * (8 * β) ≤
      SqrtDiffusion.squaredHellinger P Q * (8 * β) := by nlinarith [h, hb, hsq]
  exact (mul_le_mul_iff_left₀ (show 0 < 8 * β by positivity)).mp (by simpa [mul_comm] using hdiv)

end Separation

end DiffusionLower.Ambiguity
