import DiffusionLower.Ambiguity.Pairs
import DiffusionLower.Ambiguity.Separation

/-!
# The actual terminal Gaussian experiment

Finite-atom identities here act on `Model.smoothed` itself. The first-coordinate
law is the finite scalar Gaussian experiment used by the nearest-atom decoder.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Ambiguity

/-- Gaussian smoothing commutes with a finite atomic mixture, as an equality
of the actual measures. -/
theorem smoothed_atomic_eq_sum {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ≥0∞) (a : ι → Euc d) (t : ℝ) :
    smoothed (∑ i, w i • Measure.dirac (a i)) t =
      ∑ i, w i • (stdGaussian (Euc d)).map (fun g => a i + Real.sqrt t • g) := by
  rw [smoothed, ← Measure.sum_fintype, Measure.prod_sum_left,
    Measure.map_sum (by fun_prop), Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.prod_smul_left, Measure.map_smul _ (by fun_prop), Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Coordinate projection of actual smoothing gives the literal scalar
finite Gaussian mixture. No one-dimensional score or density assumption is used. -/
theorem smoothed_atomic_map_coordinate {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ≥0∞) (a : ι → Euc d) (t : ℝ) (k : Fin d) :
    (smoothed (∑ i, w i • Measure.dirac (a i)) t).map (fun x => x k) =
      ∑ i, w i • (gaussianReal 0 1).map (fun g => a i k + Real.sqrt t * g) := by
  rw [smoothed_atomic_eq_sum, Measure.map_finset_sum' (by fun_prop)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.map_smul _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    ← stdGaussian_map_coordinate k, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The decoder's expectation under the actual smoothed atomic law is its
finite weighted Gaussian experiment. Boundedness supplies all integrability. -/
theorem integral_smoothed_atomic_coordinate {ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ι → Euc d) (t : ℝ) (k : Fin d)
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    (∫ x, f (x k) ∂smoothed (∑ i, ENNReal.ofReal (w i) • Measure.dirac (a i)) t) =
      ∑ i, w i * ∫ g, f (a i k + Real.sqrt t * g) ∂(gaussianReal 0 1) := by
  have hfi (i : ι) : Integrable f
      ((gaussianReal 0 1).map (fun g => a i k + Real.sqrt t * g)) :=
    (MemLp.of_bound hf.aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hB x)) :
      MemLp f 2 _).integrable one_le_two
  rw [← integral_map (by fun_prop : AEMeasurable (fun x : Euc d => x k) _) hf.aestronglyMeasurable,
    smoothed_atomic_map_coordinate, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i),
      integral_map (by fun_prop) hf.aestronglyMeasurable]
    rfl
  · intro i _
    exact (hfi i).smul_measure (by simp)

section Background

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- A nonzero label decoded from a positive rare atom requires crossing the
midpoint between the background and the first rare atom. -/
theorem decodedLabel_nonzero_implies_right (a label : ι → ℝ) (i₀ : ι)
    {b x : ℝ} (hb : 0 < b) (ha₀ : a i₀ = 0) (hl₀ : label i₀ = 0)
    (ha : ∀ j, j ≠ i₀ → 2 * b ≤ a j) (h : decodedLabel a label x ≠ 0) : b ≤ x := by
  let j := nearestAtom a x
  have hj : j ≠ i₀ := by
    intro heq
    apply h
    change label j = 0
    rw [heq, hl₀]
  have hdist := (nearestAtom_spec a x).1 i₀
  rw [ha₀, sub_zero] at hdist
  have hs := pow_le_pow_left₀ (abs_nonneg (x - a j)) hdist 2
  simp only [sq_abs] at hs
  have haj := ha j hj
  have hajpos : 0 < a j := by linarith
  by_contra hx
  have hpos : 0 < a j * (a j - 2 * x) := mul_pos hajpos (by linarith)
  nlinarith

/-- The actual background Gaussian contributes only its one-sided tail to the
decoder second moment. -/
theorem background_decoder_second_moment [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (a label : ι → ℝ) (i₀ : ι) {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (ha₀ : a i₀ = 0) (hl₀ : label i₀ = 0) (hlabel : ∀ j, |label j| ≤ 1)
    (ha : ∀ j, j ≠ i₀ → 2 * b ≤ a j) :
    (∫ g, decodedLabel a label (σ * g) ^ 2 ∂(gaussianReal 0 1)) ≤
      Real.exp (-((b / σ) ^ 2) / 2) := by
  let f : ℝ → ℝ := fun g => decodedLabel a label (σ * g)
  have hfm : Measurable f := (measurable_decodedLabel a label).comp (by fun_prop)
  have hf2 : MemLp f 2 (gaussianReal 0 1) :=
    MemLp.of_bound hfm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun g => by
        simpa only [f, decodedLabel, Real.norm_eq_abs] using hlabel (nearestAtom a (σ * g))))
  let E : Set ℝ := {g | b / σ ≤ g}
  have hm : MeasurableSet E := measurableSet_le measurable_const measurable_id
  have hi : Integrable (E.indicator (fun _ : ℝ => (1 : ℝ))) (gaussianReal 0 1) :=
    (integrable_const 1).indicator hm
  have hcomp : (∫ g, f g ^ 2 ∂(gaussianReal 0 1)) ≤
      ∫ g, E.indicator (fun _ : ℝ => (1 : ℝ)) g ∂(gaussianReal 0 1) := by
    apply integral_mono hf2.integrable_sq hi
    intro g
    by_cases hg : g ∈ E
    · rw [Set.indicator_of_mem hg]
      have hf := hlabel (nearestAtom a (σ * g))
      change decodedLabel a label (σ * g) ^ 2 ≤ 1
      dsimp [decodedLabel]
      nlinarith [abs_le.mp hf]
    · rw [Set.indicator_of_notMem hg]
      have hzero : f g = 0 := by
        by_contra hzero
        have hx := decodedLabel_nonzero_implies_right a label i₀ hb ha₀ hl₀ ha hzero
        have : g ∈ E := (div_le_iff₀ hσ).2 (by simpa [mul_comm] using hx)
        exact hg this
      simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
  rw [integral_indicator_const 1 hm] at hcomp
  simp only [smul_eq_mul, mul_one] at hcomp
  exact hcomp.trans (gaussian_upper_tail_le (div_nonneg hb.le hσ.le))

end Background

/-- Sign label in the actual rare carrier; the background has label zero. -/
def atomSign {n : ℕ} : Atom n → ℝ
  | none => 0
  | some (_, s) => sign s

@[simp] theorem atomSign_none {n : ℕ} : atomSign (n := n) none = 0 := rfl
@[simp] theorem atomSign_some {n : ℕ} (j : Fin n) (s : Bool) :
    atomSign (some (j, s)) = sign s := rfl

theorem abs_atomSign_le {n : ℕ} (i : Atom n) : |atomSign i| ≤ 1 := by
  cases i with
  | none => norm_num [atomSign]
  | some p => simp only [atomSign, abs_sign, le_refl]

/-- The fixed finite tie order is independent of every source parameter. -/
noncomputable abbrev atomLinearOrder (n : ℕ) : LinearOrder (Atom n) :=
  LinearOrder.lift' (Fintype.equivFin (Atom n)) (Fintype.equivFin (Atom n)).injective

/-- Averaging the proved atomwise Gaussian correlation with the actual unbiased
rare weights retains the rare mass beta. -/
theorem rare_decoder_correlation {n : ℕ} [LinearOrder (Atom n)] (hn : 0 < n)
    (a : Atom n → ℝ) {β σ : ℝ} (hβ : 0 ≤ β) (hσ : 0 < σ)
    (hsep : ∀ i j, j ≠ i → 2 * σ ≤ |a j - a i|) :
    β / 4 ≤ ∑ i : Atom n, weight β 0 i *
      ∫ g, atomSign i * decodedLabel a atomSign (a i + σ * g) ∂(gaussianReal 0 1) := by
  let : MeasurableSpace (Atom n) := ⊤
  have hp (i : Atom n) : atomSign i ^ 2 / 4 ≤
      ∫ g, atomSign i * decodedLabel a atomSign (a i + σ * g) ∂(gaussianReal 0 1) := by
    cases i with
    | none => simp
    | some p =>
      have hsq : atomSign (some p) ^ 2 = 1 := sign_sq p.2
      rw [hsq]
      exact atom_decoder_correlation a atomSign (some p) hσ abs_atomSign_le hsq (hsep (some p))
  have hw (i : Atom n) : 0 ≤ weight β 0 i ∨ atomSign i = 0 := by
    cases i with
    | none => exact Or.inr rfl
    | some p =>
      rcases p with ⟨j, s⟩
      left
      simp only [weight_some, zero_mul, add_zero, mul_one]
      positivity
  have hs : (∑ i : Atom n, weight β 0 i * (atomSign i ^ 2 / 4)) ≤
      ∑ i : Atom n, weight β 0 i *
        ∫ g, atomSign i * decodedLabel a atomSign (a i + σ * g) ∂(gaussianReal 0 1) := by
    apply Finset.sum_le_sum
    intro i _
    rcases hw i with hi | hi
    · exact mul_le_mul_of_nonneg_left (hp i) hi
    · simp only [hi, zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, zero_mul, integral_zero, le_refl]
  have hsum : (∑ i : Atom n, weight β 0 i * (atomSign i ^ 2 / 4)) = β / 4 := by
    simp only [Fintype.sum_option, atomSign_none, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, mul_zero, zero_add, Fintype.sum_prod_type,
      atomSign_some, sign_sq, weight_some, zero_mul, add_zero, mul_one, Fintype.sum_bool]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  exact hsum ▸ hs

/-- A bounded nearest-atom label has second moment at most one under any
translated Gaussian observation. -/
theorem decoder_second_moment_le_one {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (a label : ι → ℝ) (hlabel : ∀ j, |label j| ≤ 1) (z σ : ℝ) :
    (∫ g, decodedLabel a label (z + σ * g) ^ 2 ∂(gaussianReal 0 1)) ≤ 1 := by
  have hfm : Measurable (fun g => decodedLabel a label (z + σ * g)) :=
    (measurable_decodedLabel a label).comp (by fun_prop)
  have hf : MemLp (fun g => decodedLabel a label (z + σ * g)) 2 (gaussianReal 0 1) :=
    MemLp.of_bound hfm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun g => by
        simpa only [decodedLabel, Real.norm_eq_abs] using hlabel (nearestAtom a (z + σ * g))))
  calc
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) := by
      apply integral_mono hf.integrable_sq (integrable_const 1)
      intro g
      have hb := abs_le.mp (hlabel (nearestAtom a (z + σ * g)))
      dsimp [decodedLabel]
      nlinarith
    _ = 1 := by simp

/-- Under the actual unbiased rare weights, the decoder's second moment is
at most rare mass plus the background Gaussian tail. -/
theorem rare_decoder_second_moment {n : ℕ} [LinearOrder (Atom n)] (hn : 0 < n)
    (a : Atom n → ℝ) {β b σ : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hb : 0 < b) (hσ : 0 < σ)
    (ha₀ : a none = 0) (ha : ∀ j, j ≠ none → 2 * b ≤ a j) :
    (∑ i : Atom n, weight β 0 i *
      ∫ g, decodedLabel a atomSign (a i + σ * g) ^ 2 ∂(gaussianReal 0 1)) ≤
      β + Real.exp (-((b / σ) ^ 2) / 2) := by
  let : MeasurableSpace (Atom n) := ⊤
  let T := Real.exp (-((b / σ) ^ 2) / 2)
  have hnone : (∫ g, decodedLabel a atomSign (a none + σ * g) ^ 2 ∂(gaussianReal 0 1)) ≤ T := by
    simpa only [ha₀, zero_add] using
      background_decoder_second_moment a atomSign none hb hσ ha₀ rfl abs_atomSign_le ha
  have hs : (∑ p : Fin n × Bool, weight β 0 (some p) *
      ∫ g, decodedLabel a atomSign (a (some p) + σ * g) ^ 2 ∂(gaussianReal 0 1)) ≤ β := by
    calc
      _ ≤ ∑ p : Fin n × Bool, weight β 0 (some p) * 1 := by
        apply Finset.sum_le_sum
        intro p _
        apply mul_le_mul_of_nonneg_left
          (decoder_second_moment_le_one a atomSign abs_atomSign_le _ _)
        rcases p with ⟨j, s⟩
        simp only [weight_some, zero_mul, add_zero, mul_one]
        positivity
      _ = β := by
        have h := sum_weight hn β 0
        simp only [Fintype.sum_option, weight_none] at h
        simp only [mul_one]
        linarith
  rw [Fintype.sum_option, weight_none]
  have hnb := mul_le_mul_of_nonneg_left hnone (by linarith : 0 ≤ 1 - β)
  have hT : 0 ≤ T := (Real.exp_pos _).le
  nlinarith

/-- Opposite source weights have exactly the sign-tilt difference. -/
theorem weight_sub_opposite {n : ℕ} (β α : ℝ) (i : Atom n) :
    weight β α i - weight β (-α) i = 2 * α * weight β 0 i * atomSign i := by
  cases i with
  | none => simp
  | some p => rcases p with ⟨j, s⟩; simp only [weight_some, atomSign_some]; ring

/-- Opposite source weights sum to twice the unbiased weight. -/
theorem weight_add_opposite {n : ℕ} (β α : ℝ) (i : Atom n) :
    weight β α i + weight β (-α) i = 2 * weight β 0 i := by
  cases i with
  | none => simp only [weight_none]; ring
  | some p => rcases p with ⟨j, s⟩; simp only [weight_some]; ring

/-- The actual two target expectations differ by twice the tilt times the
unbiased sign-decoder correlation. -/
theorem actual_target_decoder_mean_difference {d n : ℕ} [LinearOrder (Atom n)]
    (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ) {β α t : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1) :
    let a : Atom n → ℝ := fun i => location hd R radii i ⟨0, hd⟩
    let f : Euc d → ℝ := fun x => decodedLabel a atomSign (x ⟨0, hd⟩)
    (∫ x, f x ∂smoothed (prior hd R radii β α) t) -
        (∫ x, f x ∂smoothed (prior hd R radii β (-α)) t) =
      2 * α * ∑ i : Atom n, weight β 0 i *
        ∫ g, atomSign i * decodedLabel a atomSign (a i + Real.sqrt t * g) ∂(gaussianReal 0 1) := by
  let : MeasurableSpace (Atom n) := ⊤
  intro a f
  have hfm := measurable_decodedLabel a atomSign
  have hfb : ∀ x, |decodedLabel a atomSign x| ≤ 1 := fun x => abs_atomSign_le _
  have hp := integral_smoothed_atomic_coordinate (weight β α)
    (weight_nonneg hβ hβ1 hα) (location hd R radii) t ⟨0, hd⟩
    (decodedLabel a atomSign) hfm 1 hfb
  have hm := integral_smoothed_atomic_coordinate (weight β (-α))
    (weight_nonneg hβ hβ1 (by simpa using hα)) (location hd R radii) t ⟨0, hd⟩
    (decodedLabel a atomSign) hfm 1 hfb
  change (∫ x, decodedLabel a atomSign (x ⟨0, hd⟩) ∂smoothed
    (∑ i, ENNReal.ofReal (weight β α i) • Measure.dirac (location hd R radii i)) t) -
    (∫ x, decodedLabel a atomSign (x ⟨0, hd⟩) ∂smoothed
    (∑ i, ENNReal.ofReal (weight β (-α) i) • Measure.dirac (location hd R radii i)) t) = _
  rw [hp, hm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  change weight β α i * _ - weight β (-α) i * _ = _
  rw [← sub_mul, weight_sub_opposite]
  ring

/-- The sum of actual target decoder second moments is twice its unbiased
finite Gaussian experiment. -/
theorem actual_target_decoder_second_sum {d n : ℕ} [LinearOrder (Atom n)]
    (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ) {β α t : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1) :
    let a : Atom n → ℝ := fun i => location hd R radii i ⟨0, hd⟩
    let f : Euc d → ℝ := fun x => decodedLabel a atomSign (x ⟨0, hd⟩)
    (∫ x, f x ^ 2 ∂smoothed (prior hd R radii β α) t) +
        (∫ x, f x ^ 2 ∂smoothed (prior hd R radii β (-α)) t) =
      2 * ∑ i : Atom n, weight β 0 i *
        ∫ g, decodedLabel a atomSign (a i + Real.sqrt t * g) ^ 2 ∂(gaussianReal 0 1) := by
  let : MeasurableSpace (Atom n) := ⊤
  intro a f
  have hfm := (measurable_decodedLabel a atomSign).pow_const 2
  have hfb : ∀ x, |decodedLabel a atomSign x ^ 2| ≤ 1 := by
    intro x
    have h := abs_le.mp (abs_atomSign_le (nearestAtom a x))
    rw [abs_of_nonneg (sq_nonneg _)]
    dsimp [decodedLabel]
    nlinarith
  have hp := integral_smoothed_atomic_coordinate (weight β α)
    (weight_nonneg hβ hβ1 hα) (location hd R radii) t ⟨0, hd⟩
    (fun x => decodedLabel a atomSign x ^ 2) hfm 1 hfb
  have hm := integral_smoothed_atomic_coordinate (weight β (-α))
    (weight_nonneg hβ hβ1 (by simpa using hα)) (location hd R radii) t ⟨0, hd⟩
    (fun x => decodedLabel a atomSign x ^ 2) hfm 1 hfb
  change (∫ x, decodedLabel a atomSign (x ⟨0, hd⟩) ^ 2 ∂smoothed
    (∑ i, ENNReal.ofReal (weight β α i) • Measure.dirac (location hd R radii i)) t) +
    (∫ x, decodedLabel a atomSign (x ⟨0, hd⟩) ^ 2 ∂smoothed
    (∑ i, ENNReal.ofReal (weight β (-α) i) • Measure.dirac (location hd R radii i)) t) = _
  rw [hp, hm, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, weight_add_opposite]
  ring

/-- Actual smoothed rare priors are probability laws, from the proved source weights. -/
theorem smoothed_prior_isProbabilityMeasure {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (R : ℝ) (radii : Fin n → ℝ) {β α : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1) (t : ℝ) :
    IsProbabilityMeasure (smoothed (prior hd R radii β α) t) := by
  let : IsProbabilityMeasure (prior hd R radii β α) :=
    prior_isProbabilityMeasure hd hn R radii hβ hβ1 hα
  exact isProbabilityMeasure_smoothed _ _

/-- Terminal Hellinger separation for the actual source priors, with geometric
and tail obligations exposed for the source-parameter supplier. -/
theorem actual_rare_target_hellinger {d n : ℕ} [LinearOrder (Atom n)]
    (hd : 0 < d) (hn : 0 < n) (R : ℝ) (radii : Fin n → ℝ) {β α δ b : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hα0 : 0 ≤ α) (hα : |α| ≤ 1) (hδ : 0 < δ) (hb : 0 < b)
    (hsep : ∀ i j, j ≠ i → 2 * Real.sqrt δ ≤
      |location hd R radii j ⟨0, hd⟩ - location hd R radii i ⟨0, hd⟩|)
    (hright : ∀ j, j ≠ none → 2 * b ≤ location hd R radii j ⟨0, hd⟩)
    (htail : Real.exp (-((b / Real.sqrt δ) ^ 2) / 2) ≤ β) :
    α ^ 2 * β / 32 ≤ @SqrtDiffusion.squaredHellinger (Euc d) _
      (smoothed (prior hd R radii β α) δ) (smoothed (prior hd R radii β (-α)) δ)
      (smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 hα δ)
      (smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 (by simpa using hα) δ) := by
  let : MeasurableSpace (Atom n) := ⊤
  let : IsProbabilityMeasure (smoothed (prior hd R radii β α) δ) :=
    smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 hα δ
  let : IsProbabilityMeasure (smoothed (prior hd R radii β (-α)) δ) :=
    smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 (by simpa using hα) δ
  let a : Atom n → ℝ := fun i => location hd R radii i ⟨0, hd⟩
  let f : Euc d → ℝ := fun x => decodedLabel a atomSign (x ⟨0, hd⟩)
  have hfm : Measurable f := (measurable_decodedLabel a atomSign).comp (by fun_prop)
  have hfb : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    simpa only [f, decodedLabel, Real.norm_eq_abs] using abs_atomSign_le (nearestAtom a (x ⟨0, hd⟩))
  have hfP : MemLp f 2 (smoothed (prior hd R radii β α) δ) :=
    MemLp.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hfb)
  have hfQ : MemLp f 2 (smoothed (prior hd R radii β (-α)) δ) :=
    MemLp.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hfb)
  have hmean := actual_target_decoder_mean_difference hd R radii hβ.le hβ1 hα (t := δ)
  change (∫ x, f x ∂smoothed (prior hd R radii β α) δ) -
    (∫ x, f x ∂smoothed (prior hd R radii β (-α)) δ) =
      2 * α * ∑ i : Atom n, weight β 0 i *
        ∫ g, atomSign i * decodedLabel a atomSign (a i + Real.sqrt δ * g) ∂(gaussianReal 0 1) at hmean
  have hcor := rare_decoder_correlation hn a hβ.le (Real.sqrt_pos.mpr hδ) hsep
  have hgap : 2 * α * (1 / 4) * β ≤
      (∫ x, f x ∂smoothed (prior hd R radii β α) δ) -
      (∫ x, f x ∂smoothed (prior hd R radii β (-α)) δ) := by
    rw [hmean]
    nlinarith [mul_le_mul_of_nonneg_left hcor (show 0 ≤ 2 * α by positivity)]
  have hsum := actual_target_decoder_second_sum hd R radii hβ.le hβ1 hα (t := δ)
  change (∫ x, f x ^ 2 ∂smoothed (prior hd R radii β α) δ) +
    (∫ x, f x ^ 2 ∂smoothed (prior hd R radii β (-α)) δ) =
      2 * ∑ i : Atom n, weight β 0 i *
        ∫ g, decodedLabel a atomSign (a i + Real.sqrt δ * g) ^ 2 ∂(gaussianReal 0 1) at hsum
  have hs := rare_decoder_second_moment hn a hβ.le hβ1 hb (Real.sqrt_pos.mpr hδ)
    (by simp [a]) hright
  have hsecond : (∫ x, f x ^ 2 ∂smoothed (prior hd R radii β α) δ) +
      (∫ x, f x ^ 2 ∂smoothed (prior hd R radii β (-α)) δ) ≤ 4 * β := by
    rw [hsum]
    linarith
  have h := hellinger_lower_of_decoder _ _ f hfP hfQ α β (1 / 4)
    hα0 hβ (by norm_num) hgap hsecond
  convert h using 1
  ring

/-- Bounded real tests have mean gap at most twice total variation, with both
real-integral domains explicit. -/
theorem bounded_test_mean_gap_le_two_tv {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : X → ℝ) (hfP : Integrable f P) (hfQ : Integrable f Q) (hf : ∀ x, |f x| ≤ 1) :
    (∫ x, f x ∂P) - (∫ x, f x ∂Q) ≤ 2 * SqrtDiffusion.totalVariationDistance P Q := by
  let ρ := P + Q
  have hP : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hiP := (integrable_toReal_rnDeriv_mul_iff hP).2 hfP
  have hiQ := (integrable_toReal_rnDeriv_mul_iff hQ).2 hfQ
  have hid : Integrable (fun x => (P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal) ρ :=
    (SqrtDiffusion.Probability.integrable_toReal_rnDeriv ρ P).sub
      (SqrtDiffusion.Probability.integrable_toReal_rnDeriv ρ Q)
  have hieq : (∫ x, f x ∂P) - (∫ x, f x ∂Q) =
      ∫ x, (P.rnDeriv ρ x).toReal * f x - (Q.rnDeriv ρ x).toReal * f x ∂ρ := by
    rw [integral_sub hiP hiQ, integral_toReal_rnDeriv_mul hP, integral_toReal_rnDeriv_mul hQ]
  rw [hieq, SqrtDiffusion.totalVariationDistance_eq_integral_abs P Q ρ hP hQ]
  have hle : (∫ x, (P.rnDeriv ρ x).toReal * f x - (Q.rnDeriv ρ x).toReal * f x ∂ρ) ≤
      ∫ x, |(P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal| ∂ρ := by
    apply integral_mono (hiP.sub hiQ) hid.abs
    intro x
    change (P.rnDeriv ρ x).toReal * f x - (Q.rnDeriv ρ x).toReal * f x ≤ _
    calc
      _ = ((P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal) * f x := by ring
      _ ≤ |((P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal) * f x| := le_abs_self _
      _ = |(P.rnDeriv ρ x).toReal - (Q.rnDeriv ρ x).toReal| * |f x| := abs_mul _ _
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
  linarith

/-- Actual target TV retains the linear sign bias, without needing a background
second-moment estimate. -/
theorem actual_rare_target_tv {d n : ℕ} [LinearOrder (Atom n)]
    (hd : 0 < d) (hn : 0 < n) (R : ℝ) (radii : Fin n → ℝ) {β α δ : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hα0 : 0 ≤ α) (hα : |α| ≤ 1) (hδ : 0 < δ)
    (hsep : ∀ i j, j ≠ i → 2 * Real.sqrt δ ≤
      |location hd R radii j ⟨0, hd⟩ - location hd R radii i ⟨0, hd⟩|) :
    α * β / 4 ≤ @SqrtDiffusion.totalVariationDistance (Euc d) _
      (smoothed (prior hd R radii β α) δ) (smoothed (prior hd R radii β (-α)) δ)
      (smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 hα δ)
      (smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 (by simpa using hα) δ) := by
  let : MeasurableSpace (Atom n) := ⊤
  let : IsProbabilityMeasure (smoothed (prior hd R radii β α) δ) :=
    smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 hα δ
  let : IsProbabilityMeasure (smoothed (prior hd R radii β (-α)) δ) :=
    smoothed_prior_isProbabilityMeasure hd hn R radii hβ.le hβ1 (by simpa using hα) δ
  let a : Atom n → ℝ := fun i => location hd R radii i ⟨0, hd⟩
  let f : Euc d → ℝ := fun x => decodedLabel a atomSign (x ⟨0, hd⟩)
  have hfm : Measurable f := (measurable_decodedLabel a atomSign).comp (by fun_prop)
  have hfb : ∀ x, |f x| ≤ 1 := fun x => abs_atomSign_le _
  have hfP : Integrable f (smoothed (prior hd R radii β α) δ) :=
    (MemLp.of_bound hfm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hfb x)) :
      MemLp f 2 _).integrable one_le_two
  have hfQ : Integrable f (smoothed (prior hd R radii β (-α)) δ) :=
    (MemLp.of_bound hfm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hfb x)) :
      MemLp f 2 _).integrable one_le_two
  have hmean := actual_target_decoder_mean_difference hd R radii hβ.le hβ1 hα (t := δ)
  change (∫ x, f x ∂smoothed (prior hd R radii β α) δ) -
    (∫ x, f x ∂smoothed (prior hd R radii β (-α)) δ) =
      2 * α * ∑ i : Atom n, weight β 0 i *
        ∫ g, atomSign i * decodedLabel a atomSign (a i + Real.sqrt δ * g) ∂(gaussianReal 0 1) at hmean
  have hcor := rare_decoder_correlation hn a hβ.le (Real.sqrt_pos.mpr hδ) hsep
  have hgap := bounded_test_mean_gap_le_two_tv _ _ f hfP hfQ hfb
  rw [hmean] at hgap
  nlinarith [mul_le_mul_of_nonneg_left hcor (show 0 ≤ 2 * α by positivity)]

end DiffusionLower.Ambiguity
