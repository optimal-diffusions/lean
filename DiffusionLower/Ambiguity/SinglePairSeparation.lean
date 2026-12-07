import DiffusionLower.Ambiguity.SourceSeparation

/-!
# Terminal separation for the unbiased single-pair branch

The decoder compares only the two nonbackground atoms at the original radius
`sqrt δ`. The background in `singlePairPrior` has zero weight and is never
included as a third decoder atom.
-/

open MeasureTheory ProbabilityTheory

namespace DiffusionLower.Ambiguity

/-- Sign correlation for the nearest of the two original single-pair atoms. -/
theorem single_pair_decoder_correlation {σ : ℝ} (hσ : 0 < σ) (s : Bool) :
    (1 / 4 : ℝ) ≤ ∫ g, sign s *
      decodedLabel (fun j : Bool => sign j * σ) sign (sign s * σ + σ * g)
      ∂(gaussianReal 0 1) := by
  let : MeasurableSpace Bool := ⊤
  apply atom_decoder_correlation (fun j : Bool => sign j * σ) sign s hσ
    (fun j => by simp) (sign_sq s)
  intro j hjs
  cases s <;> cases j <;> simp_all only [sign_false, sign_true, ne_eq, not_false_eq_true,
    Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, one_mul, neg_one_mul]
  · have he : σ - -σ = 2 * σ := by ring
    rw [he, abs_of_pos (by positivity)]
  · have he : -σ - σ = -(2 * σ) := by ring
    rw [he, abs_neg, abs_of_pos (by positivity)]

/-- The two-target mean identity holds for any bounded scalar test, retaining
actual Gaussian smoothing of the source priors. -/
theorem actual_target_test_mean_difference {d n : ℕ}
    (hd : 0 < d) (R : ℝ) (radii : Fin n → ℝ) {β α t B : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hα : |α| ≤ 1)
    (f : ℝ → ℝ) (hf : Measurable f) (hfb : ∀ x, |f x| ≤ B) :
    (∫ x, f (x ⟨0, hd⟩) ∂smoothed (prior hd R radii β α) t) -
        (∫ x, f (x ⟨0, hd⟩) ∂smoothed (prior hd R radii β (-α)) t) =
      2 * α * ∑ i : Atom n, weight β 0 i *
        ∫ g, atomSign i * f (location hd R radii i ⟨0, hd⟩ + Real.sqrt t * g)
          ∂(gaussianReal 0 1) := by
  have hp := integral_smoothed_atomic_coordinate (weight β α)
    (weight_nonneg hβ hβ1 hα) (location hd R radii) t ⟨0, hd⟩ f hf B hfb
  have hm := integral_smoothed_atomic_coordinate (weight β (-α))
    (weight_nonneg hβ hβ1 (by simpa using hα)) (location hd R radii) t ⟨0, hd⟩ f hf B hfb
  change (∫ x, f (x ⟨0, hd⟩) ∂smoothed
    (∑ i, ENNReal.ofReal (weight β α i) • Measure.dirac (location hd R radii i)) t) -
    (∫ x, f (x ⟨0, hd⟩) ∂smoothed
    (∑ i, ENNReal.ofReal (weight β (-α) i) • Measure.dirac (location hd R radii i)) t) = _
  rw [hp, hm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, ← sub_mul, weight_sub_opposite]
  ring

/-- The actual single-pair branch has terminal TV separation linear in the
sign bias, using no background decoder atom. -/
theorem singlePair_target_tv {d : ℕ} (hd : 0 < d) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα : |α| ≤ 1) (hδ : 0 < δ) :
    α / 4 ≤ @SqrtDiffusion.totalVariationDistance (Euc d) _
      (smoothed (singlePairPrior hd δ α) δ) (smoothed (singlePairPrior hd δ (-α)) δ)
      (smoothed_prior_isProbabilityMeasure hd (by decide) 0 (fun _ : Fin 1 => Real.sqrt δ)
        (by norm_num) (by norm_num) hα δ)
      (smoothed_prior_isProbabilityMeasure hd (by decide) 0 (fun _ : Fin 1 => Real.sqrt δ)
        (by norm_num) (by norm_num) (by simpa using hα) δ) := by
  let : MeasurableSpace Bool := ⊤
  let f : ℝ → ℝ := decodedLabel (fun j : Bool => sign j * Real.sqrt δ) sign
  have hfm : Measurable f := measurable_decodedLabel _ _
  have hfb : ∀ x, |f x| ≤ 1 := fun x => by
    dsimp [f, decodedLabel]
    simp only [abs_sign, le_refl]
  let P := smoothed (singlePairPrior hd δ α) δ
  let Q := smoothed (singlePairPrior hd δ (-α)) δ
  let : IsProbabilityMeasure P := smoothed_prior_isProbabilityMeasure hd (by decide) 0
    (fun _ : Fin 1 => Real.sqrt δ) (by norm_num) (by norm_num) hα δ
  let : IsProbabilityMeasure Q := smoothed_prior_isProbabilityMeasure hd (by decide) 0
    (fun _ : Fin 1 => Real.sqrt δ) (by norm_num) (by norm_num) (by simpa using hα) δ
  have hfc : Measurable (fun x : Euc d => f (x ⟨0, hd⟩)) := hfm.comp (by fun_prop)
  have hfP : Integrable (fun x : Euc d => f (x ⟨0, hd⟩)) P :=
    (MemLp.of_bound hfc.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hfb (x ⟨0, hd⟩))) :
      MemLp (fun x : Euc d => f (x ⟨0, hd⟩)) 2 P).integrable one_le_two
  have hfQ : Integrable (fun x : Euc d => f (x ⟨0, hd⟩)) Q :=
    (MemLp.of_bound hfc.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hfb (x ⟨0, hd⟩))) :
      MemLp (fun x : Euc d => f (x ⟨0, hd⟩)) 2 Q).integrable one_le_two
  have hmean := actual_target_test_mean_difference hd 0 (fun _ : Fin 1 => Real.sqrt δ)
    (β := 1) (t := δ) (by norm_num) (by norm_num) hα f hfm hfb
  change (∫ x, f (x ⟨0, hd⟩) ∂P) - (∫ x, f (x ⟨0, hd⟩) ∂Q) = _ at hmean
  simp only [Fintype.sum_option, weight_none, sub_self, zero_mul, zero_add,
    Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool, weight_some,
    Nat.cast_one, zero_mul, add_zero, mul_one, atomSign_some,
    location_first_coordinate, scalarLocation,
    zero_add, mul_zero] at hmean
  have hp := single_pair_decoder_correlation (Real.sqrt_pos.mpr hδ) true
  have hm := single_pair_decoder_correlation (Real.sqrt_pos.mpr hδ) false
  have hgap := bounded_test_mean_gap_le_two_tv P Q (fun x => f (x ⟨0, hd⟩)) hfP hfQ
    (fun x => hfb (x ⟨0, hd⟩))
  rw [hmean] at hgap
  change α / 4 ≤ SqrtDiffusion.totalVariationDistance P Q
  dsimp [f, sign] at hp hm hgap
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hp hm) hα0]

end DiffusionLower.Ambiguity
