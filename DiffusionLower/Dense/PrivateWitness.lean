import DiffusionLower.Dense.Construction
import DiffusionLower.Cloud.SmallBall

/-!
# The actual dense private event

Source: `lem:private-witness` and Section 4.3. The event is the literal union
of the witness balls around every word of the actual finite dense book.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Dense
noncomputable section

/-- The union of all private word balls at the terminal local variance. -/
def privateSet {m : ℕ} (C : Book m) (t0 : ℝ) : Set (Euc m) :=
  {x | ∃ ij : WordIndex m, ‖x - (C ij : Euc m)‖ ≤ Cloud.witnessRadius m t0}

/-- The absolute exponent given by the exact Gaussian norm-square MGF. -/
def witnessTailRate : ℝ := (1 - Real.log 2) / 2

theorem witnessTailRate_pos : 0 < witnessTailRate := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1)
  unfold witnessTailRate
  linarith

theorem gaussian_witness_tail (m : ℕ) :
    (stdGaussian (Euc m)).real {g : Euc m | (2 * m : ℝ) ≤ ‖g‖ ^ 2} ≤
      Real.exp (-witnessTailRate * m) := by
  have hi := SqrtDiffusion.Channel.integrable_stdGaussian_exp_norm_sq
    (ι := Fin m) (1 / 4) (by norm_num)
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := stdGaussian (Euc m)) (X := fun g : Euc m => ‖g‖ ^ 2) (t := 1 / 4)
    (2 * m) (by norm_num) hi
  have hm : mgf (fun g : Euc m => ‖g‖ ^ 2) (stdGaussian (Euc m)) (1 / 4) =
      (2 : ℝ) ^ ((m : ℝ) / 2) := by
    simpa only [mgf, Fintype.card_fin] using
      (SqrtDiffusion.Channel.integral_stdGaussian_exp_quarter_norm_sq (ι := Fin m))
  rw [hm] at h
  refine h.trans_eq ?_
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
  congr 1
  unfold witnessTailRate
  ring

theorem gaussian_witness_probability {m : ℕ} {t0 : ℝ} (ht0 : 0 < t0) :
    1 - Real.exp (-witnessTailRate * m) ≤ (stdGaussian (Euc m)).real
      {g : Euc m | ‖Real.sqrt t0 • g‖ ≤ Cloud.witnessRadius m t0} := by
  let G : Set (Euc m) := {g | ‖Real.sqrt t0 • g‖ ≤ Cloud.witnessRadius m t0}
  have hG : MeasurableSet G := measurableSet_le (by fun_prop) measurable_const
  have hsub : Gᶜ ⊆ {g : Euc m | (2 * m : ℝ) ≤ ‖g‖ ^ 2} := by
    intro g hg
    have hgt : Cloud.witnessRadius m t0 < ‖Real.sqrt t0 • g‖ := by
      simpa only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hg
    have hs : ‖Real.sqrt t0 • g‖ ^ 2 = t0 * ‖g‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr ht0), mul_pow,
        Real.sq_sqrt ht0.le]
    have hr : (Cloud.witnessRadius m t0) ^ 2 = 2 * m * t0 := by
      rw [Cloud.witnessRadius, Real.sq_sqrt]
      positivity
    have hr0 : 0 ≤ Cloud.witnessRadius m t0 := Real.sqrt_nonneg _
    have hslt : t0 * (2 * m) < t0 * ‖g‖ ^ 2 := by nlinarith [sq_nonneg (‖Real.sqrt t0 • g‖ - Cloud.witnessRadius m t0)]
    exact le_of_lt ((mul_lt_mul_iff_right₀ ht0).mp (by simpa [mul_comm] using hslt))
  have htail := (measureReal_mono hsub (measure_ne_top _ _)).trans (gaussian_witness_tail m)
  have hsum := measureReal_add_measureReal_compl (μ := stdGaussian (Euc m)) hG
  have h1 : (stdGaussian (Euc m)).real Set.univ = 1 := by simp [Measure.real]
  rw [h1] at hsum
  dsimp only [G] at hsum htail
  linarith

theorem measurableSet_joint_privateSet (m : ℕ) (t0 : ℝ) :
    MeasurableSet {p : Book m × Euc m | p.2 ∈ privateSet p.1 t0} := by
  have he : {p : Book m × Euc m | p.2 ∈ privateSet p.1 t0} =
      ⋃ ij : WordIndex m, {p : Book m × Euc m |
        ‖p.2 - (p.1 ij : Euc m)‖ ≤ Cloud.witnessRadius m t0} := by
    ext p
    simp only [privateSet, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [he]
  apply MeasurableSet.iUnion
  intro ij
  exact measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_privateSet {m : ℕ} (C : Book m) (t0 : ℝ) :
    MeasurableSet (privateSet C t0) := by
  have h := (measurableSet_joint_privateSet m t0).preimage
    (show Measurable (fun x : Euc m => (C, x)) from measurable_const.prodMk measurable_id)
  exact h

theorem measurableSet_privateSet_section {m : ℕ} (t0 : ℝ) (x : Euc m) :
    MeasurableSet {C : Book m | x ∈ privateSet C t0} := by
  have h := (measurableSet_joint_privateSet m t0).preimage
    (show Measurable (fun C : Book m => (C, x)) from measurable_id.prodMk measurable_const)
  exact h

theorem card_wordIndex (m : ℕ) :
    Fintype.card (WordIndex m) = ∑ i ∈ Finset.range m, cloudSize m i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => cloudSize m i) m

theorem card_wordIndex_lt (m : ℕ) : Fintype.card (WordIndex m) < 2 * 4 ^ m := by
  rw [card_wordIndex]
  exact sum_cloudSize_lt m

theorem wordLaw_small_ball (hm : 1 ≤ m) {t0 : ℝ} (ht0 : 0 < t0) (x : Euc m) :
    (wordLaw m).real {y : Word m | ‖(y : Euc m) - x‖ ≤ Cloud.witnessRadius m t0} ≤
      2 * (2 * Real.exp 1 * t0) ^ ((m : ℝ) / 2) := by
  have hs : MeasurableSet {y : Euc m | ‖y - x‖ ≤ Cloud.witnessRadius m t0} :=
    measurableSet_le (by fun_prop) measurable_const
  have h := congrArg (fun μ : Measure (Euc m) => μ {y | ‖y - x‖ ≤ Cloud.witnessRadius m t0})
    (map_wordLaw m)
  rw [Measure.map_apply (by fun_prop) hs] at h
  change (wordLaw m) {y : Word m | ‖(y : Euc m) - x‖ ≤ Cloud.witnessRadius m t0} = _ at h
  change ENNReal.toReal _ ≤ _
  rw [h]
  exact Cloud.reference_small_ball hm ht0 x

theorem bookLaw_private_hit_le_card (hm : 1 ≤ m) {t0 : ℝ} (ht0 : 0 < t0)
    (x : Euc m) :
    (bookLaw m).real {C : Book m | x ∈ privateSet C t0} ≤
      Fintype.card (WordIndex m) * (2 * (2 * Real.exp 1 * t0) ^ ((m : ℝ) / 2)) := by
  have := isProbabilityMeasure_wordLaw hm
  have := isProbabilityMeasure_bookLaw hm
  have hset : {C : Book m | x ∈ privateSet C t0} =
      ⋃ ij : WordIndex m, {C : Book m |
        ‖(C ij : Euc m) - x‖ ≤ Cloud.witnessRadius m t0} := by
    ext C
    simp only [privateSet, Set.mem_ofPred_eq, Set.mem_iUnion, norm_sub_rev]
  rw [hset]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    (∑ ij : WordIndex m, (bookLaw m).real {C : Book m |
        ‖(C ij : Euc m) - x‖ ≤ Cloud.witnessRadius m t0})
      = ∑ _ij : WordIndex m, (wordLaw m).real {y : Word m |
          ‖(y : Euc m) - x‖ ≤ Cloud.witnessRadius m t0} := by
        apply Finset.sum_congr rfl
        intro ij _
        have hmarg := (measurePreserving_eval (fun _ : WordIndex m => wordLaw m) ij).measure_preimage
          (s := {y : Word m | ‖(y : Euc m) - x‖ ≤ Cloud.witnessRadius m t0})
          ((measurableSet_le
            (show Measurable (fun y : Word m => ‖(y : Euc m) - x‖) from by fun_prop)
            measurable_const).nullMeasurableSet)
        exact congrArg ENNReal.toReal hmarg
    _ ≤ ∑ _ij : WordIndex m, 2 * (2 * Real.exp 1 * t0) ^ ((m : ℝ) / 2) :=
      Finset.sum_le_sum fun _ _ => wordLaw_small_ball hm ht0 x
    _ = _ := by simp

/-- The actual fixed-output witness probability, including the full dense word count. -/
theorem bookLaw_private_hit_le (hm : 1 ≤ m) {t0 : ℝ} (ht0 : 0 < t0) (x : Euc m) :
    (bookLaw m).real {C : Book m | x ∈ privateSet C t0} ≤
      4 * (32 * Real.exp 1 * t0) ^ ((m : ℝ) / 2) := by
  have hcard : (Fintype.card (WordIndex m) : ℝ) ≤ 2 * (4 : ℝ) ^ m := by
    exact_mod_cast (card_wordIndex_lt m).le
  have hfour : (4 : ℝ) ^ m = (16 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) (2 : ℕ),
      ← Real.rpow_mul (by norm_num)]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * ((m : ℝ) / 2) = m by ring, Real.rpow_natCast]
  calc
    _ ≤ Fintype.card (WordIndex m) * (2 * (2 * Real.exp 1 * t0) ^ ((m : ℝ) / 2)) :=
      bookLaw_private_hit_le_card hm ht0 x
    _ ≤ (2 * (4 : ℝ) ^ m) * (2 * (2 * Real.exp 1 * t0) ^ ((m : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * ((16 : ℝ) ^ ((m : ℝ) / 2) *
        (2 * Real.exp 1 * t0) ^ ((m : ℝ) / 2)) := by rw [hfour]; ring
    _ = _ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 2
      ring

/-- The same witness bound for any independent output law. -/
theorem independent_output_private_hit_le (hm : 1 ≤ m) {t0 : ℝ} (ht0 : 0 < t0)
    (Q : Measure (Euc m)) [IsProbabilityMeasure Q] :
    ((bookLaw m).prod Q).real {p : Book m × Euc m | p.2 ∈ privateSet p.1 t0} ≤
      4 * (32 * Real.exp 1 * t0) ^ ((m : ℝ) / 2) := by
  have := isProbabilityMeasure_bookLaw hm
  let H : ℝ := 4 * (32 * Real.exp 1 * t0) ^ ((m : ℝ) / 2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hbound (x : Euc m) :
      (bookLaw m) {C : Book m | x ∈ privateSet C t0} ≤ ENNReal.ofReal H := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (bookLaw_private_hit_le hm ht0 x)
  have hENN : ((bookLaw m).prod Q) {p : Book m × Euc m | p.2 ∈ privateSet p.1 t0}
      ≤ ENNReal.ofReal H := by
    rw [Measure.prod_apply_symm (measurableSet_joint_privateSet m t0)]
    calc
      _ ≤ ∫⁻ _x, ENNReal.ofReal H ∂Q := lintegral_mono fun x => hbound x
      _ = _ := by simp
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  rwa [ENNReal.toReal_ofReal hH] at hreal

/-- Physical Gaussian smoothing preserves the literal dense mixture weights. -/
theorem smoothed_prior_eq_mixture (hm : 1 ≤ m) (C : Book m) (beta t : ℝ) :
    smoothed (prior C beta) t =
      ENNReal.ofReal (1 - beta) • smoothed (Cloud.reference m) t +
        ∑ ij : WordIndex m, ENNReal.ofReal (atomWeight m beta ij) •
          smoothed (Measure.dirac (C ij : Euc m)) t := by
  classical
  have := Cloud.isProbabilityMeasure_reference hm
  let (ij : WordIndex m) : IsFiniteMeasure
      (ENNReal.ofReal (atomWeight m beta ij) • Measure.dirac (C ij : Euc m)) :=
    Measure.smul_finite _ (by simp)
  have hsum (s : Finset (WordIndex m)) :
      smoothed (∑ ij ∈ s, ENNReal.ofReal (atomWeight m beta ij) •
        Measure.dirac (C ij : Euc m)) t =
      ∑ ij ∈ s, ENNReal.ofReal (atomWeight m beta ij) •
        smoothed (Measure.dirac (C ij : Euc m)) t := by
    induction s using Finset.induction_on with
    | empty => simp [smoothed, Measure.zero_prod]
    | @insert ij s hij ih =>
      simp only [Finset.sum_insert hij]
      unfold smoothed at ih ⊢
      rw [Measure.add_prod, Measure.map_add _ _ (by fun_prop), ih,
        Measure.prod_smul_left, Measure.map_smul _ (by fun_prop)]
  unfold prior
  change smoothed (_ + _) t = _
  unfold smoothed
  rw [Measure.add_prod, Measure.map_add _ _ (by fun_prop),
    Measure.prod_smul_left, Measure.map_smul _ (by fun_prop)]
  congr 1
  exact hsum Finset.univ

theorem smoothed_prior_real_apply (hm : 1 ≤ m) (C : Book m)
    {beta : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) (t : ℝ) (s : Set (Euc m)) :
    (smoothed (prior C beta) t).real s =
      (1 - beta) * (smoothed (Cloud.reference m) t).real s +
        ∑ ij : WordIndex m, atomWeight m beta ij *
          (smoothed (Measure.dirac (C ij : Euc m)) t).real s := by
  classical
  have := Cloud.isProbabilityMeasure_reference hm
  have := isProbabilityMeasure_smoothed (Cloud.reference m) t
  have hp (ij : WordIndex m) := isProbabilityMeasure_smoothed (Measure.dirac (C ij : Euc m)) t
  rw [smoothed_prior_eq_mixture hm C beta t]
  simp only [Measure.real, Measure.add_apply, Measure.smul_apply, Measure.finsetSum_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (by apply ENNReal.sum_ne_top.mpr; intro ij _; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_sum (fun ij _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hbeta'),
    ENNReal.toReal_ofReal (atomWeight_nonneg hbeta _)]

theorem smoothed_word_private_mass {m : ℕ} (C : Book m) {t0 : ℝ}
    (ht0 : 0 < t0) (ij : WordIndex m) :
    1 - Real.exp (-witnessTailRate * m) ≤
      (smoothed (Measure.dirac (C ij : Euc m)) t0).real (privateSet C t0) := by
  rw [smoothed_dirac, Measure.real, Measure.map_apply (by fun_prop) (measurableSet_privateSet C t0)]
  have hsub : {g : Euc m | ‖Real.sqrt t0 • g‖ ≤ Cloud.witnessRadius m t0} ⊆
      (fun g : Euc m => (C ij : Euc m) + Real.sqrt t0 • g) ⁻¹' privateSet C t0 := by
    intro g hg
    refine ⟨ij, ?_⟩
    simpa using hg
  exact (gaussian_witness_probability ht0).trans (measureReal_mono hsub (measure_ne_top _ _))

/-- Every realized dense target keeps its private mass in the actual word-ball union. -/
theorem target_private_mass (hm : 1 ≤ m) (C : Book m) {beta t0 : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) (ht0 : 0 < t0) :
    beta * (1 - Real.exp (-witnessTailRate * m)) ≤
      (smoothed (prior C beta) t0).real (privateSet C t0) := by
  rw [smoothed_prior_real_apply hm C hbeta hbeta' t0]
  calc
    beta * (1 - Real.exp (-witnessTailRate * m)) =
        ∑ ij : WordIndex m, atomWeight m beta ij *
          (1 - Real.exp (-witnessTailRate * m)) := by rw [← Finset.sum_mul, sum_atomWeight hm]
    _ ≤ ∑ ij : WordIndex m, atomWeight m beta ij *
        (smoothed (Measure.dirac (C ij : Euc m)) t0).real (privateSet C t0) :=
      Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_left
        (smoothed_word_private_mass C ht0 ij) (atomWeight_nonneg hbeta ij)
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hbeta') measureReal_nonneg)

end
end DiffusionLower.Dense
