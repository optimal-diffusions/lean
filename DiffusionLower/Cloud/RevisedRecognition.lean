import DiffusionLower.Cloud.RevisedWords
import DiffusionLower.Cloud.RevisedRecognitionGaussian
import DiffusionLower.Cloud.Dilation

/-!
# Revised Lemma 2.6: exact terminal and false-recognition bounds

The actual decoder is the source's half-coordinate event. The word index
can be any finite type, as needed by both the hidden-size and dense books.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Cloud.Revised
noncomputable section

theorem measurableSet_joint_word_recognition {d : ℕ} {ι : Type*} [Countable ι] (δ : ℝ) :
    MeasurableSet {p : (ι → Word d) × Euc d | p.2 ∈ recognition δ (fun i => (p.1 i : Euc d))} := by
  classical
  let W := (ι → Word d) × Euc d
  let F (i : ι) : Set W := {p |
    ‖(1/2:ℝ) • undilate δ p.2 - (p.1 i : Euc d)‖^2 ≤ 3*(d:ℝ)/4}
  have heq : {p : W | p.2 ∈ recognition δ (fun i => (p.1 i : Euc d))} = ⋃ i, F i := by
    ext p
    simp [F,recognition,rawRecognition]
  rw [heq]
  apply MeasurableSet.iUnion
  intro i
  have hf : Measurable (fun p : W => p.1 i) :=
    (measurable_pi_apply i).comp (show Measurable (Prod.fst : W → (ι → Word d)) from measurable_fst)
  have hx : Measurable (fun p : W => (p.1 i : Euc d)) := measurable_subtype_coe.comp hf
  have hy : Measurable (fun q : Euc d => (1/2:ℝ) • undilate δ q) :=
    (measurable_const (a:=(1/2:ℝ))).smul (by unfold undilate; fun_prop)
  have hy' := hy.comp (show Measurable (Prod.snd : W → Euc d) from measurable_snd)
  change MeasurableSet {p : W |
    ‖(1/2:ℝ) • undilate δ p.2 - (p.1 i : Euc d)‖^2 ≤ 3*(d:ℝ)/4}
  exact measurableSet_le ((hy'.sub hx).norm.pow_const 2) measurable_const

theorem gaussian_pass_word {d : ℕ} (y : Word d) :
    1-Real.exp (-(d:ℝ)/20) ≤
      (stdGaussian (Euc d)).real {g | ‖g - (y : Euc d)‖^2 ≤ 3*(d:ℝ)} := by
  let S : Set (Euc d) := {g | ‖g - (y : Euc d)‖^2 ≤ 3*(d:ℝ)}
  have hS : MeasurableSet S := by
    unfold S
    exact measurableSet_le (by fun_prop) measurable_const
  have hsub : Sᶜ ⊆ {g : Euc d | 3*(d:ℝ) ≤ ‖g - (y : Euc d)‖^2} :=
    fun g h => by
      have hh : ¬ ‖g - (y : Euc d)‖^2 ≤ 3*(d:ℝ) := h
      exact (lt_of_not_ge hh).le
  have hbound := (measureReal_mono (μ:=stdGaussian (Euc d)) hsub (measure_ne_top _ _)).trans
    (gaussian_recognition_tail (y : Euc d) y.property)
  have hsum := measureReal_add_measureReal_compl (μ:=stdGaussian (Euc d)) hS
  have hu : (stdGaussian (Euc d)).real Set.univ = 1 := by simp [Measure.real]
  rw [hu] at hsum
  change 1-Real.exp (-(d:ℝ)/20) ≤ (stdGaussian (Euc d)).real S
  linarith

theorem raw_private_mass {d : ℕ} {ι : Type*} [Fintype ι] (Y : ι → Word d)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ν : Measure (Euc d)) [SFinite ν]
    (hν : (∑ i, ENNReal.ofReal (a i) • Measure.dirac (Y i : Euc d)) ≤ ν) :
    ENNReal.ofReal ((1-Real.exp (-(d:ℝ)/20)) * ∑ i, a i) ≤
      smoothed ν 1 (rawRecognition (fun i => (Y i : Euc d))) := by
  classical
  let p : ℝ := 1-Real.exp (-(d:ℝ)/20)
  have hp0 : 0 ≤ p :=
    sub_nonneg.mpr (Real.exp_le_one_iff.2 (by
      have hd0 : (0:ℝ) ≤ d := by positivity
      linarith))
  let Γ := rawRecognition (fun i => (Y i : Euc d))
  have hΓ : MeasurableSet Γ := measurableSet_rawRecognition _
  let h : Euc d → ℝ≥0∞ :=
    fun y => (stdGaussian (Euc d)) {g : Euc d | y + Real.sqrt 1 • g ∈ Γ}
  have hword (i : ι) : ENNReal.ofReal p ≤ h (Y i : Euc d) := by
    have hsub : {g : Euc d | ‖g - (Y i : Euc d)‖^2 ≤ 3*(d:ℝ)}
        ⊆ {g : Euc d | (Y i : Euc d) + Real.sqrt 1 • g ∈ Γ} := by
      intro g hg
      refine ⟨i, ?_⟩
      rw [Real.sqrt_one, one_smul, show (1/2:ℝ) • ((Y i : Euc d)+g) - (Y i : Euc d) =
        (1/2:ℝ) • (g-(Y i : Euc d)) by module]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), mul_pow]
      have hg' : ‖g - (Y i : Euc d)‖^2 ≤ 3*(d:ℝ) := hg
      nlinarith only [hg']
    refine le_trans ?_ (measure_mono hsub)
    have hprob := gaussian_pass_word (Y i)
    exact (ENNReal.ofReal_le_ofReal hprob).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hmeasH : Measurable h := by
    have hf : Measurable fun q : Euc d × Euc d => q.1 + Real.sqrt 1 • q.2 := by fun_prop
    exact measurable_measure_prodMk_left (hf hΓ)
  rw [DiffusionLower.Cloud.smoothed_apply ν 1 hΓ]
  refine le_trans ?_ (lintegral_mono' hν (le_refl h))
  rw [lintegral_finsetSum_measure]
  have hsum (i : ι) : ENNReal.ofReal (a i) * ENNReal.ofReal p
      ≤ ∫⁻ y, h y ∂(ENNReal.ofReal (a i) • Measure.dirac (Y i : Euc d)) := by
    rw [lintegral_smul_measure, lintegral_dirac' _ hmeasH]
    exact mul_le_mul' (le_refl _) (hword i)
  calc
    ENNReal.ofReal (p * ∑ i, a i)
        = ∑ i : ι, ENNReal.ofReal (a i) * ENNReal.ofReal p := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hp0 (ha i))]
          exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul hp0, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hsum i

theorem recognition_mass_dilation {d : ℕ} {ι : Type*} [Countable ι]
    {δ : ℝ} (hδ : 0 < δ) (ν : Measure (Euc d)) [SFinite ν] (Y : ι → Euc d) :
    smoothed (DiffusionLower.Cloud.dilate (Real.sqrt δ) ν) δ (recognition δ Y) =
      smoothed ν 1 (rawRecognition Y) := by
  rw [DiffusionLower.Cloud.smoothed_dilate (Real.sqrt_pos.2 hδ) hδ,
    Real.sq_sqrt hδ.le, div_self hδ.ne', DiffusionLower.Cloud.dilate,
    Measure.map_apply (by fun_prop) (measurableSet_recognition δ Y)]
  congr 1
  ext x
  change (undilate δ (dilate δ x) ∈ rawRecognition Y) ↔ _
  rw [undilate_dilate hδ]

theorem fixed_output_recognition_le_card {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι]
    (δ : ℝ) (x : Euc d) :
    (wordsLaw d ι).real {Y : ι → Word d | x ∈ recognition δ (fun i => (Y i : Euc d))}
      ≤ (Fintype.card ι : ℝ) * (2*Real.exp (-falseHitRate*d)) := by
  let _ := isProbabilityMeasure_wordsLaw hd ι
  classical
  let v := undilate δ x
  let S : Set (Euc d) := {y | ‖(1/2:ℝ) • v-y‖^2 ≤ 3*(d:ℝ)/4}
  have hS : MeasurableSet S := by
    unfold S
    exact measurableSet_le (by fun_prop) measurable_const
  let G (i : ι) : Set (ι → Word d) := (fun Y => (Y i : Euc d)) ⁻¹' S
  have hSet : {Y : ι → Word d | x ∈ recognition δ (fun i => (Y i : Euc d))} =
      ⋃ i, G i := by
    ext Y
    simp [G,S,recognition,rawRecognition,v]
  rw [hSet]
  apply (measureReal_iUnion_fintype_le _).trans
  have hB (i : ι) : (wordsLaw d ι).real (G i) ≤ 2*Real.exp (-falseHitRate*d) := by
    have heval : Measurable (fun Y : ι → Word d => Y i) := measurable_pi_apply i
    have hMeas : Measurable (fun Y : ι → Word d => (Y i : Euc d)) :=
      (measurable_subtype_coe : Measurable (Subtype.val : Word d → Euc d)).comp heval
    have hmap := map_wordsLaw_eval hd i
    rw [Measure.real, ← Measure.map_apply hMeas hS, hmap]
    exact reference_false_hit hd v
  calc
    _ ≤ ∑ _i : ι, 2*Real.exp (-falseHitRate*d) := Finset.sum_le_sum fun i _ => hB i
    _ = _ := by simp

theorem fixed_output_recognition_exponential {d : ℕ} (hd : 0 < d)
    {ι : Type*} [Fintype ι] (δ κ : ℝ) (hn : (Fintype.card ι : ℝ) ≤ Real.exp (κ*d))
    (x : Euc d) :
    (wordsLaw d ι).real {Y : ι → Word d | x ∈ recognition δ (fun i => (Y i : Euc d))}
      ≤ 2*Real.exp (-(falseHitRate-κ)*d) := by
  refine (fixed_output_recognition_le_card hd δ x).trans ?_
  calc
    _ ≤ Real.exp (κ*d)*(2*Real.exp (-falseHitRate*d)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 2*(Real.exp (κ*d)*Real.exp (-falseHitRate*d)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

end
end DiffusionLower.Cloud.Revised
