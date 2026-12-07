import DiffusionLower.SquareRoot.Hidden
import DiffusionLower.SquareRoot.ScoreBudget
import DiffusionLower.SquareRoot.PrivateWitness

/-! # The actual uniform hidden-size family of priors, fields and events -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.SquareRoot
noncomputable section

def hiddenOracle {m : ℕ} {w : ℝ} (h : Hidden m w) (t0 esc : ℝ) : Field m :=
  oracle h.2 t0 esc

def hiddenRevealingSet {m : ℕ} {w : ℝ} (h : Hidden m w) (t0 esc : ℝ) : Set (Query m) :=
  revealingSet h.2 t0 esc

def hiddenPrivateSet {m : ℕ} {w : ℝ} (h : Hidden m w) (t0 : ℝ) : Set (Euc m) :=
  privateSet h.2 t0

theorem measurable_hiddenOracle {m : ℕ} (hm : 1 ≤ m) (w t0 esc : ℝ) :
    Measurable (fun p : Hidden m w × Query m => hiddenOracle p.1 t0 esc p.2.1 p.2.2) :=
  measurable_hidden_joint (fun ell (S : Cloud m (cloudSize w ell)) (q : Query m) => oracle S t0 esc q.1 q.2)
    (fun ell => measurable_oracle hm (cloudSize w ell) t0 esc)

theorem measurableSet_joint_hiddenRevealingSet {m : ℕ} (hm : 1 ≤ m) (w t0 esc : ℝ) :
    MeasurableSet {p : Hidden m w × Query m | p.2 ∈ hiddenRevealingSet p.1 t0 esc} := by
  have hE := measurable_hidden_joint
    (fun ell (S : Cloud m (cloudSize w ell)) (q : Query m) => energy S q.1 q.2)
    (fun ell => measurable_energy hm (cloudSize w ell))
  exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt measurable_const hE)

theorem hiddenOracle_eq_reference_of_not_mem {m : ℕ} {w : ℝ} (h : Hidden m w)
    {t0 esc : ℝ} (ht0 : 0 < t0) (hesc : 0 < esc) (q : Query m)
    (hq : q ∉ hiddenRevealingSet h t0 esc) :
    (hiddenOracle h t0 esc).onQueries q = (referenceField m).onQueries q :=
  oracle_eq_reference_of_not_mem h.2 ht0 hesc q hq

theorem hiddenOracle_score_energy_le {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 0 ≤ w)
    (h : Hidden m w) {t0 t esc : ℝ} (ht0 : 0 < t0) (htt0 : t0 ≤ t) (hesc : 0 < esc) :
    ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal
      (‖hiddenOracle h t0 esc t x-exactScore (hiddenPrior h) t x‖^2)
      ∂smoothed (hiddenPrior h) t ≤ ENNReal.ofReal (esc^2/2) :=
  oracle_score_energy_le hm (cloudSize_pos hw h.1) h.2 ht0 htt0 hesc

theorem measurableSet_joint_hiddenPrivateSet (m : ℕ) (w t0 : ℝ) :
    MeasurableSet {p : Hidden m w × Euc m | p.2 ∈ hiddenPrivateSet p.1 t0} := by
  classical
  let f : ∀ ell : Fin (sizeCount m w), Cloud m (cloudSize w ell) → Euc m → ℝ :=
    fun _ S x => if x ∈ privateSet S t0 then 1 else 0
  have hf (ell : Fin (sizeCount m w)) :
      Measurable (fun p : Cloud m (cloudSize w ell) × Euc m => f ell p.1 p.2) :=
    Measurable.ite (measurableSet_joint_privateSet _ _ _) measurable_const measurable_const
  have h := measurableSet_eq_fun (measurable_hidden_joint f hf)
    (measurable_const : Measurable (fun _ : Hidden m w × Euc m => (1 : ℝ)))
  have he : {p : Hidden m w × Euc m | f p.1.1 p.1.2 p.2 = (1 : ℝ)} =
      {p : Hidden m w × Euc m | p.2 ∈ hiddenPrivateSet p.1 t0} := by
    ext p
    simp [f, hiddenPrivateSet]
  rwa [he] at h

theorem hidden_private_mass_ge {m : ℕ} {w : ℝ} (hw : 0 ≤ w) (h : Hidden m w)
    {t0 : ℝ} (ht0 : 0 < t0) :
    ENNReal.ofReal (1-(2/Real.exp 1)^((m : ℝ)/2)) ≤
      smoothed (hiddenPrior h) t0 (hiddenPrivateSet h t0) :=
  private_mass_ge (cloudSize_pos hw h.1) h.2 ht0

theorem hiddenLaw_real_apply {m : ℕ} (hm : 1 ≤ m) {w : ℝ}
    {s : Set (Hidden m w)} (hs : MeasurableSet s) :
    (hiddenLaw m w).real s = ∑ ell : Fin (sizeCount m w),
      (sizeCount m w : ℝ)⁻¹ *
        (cloudLaw m (cloudSize w ell)).real {S | (⟨ell,S⟩ : Hidden m w) ∈ s} := by
  have hp (ell : Fin (sizeCount m w)) := isProbabilityMeasure_cloudLaw hm (cloudSize w ell)
  rw [Measure.real, hiddenLaw_apply hs,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)), Measure.real]

theorem hiddenLaw_private_hit_le {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w)
    {t0 : ℝ} (ht0 : 0 < t0) (x : Euc m) :
    (hiddenLaw m w).real {h | x ∈ hiddenPrivateSet h t0} ≤
      Real.exp m * (2*(2*Real.exp 1*t0)^((m : ℝ)/2)) := by
  have hs : MeasurableSet {h : Hidden m w | x ∈ hiddenPrivateSet h t0} := by
    have h := (measurableSet_joint_hiddenPrivateSet m w t0).preimage
      (show Measurable (fun h : Hidden m w => (h,x)) from by fun_prop)
    exact h
  rw [hiddenLaw_real_apply hm hs]
  calc
    _ ≤ ∑ _ell : Fin (sizeCount m w), (sizeCount m w : ℝ)⁻¹ *
        (Real.exp m * (2*(2*Real.exp 1*t0)^((m : ℝ)/2))) := by
      apply Finset.sum_le_sum
      intro ell _
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact (cloudLaw_private_hit_le hm (cloudSize w ell) ht0 x).trans
        (mul_le_mul_of_nonneg_right (cloudSize_le_exp hw ell) (by positivity))
    _ = _ := by
      rw [← Finset.sum_mul, sum_empiricalWeight (sizeCount_pos m w), one_mul]

/-- The public support promise holds for every hidden index and realized cloud. -/
theorem ae_norm_hiddenPrior_le {m : ℕ} {w : ℝ} (h : Hidden m w) :
    ∀ᵐ y ∂hiddenPrior h, ‖y‖ ≤ 3*Real.sqrt m :=
  ae_norm_empiricalPrior_le h.2

theorem memLp_id_hiddenPrior {m : ℕ} {w : ℝ} (hw : 0 ≤ w) (h : Hidden m w) :
    MemLp id 2 (hiddenPrior h) :=
  memLp_id_empiricalPrior (cloudSize_pos hw h.1) h.2

/-- The literal local oracle satisfies the full measurable-field model. -/
theorem isAdmissibleField_hiddenOracle {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 0 ≤ w)
    (h : Hidden m w) {t0 esc : ℝ} (ht0 : 0 < t0) (hesc : 0 < esc) :
    IsAdmissibleField m t0 esc (hiddenPrior h) (hiddenOracle h t0 esc) where
  measurable := (measurable_hiddenOracle hm w t0 esc).comp
    (measurable_const.prodMk measurable_id)
  score_error := fun t htt0 =>
    (hiddenOracle_score_energy_le hm hw h ht0 htt0 hesc).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg esc]))

/-- Any independent output law obeys the same private-event hit bound. -/
theorem independent_output_hidden_private_hit_le {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 0 < w)
    {t0 : ℝ} (ht0 : 0 < t0) (Q : Measure (Euc m)) [IsProbabilityMeasure Q] :
    ((hiddenLaw m w).prod Q).real {p | p.2 ∈ hiddenPrivateSet p.1 t0} ≤
      Real.exp m * (2*(2*Real.exp 1*t0)^((m : ℝ)/2)) := by
  have := isProbabilityMeasure_hiddenLaw hm w
  let H : ℝ := Real.exp m * (2*(2*Real.exp 1*t0)^((m : ℝ)/2))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hb (x : Euc m) : (hiddenLaw m w) {h | x ∈ hiddenPrivateSet h t0} ≤ ENNReal.ofReal H := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hiddenLaw_private_hit_le hm hw ht0 x)
  have h : ((hiddenLaw m w).prod Q) {p | p.2 ∈ hiddenPrivateSet p.1 t0} ≤ ENNReal.ofReal H := by
    rw [Measure.prod_apply_symm (measurableSet_joint_hiddenPrivateSet m w t0)]
    exact (lintegral_mono fun x => hb x).trans_eq (by simp)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal hH, H, Measure.real] using hr

end
end DiffusionLower.SquareRoot
