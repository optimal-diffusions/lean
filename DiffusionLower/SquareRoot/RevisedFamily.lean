import DiffusionLower.SquareRoot.RevisedHidden
import DiffusionLower.SquareRoot.RevisedOracle
import DiffusionLower.Cloud.RevisedRecognition

/-! Actual measurable revised hidden oracle and recognition family. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.SquareRoot.Revised

variable {m : ℕ} {κ w : ℝ}

def hiddenOracle (h : Hidden m κ w) (esc : ℝ) : Field m := oracle h.2 esc

def hiddenRevealingSet (h : Hidden m κ w) (esc : ℝ) : Set (Query m) :=
  revealingSet h.2 esc

def hiddenPrivateSet (h : Hidden m κ w) (δ : ℝ) : Set (Euc m) :=
  DiffusionLower.Cloud.Revised.recognition δ (fun i => (h.2 i : Euc m))

theorem measurable_hiddenOracle (hm : 1 ≤ m) (esc : ℝ) :
    Measurable (fun p : Hidden m κ w × Query m => hiddenOracle p.1 esc p.2.1 p.2.2) :=
  measurable_hidden_joint
    (fun ell (S : Cloud m (size w ell)) (q : Query m) => oracle S esc q.1 q.2)
    (fun ell => measurable_oracle hm (size w ell) esc)

theorem measurableSet_joint_hiddenRevealingSet (hm : 1 ≤ m) (esc : ℝ) :
    MeasurableSet {p : Hidden m κ w × Query m | p.2 ∈ hiddenRevealingSet p.1 esc} := by
  have hE := measurable_hidden_joint (κ := κ) (w := w)
    (fun ell (S : Cloud m (size w ell)) (q : Query m) => energy S q.1 q.2)
    (fun ell => measurable_energy hm (size w ell))
  exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (measurableSet_lt measurable_const hE)

theorem measurableSet_joint_hiddenPrivateSet (δ : ℝ) :
    MeasurableSet {p : Hidden m κ w × Euc m | p.2 ∈ hiddenPrivateSet p.1 δ} := by
  classical
  let f : ∀ ell : Fin (count m κ w), Cloud m (size w ell) → Euc m → ℝ :=
    fun _ S x => if x ∈ DiffusionLower.Cloud.Revised.recognition δ (fun i => (S i : Euc m)) then 1 else 0
  have hf (ell : Fin (count m κ w)) :
      Measurable (fun p : Cloud m (size w ell) × Euc m => f ell p.1 p.2) :=
    Measurable.ite (DiffusionLower.Cloud.Revised.measurableSet_joint_word_recognition δ)
      measurable_const measurable_const
  have h := measurableSet_eq_fun (measurable_hidden_joint f hf)
    (measurable_const : Measurable (fun _ : Hidden m κ w × Euc m => (1 : ℝ)))
  have he : {p : Hidden m κ w × Euc m | f p.1.1 p.1.2 p.2 = (1 : ℝ)} =
      {p : Hidden m κ w × Euc m | p.2 ∈ hiddenPrivateSet p.1 δ} := by
    ext p
    simp [f, hiddenPrivateSet]
  rwa [he] at h

/-- The actual half empirical mixture passes via any one of its own words. -/
theorem hidden_private_mass_ge (hm : 1 ≤ m) (hw : 0 ≤ w) (h : Hidden m κ w)
    {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal ((1-Real.exp (-(m:ℝ)/20))/2) ≤
      smoothed (DiffusionLower.Cloud.dilate (Real.sqrt δ) (hiddenPrior h)) δ (hiddenPrivateSet h δ) := by
  let n := size w h.1
  have hn : 0 < n := SquareRoot.cloudSize_pos hw h.1
  let _ := isProbabilityMeasure_hiddenPrior hw hm h
  rw [hiddenPrivateSet, DiffusionLower.Cloud.Revised.recognition_mass_dilation hδ]
  let a : Fin n → ℝ := fun _ => (1/2)*(n:ℝ)⁻¹
  have ha : ∀ i, 0 ≤ a i := fun _ => by dsimp [a]; positivity
  have hsum : ∑ i, a i = 1/2 := by
    unfold a
    rw [← Finset.mul_sum]
    simp only [SquareRoot.sum_empiricalWeight hn, mul_one]
  have hsub : (∑ i, ENNReal.ofReal (a i) • Measure.dirac (h.2 i : Euc m)) ≤ hiddenPrior h := by
    simp only [a, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2), mul_smul]
    rw [← Finset.smul_sum]
    change ENNReal.ofReal (1/2) • empiricalPrior h.2 ≤ mixturePrior h.2
    unfold mixturePrior
    have hhalf : ENNReal.ofReal (1/2) = (2:ℝ≥0∞)⁻¹ := by
      rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
      norm_num
    rw [hhalf]
    gcongr
    exact Measure.le_add_left le_rfl
  have hmass := DiffusionLower.Cloud.Revised.raw_private_mass h.2 a ha (hiddenPrior h) hsub
  rw [hsum] at hmass
  simpa only [div_eq_mul_inv, one_div, mul_one, one_mul] using hmass

set_option maxHeartbeats 700000 in
theorem hiddenLaw_private_hit_le (hm : 1 ≤ m) (hw : 0 < w) (hκ : 0 ≤ κ)
    (δ : ℝ) (x : Euc m) :
    (hiddenLaw m κ w).real {h | x ∈ hiddenPrivateSet h δ} ≤
      2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-κ)*m) := by
  have hs : MeasurableSet {h : Hidden m κ w | x ∈ hiddenPrivateSet h δ} := by
    let S : Set (Hidden m κ w × Euc m) := {p | p.2 ∈ hiddenPrivateSet p.1 δ}
    have hS : MeasurableSet S := measurableSet_joint_hiddenPrivateSet (m:=m) (κ:=κ) (w:=w) δ
    let f : Hidden m κ w → Hidden m κ w × Euc m := fun h => (h,x)
    have hf : Measurable f := measurable_id.prodMk measurable_const
    change MeasurableSet (f ⁻¹' S)
    exact hf hS
  rw [hiddenLaw_real_apply hm hs]
  calc
    _ ≤ ∑ _ell : Fin (count m κ w), (count m κ w : ℝ)⁻¹ *
        (2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-κ)*m)) := by
      apply Finset.sum_le_sum
      intro ell _
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hcap : (Fintype.card (Fin (size w ell)) : ℝ) ≤ Real.exp (κ*m) := by
        simpa only [Fintype.card_fin] using literal_size_cap hκ hw ell
      exact DiffusionLower.Cloud.Revised.fixed_output_recognition_exponential
        (show 0 < m by omega) δ κ hcap x
    _ = _ := by
      rw [← Finset.sum_mul, SquareRoot.sum_empiricalWeight (count_pos m κ w), one_mul]

end DiffusionLower.SquareRoot.Revised
