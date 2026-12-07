import DiffusionLower.SquareRoot.Hidden
import DiffusionLower.SquareRoot.RevisedConstruction
import DiffusionLower.SquareRoot.RevisedGrid

/-! The revised dependent uniform hidden index and literal half-public targets. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.SquareRoot.Revised

abbrev Hidden (m : ℕ) (κ w : ℝ) :=
  Σ ell : Fin (count m κ w), Cloud m (size w ell)

def hiddenLaw (m : ℕ) (κ w : ℝ) : Measure (Hidden m κ w) :=
  ∑ ell : Fin (count m κ w), ENNReal.ofReal ((count m κ w : ℝ)⁻¹) •
    (cloudLaw m (size w ell)).map (fun S => (⟨ell,S⟩ : Hidden m κ w))

def hiddenPrior {m : ℕ} {κ w : ℝ} (h : Hidden m κ w) : Measure (Euc m) :=
  mixturePrior h.2

theorem isProbabilityMeasure_hiddenLaw {m : ℕ} (hm : 1 ≤ m) (κ w : ℝ) :
    IsProbabilityMeasure (hiddenLaw m κ w) := by
  have hp (ell : Fin (count m κ w)) := isProbabilityMeasure_cloudLaw (N := size w ell) hm
  have hp' (ell : Fin (count m κ w)) :
      IsProbabilityMeasure ((cloudLaw m (size w ell)).map
        (fun S : Cloud m (size w ell) => (⟨ell,S⟩ : Hidden m κ w))) := by
    have hmeas : Measurable
        (fun S : Cloud m (size w ell) => (⟨ell,S⟩ : Hidden m κ w)) :=
      measurable_sigma_mk ell
    exact (Measure.isProbabilityMeasure_map_iff
      (μ := cloudLaw m (size w ell)) hmeas.aemeasurable).mpr (hp ell)
  constructor
  simp only [hiddenLaw, Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg (count m κ w))),
    SquareRoot.sum_empiricalWeight (count_pos m κ w), ENNReal.ofReal_one]

theorem hiddenLaw_apply {m : ℕ} {κ w : ℝ} {s : Set (Hidden m κ w)} (hs : MeasurableSet s) :
    hiddenLaw m κ w s = ∑ ell : Fin (count m κ w),
      ENNReal.ofReal ((count m κ w : ℝ)⁻¹) *
        cloudLaw m (size w ell) {S | (⟨ell,S⟩ : Hidden m κ w) ∈ s} := by
  simp only [hiddenLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_sigma_mk _) hs]
  rfl

theorem measurable_hidden_index (m : ℕ) (κ w : ℝ) :
    Measurable (fun h : Hidden m κ w => h.1) :=
  measurable_sigma_elim (fun _ => measurable_const)

/-- The hidden size index is exactly uniform; each selected cloud has its own iid law. -/
theorem hiddenLaw_index {m : ℕ} (hm : 1 ≤ m) (κ w : ℝ) (ell : Fin (count m κ w)) :
    hiddenLaw m κ w {h | h.1 = ell} = ENNReal.ofReal ((count m κ w : ℝ)⁻¹) := by
  classical
  have hs : MeasurableSet {h : Hidden m κ w | h.1 = ell} :=
    measurableSet_eq_fun (measurable_hidden_index m κ w) measurable_const
  rw [hiddenLaw_apply hs]
  have hp (j : Fin (count m κ w)) := isProbabilityMeasure_cloudLaw (N := size w j) hm
  simp only [Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single ell]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem isProbabilityMeasure_hiddenPrior {m : ℕ} {κ w : ℝ} (hw : 0 ≤ w)
    (hm : 1 ≤ m) (h : Hidden m κ w) : IsProbabilityMeasure (hiddenPrior h) :=
  isProbabilityMeasure_mixturePrior hm (SquareRoot.cloudSize_pos hw h.1) h.2

/-- A total measurable projection onto a selected fiber, with a harmless
zero-cloud value off that fiber. It is used only to prove joint measurability. -/
def zeroCloud (m N : ℕ) : Cloud m N := fun _ =>
  ⟨0, by simp only [DiffusionLower.Cloud.Revised.publicBall, Metric.mem_closedBall, dist_self]; positivity⟩

def selectCloud {m : ℕ} {κ w : ℝ} (ell : Fin (count m κ w))
    (h : Hidden m κ w) : Cloud m (size w ell) :=
  if he : h.1 = ell then he ▸ h.2 else zeroCloud m (size w ell)

theorem selectCloud_mk {m : ℕ} {κ w : ℝ} (ell : Fin (count m κ w))
    (S : Cloud m (size w ell)) : selectCloud ell ⟨ell,S⟩ = S := by
  simp [selectCloud]

theorem measurable_selectCloud {m : ℕ} {κ w : ℝ} (ell : Fin (count m κ w)) :
    Measurable (selectCloud ell : Hidden m κ w → Cloud m (size w ell)) := by
  apply measurable_sigma_elim
  intro j
  by_cases hj : j = ell
  · subst j
    convert (measurable_id : Measurable (fun S : Cloud m (size w ell) => S)) using 1
    funext S
    exact selectCloud_mk ell S
  · simpa only [selectCloud, hj, dite_false] using
      (measurable_const : Measurable
        (fun _ : Cloud m (size w j) => zeroCloud m (size w ell)))

/-- A finite dependent family remains jointly measurable with an arbitrary
query parameter. Only finite sums and measurable fiber projections are used. -/
theorem measurable_hidden_joint {m : ℕ} {κ w : ℝ} {Q A : Type*}
    [MeasurableSpace Q] [NormedAddCommGroup A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (f : ∀ ell : Fin (count m κ w), Cloud m (size w ell) → Q → A)
    (hf : ∀ ell : Fin (count m κ w), Measurable (fun p : Cloud m (size w ell) × Q => f ell p.1 p.2)) :
    Measurable (fun p : Hidden m κ w × Q => f p.1.1 p.1.2 p.2) := by
  classical
  have he : (fun p : Hidden m κ w × Q => f p.1.1 p.1.2 p.2) =
      fun p => ∑ ell : Fin (count m κ w),
        if p.1.1 = ell then f ell (selectCloud ell p.1) p.2 else 0 := by
    funext p
    symm
    rw [Finset.sum_eq_single p.1.1]
    · simp [selectCloud]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [he]
  apply Finset.measurable_sum
  intro ell _
  exact Measurable.ite
    (measurableSet_eq_fun ((measurable_hidden_index m κ w).comp measurable_fst) measurable_const)
    ((hf ell).comp (((measurable_selectCloud ell).comp measurable_fst).prodMk measurable_snd))
    measurable_const

theorem hiddenLaw_real_apply {m : ℕ} (hm : 1 ≤ m) {κ w : ℝ}
    {s : Set (Hidden m κ w)} (hs : MeasurableSet s) :
    (hiddenLaw m κ w).real s = ∑ ell : Fin (count m κ w),
      (count m κ w : ℝ)⁻¹ *
        (cloudLaw m (size w ell)).real {S | (⟨ell,S⟩ : Hidden m κ w) ∈ s} := by
  have hp (ell : Fin (count m κ w)) := isProbabilityMeasure_cloudLaw (N := size w ell) hm
  rw [Measure.real, hiddenLaw_apply hs,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)), Measure.real]

end DiffusionLower.SquareRoot.Revised
