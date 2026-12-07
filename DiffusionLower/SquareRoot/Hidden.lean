import DiffusionLower.SquareRoot.Construction
import DiffusionLower.SquareRoot.Grid

/-! # A uniform private choice of genuinely varying finite cloud sizes -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.SquareRoot
noncomputable section

/-- Measurability from a dependent sum is exactly fiberwise measurability. -/
theorem measurable_sigma_elim {I : Type*} {B : I → Type*} {A : Type*}
    [mB : ∀ i, MeasurableSpace (B i)] [mA : MeasurableSpace A] {f : (Σ i, B i) → A}
    (hf : ∀ i, Measurable (fun b : B i => f ⟨i,b⟩)) : Measurable f := by
  rw [measurable_iff_le_map]
  change mA ≤ (⨅ i, (mB i).map (Sigma.mk i)).map f
  rw [MeasurableSpace.map_iInf]
  apply le_iInf
  intro i
  rw [MeasurableSpace.map_comp]
  exact (hf i).le_map

theorem measurable_sigma_mk {I : Type*} {B : I → Type*}
    [∀ i, MeasurableSpace (B i)] (i : I) : Measurable (Sigma.mk i : B i → Σ j, B j) := by
  rw [measurable_iff_le_map]
  exact iInf_le _ i

abbrev Hidden (m : ℕ) (w : ℝ) :=
  Σ ell : Fin (sizeCount m w), Cloud m (cloudSize w ell)

def hiddenLaw (m : ℕ) (w : ℝ) : Measure (Hidden m w) :=
  ∑ ell : Fin (sizeCount m w), ENNReal.ofReal ((sizeCount m w : ℝ)⁻¹) •
    (cloudLaw m (cloudSize w ell)).map (fun S => (⟨ell,S⟩ : Hidden m w))

def hiddenPrior {m : ℕ} {w : ℝ} (h : Hidden m w) : Measure (Euc m) :=
  empiricalPrior h.2

theorem isProbabilityMeasure_hiddenLaw {m : ℕ} (hm : 1 ≤ m) (w : ℝ) :
    IsProbabilityMeasure (hiddenLaw m w) := by
  have hp (ell : Fin (sizeCount m w)) := isProbabilityMeasure_cloudLaw hm (cloudSize w ell)
  have hp' (ell : Fin (sizeCount m w)) :
      IsProbabilityMeasure ((cloudLaw m (cloudSize w ell)).map
        (fun S : Cloud m (cloudSize w ell) => (⟨ell,S⟩ : Hidden m w))) := by
    have hmeas : Measurable
        (fun S : Cloud m (cloudSize w ell) => (⟨ell,S⟩ : Hidden m w)) :=
      measurable_sigma_mk ell
    exact (Measure.isProbabilityMeasure_map_iff
      (μ := cloudLaw m (cloudSize w ell)) hmeas.aemeasurable).mpr (hp ell)
  constructor
  simp only [hiddenLaw, Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg (sizeCount m w))),
    sum_empiricalWeight (sizeCount_pos m w), ENNReal.ofReal_one]

theorem hiddenLaw_apply {m : ℕ} {w : ℝ} {s : Set (Hidden m w)} (hs : MeasurableSet s) :
    hiddenLaw m w s = ∑ ell : Fin (sizeCount m w),
      ENNReal.ofReal ((sizeCount m w : ℝ)⁻¹) *
        cloudLaw m (cloudSize w ell) {S | (⟨ell,S⟩ : Hidden m w) ∈ s} := by
  simp only [hiddenLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_sigma_mk _) hs]
  rfl

theorem measurable_hidden_index (m : ℕ) (w : ℝ) :
    Measurable (fun h : Hidden m w => h.1) :=
  measurable_sigma_elim (fun _ => measurable_const)

/-- The hidden size index is exactly uniform; each selected cloud has its own iid law. -/
theorem hiddenLaw_index {m : ℕ} (hm : 1 ≤ m) (w : ℝ) (ell : Fin (sizeCount m w)) :
    hiddenLaw m w {h | h.1 = ell} = ENNReal.ofReal ((sizeCount m w : ℝ)⁻¹) := by
  classical
  have hs : MeasurableSet {h : Hidden m w | h.1 = ell} :=
    measurableSet_eq_fun (measurable_hidden_index m w) measurable_const
  rw [hiddenLaw_apply hs]
  have hp (j : Fin (sizeCount m w)) := isProbabilityMeasure_cloudLaw hm (cloudSize w j)
  simp only [Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single ell]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem isProbabilityMeasure_hiddenPrior {m : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (h : Hidden m w) : IsProbabilityMeasure (hiddenPrior h) :=
  isProbabilityMeasure_empiricalPrior (cloudSize_pos hw h.1) h.2

/-- A total measurable projection onto a selected fiber, with a harmless
zero-cloud value off that fiber. It is used only to prove joint measurability. -/
def zeroCloud (m N : ℕ) : Cloud m N := fun _ =>
  ⟨0, by simp only [Cloud.publicBall, Metric.mem_closedBall, dist_self]; positivity⟩

def selectCloud {m : ℕ} {w : ℝ} (ell : Fin (sizeCount m w))
    (h : Hidden m w) : Cloud m (cloudSize w ell) :=
  if he : h.1 = ell then he ▸ h.2 else zeroCloud m (cloudSize w ell)

theorem selectCloud_mk {m : ℕ} {w : ℝ} (ell : Fin (sizeCount m w))
    (S : Cloud m (cloudSize w ell)) : selectCloud ell ⟨ell,S⟩ = S := by
  simp [selectCloud]

theorem measurable_selectCloud {m : ℕ} {w : ℝ} (ell : Fin (sizeCount m w)) :
    Measurable (selectCloud ell : Hidden m w → Cloud m (cloudSize w ell)) := by
  apply measurable_sigma_elim
  intro j
  by_cases hj : j = ell
  · subst j
    convert (measurable_id : Measurable (fun S : Cloud m (cloudSize w ell) => S)) using 1
    funext S
    exact selectCloud_mk ell S
  · simpa only [selectCloud, hj, dite_false] using
      (measurable_const : Measurable
        (fun _ : Cloud m (cloudSize w j) => zeroCloud m (cloudSize w ell)))

/-- A finite dependent family remains jointly measurable with an arbitrary
query parameter. Only finite sums and measurable fiber projections are used. -/
theorem measurable_hidden_joint {m : ℕ} {w : ℝ} {Q A : Type*}
    [MeasurableSpace Q] [NormedAddCommGroup A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (f : ∀ ell : Fin (sizeCount m w), Cloud m (cloudSize w ell) → Q → A)
    (hf : ∀ ell : Fin (sizeCount m w), Measurable (fun p : Cloud m (cloudSize w ell) × Q => f ell p.1 p.2)) :
    Measurable (fun p : Hidden m w × Q => f p.1.1 p.1.2 p.2) := by
  classical
  have he : (fun p : Hidden m w × Q => f p.1.1 p.1.2 p.2) =
      fun p => ∑ ell : Fin (sizeCount m w),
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
    (measurableSet_eq_fun ((measurable_hidden_index m w).comp measurable_fst) measurable_const)
    ((hf ell).comp (((measurable_selectCloud ell).comp measurable_fst).prodMk measurable_snd))
    measurable_const

end
end DiffusionLower.SquareRoot
