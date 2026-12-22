import SqrtDiffusion.CurrentMatching.KernelModel
import DiffusionLower.CurrentManuscript.Classes

/-! Literal positive-variance history policies and their restricted-class
termination, output, and worst-case expected query count. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion.CurrentMatching.KernelCompiler

/-- A positive-domain field with the actual all-time error promise is an
input of the current class after the measurable zero extension. -/
def inputOfPositive {d : ℕ} {D δ esc : ℝ} (hδ : 0 < δ)
    (π : Measure (Euc d)) (hπ : IsAdmissiblePrior d D δ π)
    (f : PositiveQuery d → Euc d) (hf : Measurable f)
    (herr : ∀ t (ht : 0 < t), ENNReal.ofReal t *
      ∫⁻ x, ENNReal.ofReal (‖f ⟨(t,x),ht⟩ - exactScore π t x‖^2) ∂smoothed π t ≤
        ENNReal.ofReal (esc^2)) : Input d D δ esc where
  prior := π
  prior_ok := hπ
  field := Field.ofPositive f
  field_ok := IsAdmissibleField.ofPositive hδ hf (fun t ht => herr t (hδ.trans_le ht))

theorem inputOfPositive_allTime {d : ℕ} {D δ esc : ℝ} (hδ : 0 < δ)
    (π : Measure (Euc d)) (hπ : IsAdmissiblePrior d D δ π)
    (f : PositiveQuery d → Euc d) (hf : Measurable f)
    (herr : ∀ t (ht : 0 < t), ENNReal.ofReal t *
      ∫⁻ x, ENNReal.ofReal (‖f ⟨(t,x),ht⟩ - exactScore π t x‖^2) ∂smoothed π t ≤
        ENNReal.ofReal (esc^2)) :
    AllTimeScoreError (inputOfPositive hδ π hπ f hf herr) := by
  intro t ht
  simpa [inputOfPositive,Field.ofPositive,ht] using herr t ht

theorem inputOfPositive_oracle {d : ℕ} {D δ esc : ℝ} (hδ : 0 < δ)
    (π : Measure (Euc d)) (hπ : IsAdmissiblePrior d D δ π)
    (f : PositiveQuery d → Euc d) (hf : Measurable f)
    (herr : ∀ t (ht : 0 < t), ENNReal.ofReal t *
      ∫⁻ x, ENNReal.ofReal (‖f ⟨(t,x),ht⟩ - exactScore π t x‖^2) ∂smoothed π t ≤
        ENNReal.ofReal (esc^2)) :
    (inputOfPositive hδ π hπ f hf herr).positiveOracle = f := by
  funext q
  exact Field.ofPositive_apply f q

instance positiveQuery_nonempty (d : ℕ) : Nonempty (PositiveQuery d) :=
  ⟨⟨(1,0),by norm_num⟩⟩

instance positiveQuery_standardBorel (d : ℕ) : StandardBorelSpace (PositiveQuery d) :=
  (measurableSet_lt measurable_const (measurable_fst : Measurable (Prod.fst : Query d → ℝ))).standardBorel

theorem standardBorel_sum {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B] : StandardBorelSpace (A ⊕ B) := by
  let := upgradeStandardBorel A
  let := upgradeStandardBorel B
  have hsum : BorelSpace (A ⊕ B) := by
    constructor
    apply MeasurableSpace.ext
    intro s
    let mSum := (inferInstance : MeasurableSpace (A ⊕ B))
    change (MeasurableSet (Sum.inl ⁻¹' s) ∧ MeasurableSet (Sum.inr ⁻¹' s)) ↔
      @MeasurableSet (A ⊕ B) (borel (A ⊕ B)) s
    let : MeasurableSpace (A ⊕ B) := borel (A ⊕ B)
    let : BorelSpace (A ⊕ B) := ⟨rfl⟩
    constructor
    · rintro ⟨ha,hb⟩
      have he : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
        ext x
        cases x <;> simp
      rw [he]
      exact (Topology.IsOpenEmbedding.measurableEmbedding Topology.IsOpenEmbedding.inl |>.measurableSet_image.mpr ha).union
        (Topology.IsOpenEmbedding.measurableEmbedding Topology.IsOpenEmbedding.inr |>.measurableSet_image.mpr hb)
    · intro hs
      exact ⟨continuous_inl.measurable hs,continuous_inr.measurable hs⟩
  infer_instance

instance positiveAction_standardBorel (d : ℕ) : StandardBorelSpace (Euc d ⊕ PositiveQuery d) :=
  standardBorel_sum

/-- The manuscript's next action is either a stopped output or a strictly
positive variance and spatial query point, after a literal finite history. -/
abbrev Policy (d : ℕ) := Kernel (History (PositiveQuery d) (Euc d)) (Euc d ⊕ PositiveQuery d)

def withUnit {d : ℕ} (κ : Policy d) :
    Kernel (Unit × History (PositiveQuery d) (Euc d)) (Euc d ⊕ PositiveQuery d) :=
  κ.comap Prod.snd measurable_snd

instance {d : ℕ} (κ : Policy d) [IsMarkovKernel κ] : IsMarkovKernel (withUnit κ) := by
  unfold withUnit
  infer_instance

def output {d : ℕ} {D δ esc : ℝ} (κ : Policy d) [IsMarkovKernel κ]
    (I : Input d D δ esc) : Measure (Euc d) :=
  publicOutputLaw (withUnit κ) () I.positiveOracle I.measurable_positiveOracle

def countOn {d : ℕ} {D δ esc : ℝ} (κ : Policy d) [IsMarkovKernel κ]
    (S : Set (Input d D δ esc)) : ℝ≥0∞ :=
  ⨆ I : S, publicQueryCount (withUnit κ) () I.val.positiveOracle

def terminatesOn {d : ℕ} {D δ esc : ℝ} (κ : Policy d) [IsMarkovKernel κ]
    (S : Set (Input d D δ esc)) : Prop :=
  ∀ I : S, publicOutputProbability (withUnit κ) () I.val.positiveOracle Set.univ = 1

theorem output_probability {d : ℕ} {D δ esc : ℝ} (κ : Policy d) [IsMarkovKernel κ]
    (I : Input d D δ esc)
    (h : publicOutputProbability (withUnit κ) () I.positiveOracle Set.univ = 1) :
    IsProbabilityMeasure (output κ I) := by
  constructor
  exact (publicOutputLaw_apply (withUnit κ) () I.positiveOracle I.measurable_positiveOracle
    Set.univ MeasurableSet.univ).trans h

def tvOn {d : ℕ} {D δ esc : ℝ} (κ : Policy d) [IsMarkovKernel κ]
    (S : Set (Input d D δ esc)) (ht : terminatesOn κ S) : ℝ :=
  ⨆ I : S, letI := output_probability κ I.val (ht I)
    SqrtDiffusion.totalVariationDistance I.val.target (output κ I.val)

def squaredHellingerOn {d : ℕ} {D δ esc : ℝ} (κ : Policy d) [IsMarkovKernel κ]
    (S : Set (Input d D δ esc)) (ht : terminatesOn κ S) : ℝ :=
  ⨆ I : S, letI := output_probability κ I.val (ht I)
    SqrtDiffusion.squaredHellinger I.val.target (output κ I.val)

/-- This one private algorithm is chosen before every unknown prior and
score, and works simultaneously for every selected input subclass S. -/
theorem exists_positive_realization {d : ℕ} (κ : Policy d) [IsMarkovKernel κ] :
    ∃ A : Algorithm Tape (PositiveQuery d) (Euc d) (Euc d),
      ∀ (D δ esc : ℝ) (S : Set (Input d D δ esc)),
        positiveCountOn A tapeLaw S = countOn κ S ∧
        (positiveTerminatesOn A tapeLaw S ↔ terminatesOn κ S) ∧
        (∀ ht : terminatesOn κ S,
          (∀ I : S, positiveOutput A tapeLaw I.val = output κ I.val) ∧
          positiveTVOn A tapeLaw S = tvOn κ S ht ∧
          positiveSquaredHellingerOn A tapeLaw S = squaredHellingerOn κ S ht) := by
  obtain ⟨A,hA⟩ := exists_law_count_preserving_algorithm (withUnit κ)
  refine ⟨A (),fun D δ esc S => ?_⟩
  have hcount : positiveCountOn (A ()) tapeLaw S = countOn κ S := by
    unfold positiveCountOn countOn
    congr 1
    funext I
    exact (hA () I.val.positiveOracle I.val.measurable_positiveOracle).2.1
  have hterm : positiveTerminatesOn (A ()) tapeLaw S ↔ terminatesOn κ S := by
    unfold positiveTerminatesOn terminatesOn
    apply forall_congr'
    intro I
    rw [← mem_ae_iff]
    exact (hA () I.val.positiveOracle I.val.measurable_positiveOracle).2.2.1.symm
  refine ⟨hcount,hterm,fun ht => ?_⟩
  have hout (I : S) : positiveOutput (A ()) tapeLaw I.val = output κ I.val :=
    (hA () I.val.positiveOracle I.val.measurable_positiveOracle).2.2.2 (ht I)
  refine ⟨hout,?_,?_⟩
  · unfold positiveTVOn tvOn
    congr 1
    funext I
    simp only [hout I]
  · unfold positiveSquaredHellingerOn squaredHellingerOn
    congr 1
    funext I
    simp only [hout I]

end DiffusionLower.CurrentManuscript.PublicPolicy
