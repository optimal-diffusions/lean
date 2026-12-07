import DiffusionLower.Companion.ProgramMeasurability
import SqrtDiffusion.Probability.RareMixture

/-! # A mixture of genuine finite score programs

The natural sum seed chooses an actual branch without an oracle instruction.
Generic raw-prefix branch premises must be supplied by concrete programs.
Exact contract independently reviewed by sec6_source and released by root.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace DiffusionLower.Companion.ProgramMixture
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution
open ProgramMeasurability
universe u v
variable {d : ℕ} {A : Type u} {B : Type v} [MeasurableSpace A] [MeasurableSpace B]

/-- Branch selection is a pure seed operation. -/
def mixtureProgram (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d) :
    A ⊕ B → ScoreProgramBridge.Program d := Sum.elim p q

omit [MeasurableSpace A] [MeasurableSpace B] in
@[simp] theorem mixtureProgram_inl (p : A → ScoreProgramBridge.Program d)
    (q : B → ScoreProgramBridge.Program d) (a : A) : mixtureProgram p q (.inl a) = p a := rfl
omit [MeasurableSpace A] [MeasurableSpace B] in
@[simp] theorem mixtureProgram_inr (p : A → ScoreProgramBridge.Program d)
    (q : B → ScoreProgramBridge.Program d) (b : B) : mixtureProgram p q (.inr b) = q b := rfl

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem run_inl (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d)
    (score : Field d) (a : A) :
    ScoreProgram.run score (mixtureProgram p q (.inl a)) = ScoreProgram.run score (p a) := rfl

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem run_inr (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d)
    (score : Field d) (b : B) :
    ScoreProgram.run score (mixtureProgram p q (.inr b)) = ScoreProgram.run score (q b) := rfl

/-- Exact weights used by the original probabilityMixture. -/
def mixtureSeedLaw (μ : Measure A) (ν : Measure B) (theta : ℝ) : Measure (A ⊕ B) :=
  ENNReal.ofReal (1 - theta) • μ.map Sum.inl + ENNReal.ofReal theta • ν.map Sum.inr

theorem mixtureSeedLaw_probability (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (theta : ℝ)
    (h0 : 0 ≤ theta) (h1 : theta ≤ 1) : IsProbabilityMeasure (mixtureSeedLaw μ ν theta) := by
  let : IsProbabilityMeasure (μ.map (Sum.inl : A → A ⊕ B)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (ν.map (Sum.inr : B → A ⊕ B)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).mpr inferInstance
  exact probabilityMixture_isProbabilityMeasure _ _ theta h0 h1

theorem family (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d)
    (hp : FamilyMeasurable p 0) (hq : FamilyMeasurable q 0) :
    FamilyMeasurable (mixtureProgram p q) 0 := by
  intro n
  have hm := (hp n).sumElim (hq n)
  convert hm.comp (MeasurableEquiv.sumProdDistrib A B (Fin n → DiffusionLower.Euc d)).measurable using 1
  funext a
  rcases a with ⟨seed, raw⟩
  cases seed <;> rfl

/-- Fixed-score output measurability is derived after the raw-prefix compiler
obligation, rather than substituted for it. -/
theorem measurable_value (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (score : Field d) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun a => (ScoreProgram.run score (p a)).1) := by
  have hm := (ScoreProgramBridge.algorithm p (compiler_adapter p hp)).measurable_result'
    (f := Field.onQueries score) hs
  convert hm using 1
  funext a
  exact (ScoreProgramBridge.result_eq p (compiler_adapter p hp) score a).symm

/-- Measurability of the actual trace length follows from its exact first halt. -/
theorem measurable_count (p : A → ScoreProgramBridge.Program d) (hp : FamilyMeasurable p 0)
    (score : Field d) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun a => ((ScoreProgram.run score (p a)).2.length : ℝ≥0∞)) := by
  let alg := ScoreProgramBridge.algorithm p (compiler_adapter p hp)
  have hm : Measurable (fun a => alg.haltTime (Field.onQueries score) a) :=
    (alg.measurable_haltTime (F := fun _ : Unit => Field.onQueries score)
      (hs.comp measurable_snd)).comp ((measurable_const : Measurable (fun _ : A => ())).prodMk measurable_id)
  have hc : Measurable (fun a => (alg.haltTime (Field.onQueries score) a : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hm
  convert hc using 1
  funext a
  exact congrArg (fun n : ℕ => (n : ℝ≥0∞))
    (ScoreProgramBridge.haltTime_eq p (compiler_adapter p hp) score a).symm

theorem value_law (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d)
    (hp : FamilyMeasurable p 0) (hq : FamilyMeasurable q 0)
    (score : Field d) (hs : Measurable (Function.uncurry score))
    (μ : Measure A) (ν : Measure B) (theta : ℝ) :
    (mixtureSeedLaw μ ν theta).map (fun seed => (ScoreProgram.run score (mixtureProgram p q seed)).1) =
      probabilityMixture (μ.map (fun a => (ScoreProgram.run score (p a)).1))
        (ν.map (fun b => (ScoreProgram.run score (q b)).1)) theta := by
  have hm := measurable_value (mixtureProgram p q) (family p q hp hq) score hs
  rw [mixtureSeedLaw, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_map hm measurable_inl,
    Measure.map_map hm measurable_inr]
  rfl

theorem count_integral (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d)
    (hp : FamilyMeasurable p 0) (hq : FamilyMeasurable q 0)
    (score : Field d) (hs : Measurable (Function.uncurry score))
    (μ : Measure A) (ν : Measure B) (theta : ℝ) :
    (∫⁻ seed, ((ScoreProgram.run score (mixtureProgram p q seed)).2.length : ℝ≥0∞)
      ∂mixtureSeedLaw μ ν theta) =
      ENNReal.ofReal (1 - theta) * (∫⁻ a, ((ScoreProgram.run score (p a)).2.length : ℝ≥0∞) ∂μ) +
      ENNReal.ofReal theta * (∫⁻ b, ((ScoreProgram.run score (q b)).2.length : ℝ≥0∞) ∂ν) := by
  have hm := measurable_count (mixtureProgram p q) (family p q hp hq) score hs
  rw [mixtureSeedLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hm measurable_inl, lintegral_map hm measurable_inr]
  rfl

/-- Compile the actual sum-family selectors. -/
def algorithm (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d)
    (hp : FamilyMeasurable p 0) (hq : FamilyMeasurable q 0) :
    Algorithm (A ⊕ B) (Query d) (Euc d) (Euc d) :=
  ScoreProgramBridge.algorithm (mixtureProgram p q) (compiler_adapter _ (family p q hp hq))

theorem halts (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d)
    (hp : FamilyMeasurable p 0) (hq : FamilyMeasurable q 0) (score : Field d) (seed : A ⊕ B) :
    (algorithm p q hp hq).Halts (Field.onQueries score) seed :=
  ScoreProgramBridge.halts _ _ score seed

theorem output_law (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d)
    (hp : FamilyMeasurable p 0) (hq : FamilyMeasurable q 0)
    (score : Field d) (hs : Measurable (Function.uncurry score))
    (μ : Measure A) (ν : Measure B) (theta : ℝ) :
    (mixtureSeedLaw μ ν theta).map ((algorithm p q hp hq).result (Field.onQueries score)) =
      probabilityMixture (μ.map (fun a => (ScoreProgram.run score (p a)).1))
        (ν.map (fun b => (ScoreProgram.run score (q b)).1)) theta := by
  unfold algorithm
  rw [ScoreProgramBridge.result_law]
  exact value_law p q hp hq score hs μ ν theta

theorem expected_count (p : A → ScoreProgramBridge.Program d) (q : B → ScoreProgramBridge.Program d)
    (hp : FamilyMeasurable p 0) (hq : FamilyMeasurable q 0)
    (score : Field d) (hs : Measurable (Function.uncurry score))
    (μ : Measure A) (ν : Measure B) (theta : ℝ) :
    (∫⁻ seed, (algorithm p q hp hq).queryCount (Field.onQueries score) seed ∂mixtureSeedLaw μ ν theta) =
      ENNReal.ofReal (1 - theta) * (∫⁻ a, ((ScoreProgram.run score (p a)).2.length : ℝ≥0∞) ∂μ) +
      ENNReal.ofReal theta * (∫⁻ b, ((ScoreProgram.run score (q b)).2.length : ℝ≥0∞) ∂ν) := by
  unfold algorithm
  rw [ScoreProgramBridge.expected_count]
  exact count_integral p q hp hq score hs μ ν theta

end DiffusionLower.Companion.ProgramMixture
