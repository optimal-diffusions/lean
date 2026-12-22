import SqrtDiffusion.CurrentMatching.ExactProductTargets
import SqrtDiffusion.CurrentMatching.ExactLinearFinite
import DiffusionLower.Revision20261203.PreprocessingPhysicalTraining

/-! A clean draw from the literal repeated prior is generated from J
independent label/threshold tapes and exactly J latent scalar measurements. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set InnerProductSpace
open scoped ENNReal BigOperators RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactLinear
variable {M n : ℕ}

abbrev CleanSeed (M n J : ℕ) := Fin J → PhysicalTrainingSeed M n

def cleanSeedLaw (M n J : ℕ) : Measure (CleanSeed M n J) :=
  Measure.pi (fun _ => physicalTrainingSeedLaw M n)

instance cleanSeedLaw_probability [NeZero M] (n J : ℕ) : IsProbabilityMeasure (cleanSeedLaw M n J) := by
  let := physicalTrainingSeedLaw_probability (M:=M) (d:=n) (NeZero.pos M)
  unfold cleanSeedLaw
  infer_instance

def cleanPostprocess (zPlus zMinus : Fin M → Euc n) (B : ℝ) (J : ℕ)
    (w : CleanSeed M n J) (y : Fin J → ℝ) : Euc (dim n J) :=
  join n J (fun j => oneTrainingPostprocess zPlus zMinus B 1 false (w j) (y j))

theorem measurable_cleanPostprocess (zPlus zMinus : Fin M → Euc n) (B : ℝ) (J : ℕ) :
    Measurable (fun p : CleanSeed M n J × (Fin J → ℝ) => cleanPostprocess zPlus zMinus B J p.1 p.2) := by
  apply (measurable_join n J).comp
  apply Measurable.of_eval
  intro j
  have hm : Measurable (fun p : CleanSeed M n J × (Fin J → ℝ) => (p.1 j,p.2 j)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  exact (oneTrainingPostprocess_measurable zPlus zMinus B 1 false).comp hm

def cleanSample (zPlus zMinus : Fin M → Euc n) (B : ℝ) (J : ℕ)
    (u : Euc M) (w : CleanSeed M n J) : Euc (dim n J) :=
  join n J (fun j => sampledPhysicalTraining zPlus zMinus B 1 false u (w j))

theorem measurable_cleanSample (zPlus zMinus : Fin M → Euc n) (B : ℝ) (J : ℕ) (u : Euc M) :
    Measurable (cleanSample zPlus zMinus B J u) :=
  (measurable_join n J).comp (Measurable.of_eval fun j =>
    (sampledPhysicalTraining_measurable zPlus zMinus B 1 false u).comp (measurable_pi_apply j))

theorem cleanSample_law (hM : 0 < M) {B : ℝ} (hB : 0<B) (u : Euc M)
    (hu : ∀ i, |u i| ≤ B) (zPlus zMinus : Fin M → Euc n) (J : ℕ) :
    (cleanSeedLaw M n J).map (cleanSample zPlus zMinus B J u) =
      prior (signedPairPrior zPlus zMinus B u.ofLp) J := by
  let := physicalTrainingSeedLaw_probability (M:=M) (d:=n) hM
  let := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  let f := fun w : CleanSeed M n J => fun j => sampledPhysicalTraining zPlus zMinus B 1 false u (w j)
  have hf : Measurable f := Measurable.of_eval fun j =>
    (sampledPhysicalTraining_measurable zPlus zMinus B 1 false u).comp (measurable_pi_apply j)
  change (Measure.pi (fun _ => physicalTrainingSeedLaw M n)).map (join n J ∘ f) = _
  rw [← Measure.map_map (measurable_join n J) hf,
    Measure.pi_map_pi (fun _ => (sampledPhysicalTraining_measurable zPlus zMinus B 1 false u).aemeasurable)]
  simp only [sampledPhysicalTraining_law hM hB zPlus zMinus 1 false u hu,Bool.false_eq_true,ite_false]
  exact joined_pi_law _ J

def cleanImplementation (zPlus zMinus : Fin M → Euc n) (B : ℝ) (J : ℕ) [NeZero J] :
    ScalarOracle M (CleanSeed M n J) (Euc (dim n J)) (Fintype.card (Fin J)-1) := by
  have hr (j : Fin J) : Measurable (fun w : CleanSeed M n J => signedTrainingRow (w j).1.1) :=
    (measurable_of_countable (signedTrainingRow (M:=M))).comp
      (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply j)))
  exact ofFinite (fun j w => signedTrainingRow (w j).1.1)
    (fun p => cleanPostprocess zPlus zMinus B J p.1 p.2) hr (measurable_cleanPostprocess zPlus zMinus B J)

theorem cleanImplementation_field (zPlus zMinus : Fin M → Euc n) (B : ℝ)
    (J : ℕ) [NeZero J] (u : Euc M) (w : CleanSeed M n J) :
    (cleanImplementation zPlus zMinus B J).field u w = cleanSample zPlus zMinus B J u w := by
  rw [cleanImplementation,ofFinite_field]
  rfl

end SqrtDiffusion.CurrentMatching.ExactProduct
