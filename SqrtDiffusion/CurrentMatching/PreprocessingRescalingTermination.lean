import SqrtDiffusion.CurrentMatching.PreprocessingRescaling

/-! Physical normalization preserves actual halting, including exceptional
nonterminating datasets, as well as the fresh stopping promise after averaging. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203

private theorem halts_iff_count_ne_top {Ω Q R O : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O]
    (A : Algorithm Ω Q R O) (f : Q → R) (w : Ω) : A.Halts f w ↔ A.queryCount f w ≠ ∞ := by
  constructor
  · intro h
    rw [A.queryCount_eq_haltTime h]
    exact ENNReal.natCast_ne_top _
  · intro h
    by_contra hh
    exact h (A.queryCount_eq_top_of_not_halts hh)

variable {d N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def programFreshTerminates (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ) {δ esc : ℝ} (I : Input d d δ esc) : Prop :=
  ∀ᵐ p ∂(originalTrainingLaw (N:=N) .clean δ I.prior offline).prod fresh,
    F.Halts I.positiveOracle ((p.1.1,A.result I.positiveOracle p.1),p.2)

theorem unitNormalize_fresh_termination (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (I : Input d d 1 esc) :
    programFreshTerminates (unitNormalizePrep hδ A) (unitNormalizeFresh hδ F) offline fresh I ↔
      programFreshTerminates A F offline fresh (unitDilationInput hd hδ hδ1 I) := by
  let J := unitDilationInput hd hδ hδ1 I
  let e := physicalOfflineSeed (d:=d) (N:=N) (Ω:=Ω) δ
  let E := Prod.map e (id : Λ → Λ)
  have he : Measurable e := physicalOfflineSeed_measurable
  have hE : Measurable E := he.prodMap measurable_id
  have hLaw := unitDilationTrainingLaw (N:=N) hd hδ hδ1 I .clean offline
  have hProd : ((originalTrainingLaw (N:=N) .clean 1 I.prior offline).prod fresh).map E =
      (originalTrainingLaw (N:=N) .clean δ J.prior offline).prod fresh := by
    rw [← Measure.map_prod_map _ _ he measurable_id,Measure.map_id,hLaw]
  let z := fun p : (PairData d N × Ω) × Λ => ((p.1.1,A.result J.positiveOracle p.1),p.2)
  have hz : Measurable z :=
    ((measurable_fst.prodMk (A.measurable_result' J.measurable_positiveOracle)).comp measurable_fst).prodMk measurable_snd
  have hset : MeasurableSet {p : (PairData d N × Ω) × Λ | F.Halts J.positiveOracle (z p)} :=
    (F.measurableSet_halts' J.measurable_positiveOracle).preimage hz
  have hEq (p : (PairData d N × Ω) × Λ) :
      (unitNormalizeFresh hδ F).Halts I.positiveOracle
        ((p.1.1,(unitNormalizePrep hδ A).result I.positiveOracle p.1),p.2) ↔
      F.Halts J.positiveOracle (z (E p)) := by
    rw [halts_iff_count_ne_top,halts_iff_count_ne_top]
    have hc := (unitNormalize_exact_counts_and_output hd hδ hδ1 A F I p.1.1 p.1.2 p.2).2.2.1
    exact hc ▸ Iff.rfl
  unfold programFreshTerminates
  rw [← hProd,ae_map_iff hE.aemeasurable hset]
  exact Filter.eventually_congr (Filter.Eventually.of_forall hEq)

end SqrtDiffusion.CurrentMatching.Preprocessing
