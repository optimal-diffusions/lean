import SqrtDiffusion.Algorithm.Execution.CoarseReachedRounds
import SqrtDiffusion.Algorithm.Execution.CoarsePrefixLaw
import Mathlib.Probability.Independence.Basic

/-! # The original flat finite Gaussian seed law and actual execution pushforward -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory ScoreProgram Set
universe u v
variable {ι : Type u} [Fintype ι] {H : Type v} [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

abbrev CoarseSeed (J : ℕ) (ι : Type u) :=
  PrefixSeed J ι × ((Fin J × Posterior.HullIndex J) → Fin J → EuclideanSpace ℝ ι)

def coarseGaussianBlock (J : ℕ) : Measure (Fin J → E) :=
  Measure.pi (fun _ : Fin J => stdGaussian E)

instance coarseGaussianBlock_probability (J : ℕ) : IsProbabilityMeasure (coarseGaussianBlock (ι := ι) J) := by
  unfold coarseGaussianBlock
  infer_instance

/-- The index is literally the flat (round, auxiliary) pair of the approved source law. -/
def coarseSeedLaw (J : ℕ) : Measure (CoarseSeed J ι) :=
  (prefixSeedLaw J).prod (Measure.pi fun _ : Fin J × Posterior.HullIndex J => coarseGaussianBlock J)

instance coarseSeedLaw_probability (J : ℕ) : IsProbabilityMeasure (coarseSeedLaw (ι := ι) J) := by
  unfold coarseSeedLaw
  infer_instance

theorem coarseSeed_prefix_projection (J : ℕ) :
    MeasurePreserving (Prod.fst : CoarseSeed J ι → PrefixSeed J ι) (coarseSeedLaw J) (prefixSeedLaw J) :=
  measurePreserving_fst

theorem coarseSeed_aux_projection (J : ℕ) (k : Fin J × Posterior.HullIndex J) :
    MeasurePreserving (fun q : CoarseSeed J ι => q.2 k) (coarseSeedLaw J) (coarseGaussianBlock J) :=
  (measurePreserving_eval (fun _ : Fin J × Posterior.HullIndex J => coarseGaussianBlock J) k).comp
    measurePreserving_snd

theorem coarseSeed_prefix_aux_independent (J : ℕ) :
    IndepFun (Prod.fst : CoarseSeed J ι → PrefixSeed J ι) Prod.snd (coarseSeedLaw J) :=
  indepFun_prod measurable_id measurable_id

theorem coarseSeed_aux_independent (J : ℕ) :
    iIndepFun (fun k (q : CoarseSeed J ι) => q.2 k) (coarseSeedLaw J) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun k =>
    ((measurable_pi_apply k).comp measurable_snd).aemeasurable)).2
  have hs : (coarseSeedLaw (ι := ι) J).map Prod.snd =
      Measure.pi (fun _ : Fin J × Posterior.HullIndex J => coarseGaussianBlock J) :=
    measurePreserving_snd.map_eq
  change (coarseSeedLaw J).map Prod.snd = _
  rw [hs]
  congr 1
  funext k
  exact (coarseSeed_aux_projection J k).map_eq.symm

/-- Earlier history is preserved as a finite, possibly unnormalized measure. -/
theorem coarseSeed_history_aux_projection (μ : Measure H) [IsFiniteMeasure μ]
    (J : ℕ) (k : Fin J × Posterior.HullIndex J) :
    MeasurePreserving (fun q : H × CoarseSeed J ι => (q.1, q.2.2 k))
      (μ.prod (coarseSeedLaw J)) (μ.prod (coarseGaussianBlock J)) :=
  (MeasurePreserving.id μ).prod (coarseSeed_aux_projection J k)

theorem coarseSeed_history_prefix_projection (μ : Measure H) [IsFiniteMeasure μ] (J : ℕ) :
    MeasurePreserving (fun q : H × CoarseSeed J ι => (q.1, q.2.1))
      (μ.prod (coarseSeedLaw J)) (μ.prod (prefixSeedLaw J)) :=
  (MeasurePreserving.id μ).prod (coarseSeed_prefix_projection J)

variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar δ L ell : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : H → EuclideanSpace ℝ ι)

def coarseHistoryRun (q : H × CoarseSeed J ι) : CoarsePreparedResult J ι × List (ScoreEvent ι) :=
  run score (coarsePrecorrectorProgram hJ s h Cstar (z q.1) δ L ell q.2.1.1 q.2.1.2
    (fun i k => q.2.2 (i, k)))

theorem measurable_coarseHistoryRun (hscore : Measurable (Function.uncurry score)) (hz : Measurable z) :
    Measurable (coarseHistoryRun hJ s h Cstar δ L ell score z) :=
  measurable_coarsePrecorrector_run hJ s h Cstar δ L score hscore ell
    (hz.comp measurable_fst) measurable_snd.fst.fst measurable_snd.fst.snd
    (Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (measurable_pi_apply (i, k)).comp measurable_snd.snd)

def coarseOutputLaw (μ : Measure H) : Measure (CoarsePreparedResult J ι × List (ScoreEvent ι)) :=
  (μ.prod (coarseSeedLaw J)).map (coarseHistoryRun hJ s h Cstar δ L ell score z)

instance coarseOutputLaw_finite (μ : Measure H) [IsFiniteMeasure μ] :
    IsFiniteMeasure (coarseOutputLaw hJ s h Cstar δ L ell score z μ) := by
  unfold coarseOutputLaw
  infer_instance

theorem coarseOutputLaw_apply (μ : Measure H)
    (hscore : Measurable (Function.uncurry score)) (hz : Measurable z)
    (A : Set (CoarsePreparedResult J ι × List (ScoreEvent ι))) (hA : MeasurableSet A) :
    coarseOutputLaw hJ s h Cstar δ L ell score z μ A =
      (μ.prod (coarseSeedLaw J)) ((coarseHistoryRun hJ s h Cstar δ L ell score z) ⁻¹' A) :=
  Measure.map_apply (measurable_coarseHistoryRun hJ s h Cstar δ L ell score z hscore hz) hA

theorem coarseOutputLaw_mass (μ : Measure H) [IsFiniteMeasure μ]
    (hscore : Measurable (Function.uncurry score)) (hz : Measurable z) :
    coarseOutputLaw hJ s h Cstar δ L ell score z μ univ = μ univ := by
  rw [coarseOutputLaw_apply hJ s h Cstar δ L ell score z μ hscore hz univ MeasurableSet.univ]
  rw [Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
    (measure_univ : coarseSeedLaw (ι := ι) J univ = 1), mul_one]

theorem coarseOutputLaw_probability (μ : Measure H) [IsProbabilityMeasure μ]
    (hscore : Measurable (Function.uncurry score)) (hz : Measurable z) :
    IsProbabilityMeasure (coarseOutputLaw hJ s h Cstar δ L ell score z μ) := by
  constructor
  rw [coarseOutputLaw_mass hJ s h Cstar δ L ell score z μ hscore hz, measure_univ]

end SqrtDiffusion.Algorithm.Execution
