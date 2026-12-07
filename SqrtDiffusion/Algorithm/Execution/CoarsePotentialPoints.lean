import SqrtDiffusion.Algorithm.Execution.CoarseReachedRounds

/-! # Seed-free potential Picard points and identification of every reached test -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram MeasureTheory Predictor
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (s h Cstar : ℝ) (z : EuclideanSpace ℝ ι)

/-- Pure counterfactual data, used only in proofs; no seed or execution record is an input. -/
def coarsePotentialValues (k : Fin J) : CoarseArray J ι :=
  coarseRoundValues hJ s h z (Channel.posteriorMean prior s z) (exactVarianceScore prior)
    (coarseStoredRecurrence hJ s h z (Channel.posteriorMean prior s z) (exactVarianceScore prior) k.val)

def coarsePotentialPoint (k : Fin J × Posterior.HullIndex J) : E :=
  coarseAuxPoint hJ s h Cstar z (Channel.posteriorMean prior s z)
    (coarsePotentialValues hJ prior s h z k.1) k.2

/-- Literal T4 samples at the kth direct Picard iterate, including the old-array convention. -/
theorem coarsePotentialValues_source (k : Fin J) :
    coarsePotentialValues hJ prior s h z k =
      directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
        (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k.val) := by
  unfold coarsePotentialValues
  rw [coarseRoundValues_eq_samples, coarseStoredRecurrence_eq_picard, normalizedField_exactVarianceScore]

theorem coarsePotentialPoint_source (k : Fin J × Posterior.HullIndex J) :
    coarsePotentialPoint hJ prior s h Cstar z k =
      Posterior.hullAuxPoint prior J s h Cstar (26 / 25) z
        (coarseCoefficient hJ (coarsePotentialValues hJ prior s h z k.1)) k.2 :=
  coarseAuxPoint_eq_hull hJ prior s h Cstar z _ k.2

variable {H : Type v} [MeasurableSpace H]

omit prior Cstar z in
theorem measurable_coarseStoredRecurrence
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hs : Measurable (Function.uncurry score))
    {z m : H → E} (hz : Measurable z) (hm : Measurable m) (n : ℕ) :
    Measurable (fun a => coarseStoredRecurrence hJ s h (z a) (m a) score n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_someCoarse (measurable_coarseRoundValues hJ s h score hs hz hm ih)

omit Cstar z in
theorem measurable_coarsePotentialValues {z : H → E} (hz : Measurable z) (k : Fin J) :
    Measurable (fun a => coarsePotentialValues hJ prior s h (z a) k) := by
  have hm : Measurable (fun a => Channel.posteriorMean prior s (z a)) :=
    Channel.measurable_posteriorMean prior |>.comp (measurable_const.prodMk hz)
  exact measurable_coarseRoundValues hJ s h (exactVarianceScore prior)
    (measurable_exactVarianceScore prior) hz hm
    (measurable_coarseStoredRecurrence hJ s h _ (measurable_exactVarianceScore prior) hz hm k.val)

omit z in
theorem measurable_coarsePotentialPoint {z : H → E} (hz : Measurable z)
    (k : Fin J × Posterior.HullIndex J) :
    Measurable (fun a => coarsePotentialPoint hJ prior s h Cstar (z a) k) :=
  measurable_coarseAuxPoint hJ s h Cstar hz
    (Channel.measurable_posteriorMean prior |>.comp (measurable_const.prodMk hz))
    (measurable_coarsePotentialValues hJ prior s h hz k.1) k.2

variable (δ L ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι)
variable (gs : Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

/-- Every retained auxiliary record has its original round/index and that index's actual test. -/
theorem run_coarsePrecorrector_aux_mem {rr : CoarseRoundRecord J ι} {r : CoarseAuxRecord J ι}
    (hrr : rr ∈ (run (exactVarianceScore prior)
      (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs)).1.2.2.2.2)
    (hr : r ∈ rr.2.2) :
    ∃ k : Fin J × Posterior.HullIndex J,
      r = (k.2, coarsePotentialPoint hJ prior s h Cstar z k, gs k.1 k.2,
        Tests.exactMomentTestRun prior s (Real.exp (3 * h)) z
          (coarsePotentialPoint hJ prior s h Cstar z k) δ J (gs k.1 k.2)) := by
  rw [run_coarsePrecorrectorProgram] at hrr
  dsimp only at hrr
  split at hrr
  · rw [run_coarsePrefix_cache, normalizedField_exactVarianceScore] at hrr
    obtain ⟨i, rfl⟩ := run_coarseLoop_mem hJ s h Cstar z (Channel.posteriorMean prior s z)
      δ L (exactVarianceScore prior) J gs none hrr
    obtain ⟨k, rfl⟩ := run_coarseAuxBlock_mem hJ s h Cstar z (Channel.posteriorMean prior s z)
      δ L _ (gs i) (exactVarianceScore prior) hr
    refine ⟨(i, k), ?_⟩
    have ha : coarseStoredAdvance hJ s h z (Channel.posteriorMean prior s z)
        (exactVarianceScore prior) i.val none =
        coarseStoredRecurrence hJ s h z (Channel.posteriorMean prior s z)
          (exactVarianceScore prior) i.val := by
      simpa only [Nat.zero_add, coarseStoredRecurrence] using coarseStoredAdvance_recurrence hJ s h z
        (Channel.posteriorMean prior s z) (exactVarianceScore prior) i.val 0
    simp only [coarseAuxPotentialRecord, ha, coarsePotentialPoint, coarsePotentialValues,
      normalizedField_exactVarianceScore, Tests.exactMomentTestRun, Real.log_exp]
  · simp at hrr

end SqrtDiffusion.Algorithm.Execution
