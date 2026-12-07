import SqrtDiffusion.Algorithm.Execution.CoarsePrefixProgram
import SqrtDiffusion.Algorithm.Execution.TraceMeasurable

/-! # Full-data product and finite-sum spaces for actual test outputs -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
universe u v
variable {ι : Type u}
local notation "E" => EuclideanSpace ℝ ι

instance scoreQueryListSpace : MeasurableSpace (List (Oracle.ScoreEvaluation (ι := ι))) :=
  ⨅ n : ℕ, MeasurableSpace.map
    (List.ofFn : (Fin n → Oracle.ScoreEvaluation (ι := ι)) → List (Oracle.ScoreEvaluation (ι := ι)))
    inferInstance

theorem measurableSet_queryList_iff (A : Set (List (Oracle.ScoreEvaluation (ι := ι)))) :
    MeasurableSet A ↔ ∀ n : ℕ, MeasurableSet
      ((List.ofFn : (Fin n → Oracle.ScoreEvaluation (ι := ι)) → List (Oracle.ScoreEvaluation (ι := ι))) ⁻¹' A) := by
  change @MeasurableSet _ (⨅ n : ℕ, MeasurableSpace.map
    (List.ofFn : (Fin n → Oracle.ScoreEvaluation (ι := ι)) → List (Oracle.ScoreEvaluation (ι := ι)))
    inferInstance) A ↔ _
  rw [MeasurableSpace.measurableSet_iInf]
  rfl

abbrev MomentData (N : ℕ) (ι : Type u) :=
  ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × (Fin N → EuclideanSpace ℝ ι) ×
    ℝ × ℝ × List (Oracle.ScoreEvaluation (ι := ι))

/-- Every field, including the complete stored query list, is retained bijectively. -/
def momentDataEquiv (N : ℕ) : Tests.ExactMomentRun (ι := ι) N ≃ MomentData N ι where
  toFun r := (r.step, r.nominalMean, r.offset, r.probes, r.momentStatistic, r.traceEstimate, r.evaluations)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv p := rfl

instance momentRunSpace (N : ℕ) : MeasurableSpace (Tests.ExactMomentRun (ι := ι) N) :=
  MeasurableSpace.comap (momentDataEquiv N (ι := ι)) inferInstance

abbrev PrefixData (N : ℕ) (ι : Type u) :=
  (EuclideanSpace ℝ ι × Tests.ExactMomentRun (ι := ι) N) ⊕
    (EuclideanSpace ℝ ι × Tests.ExactMomentRun (ι := ι) N × Tests.ExactMomentRun (ι := ι) N) ⊕
    (EuclideanSpace ℝ ι × Tests.ExactMomentRun (ι := ι) N × Tests.ExactMomentRun (ι := ι) N × ℝ) ⊕
    (EuclideanSpace ℝ ι × Tests.ExactMomentRun (ι := ι) N × Tests.ExactMomentRun (ι := ι) N × ℝ)

def prefixDataEquiv (N : ℕ) : CoarsePrefixResult N ι ≃ PrefixData N ι where
  toFun
    | .startRejected m r0 => .inl (m, r0)
    | .lookaheadRejected m r0 r1 => .inr (.inl (m, r0, r1))
    | .mixedRejected m r0 r1 mix => .inr (.inr (.inl (m, r0, r1, mix)))
    | .ready m r0 r1 mix => .inr (.inr (.inr (m, r0, r1, mix)))
  invFun
    | .inl (m, r0) => .startRejected m r0
    | .inr (.inl (m, r0, r1)) => .lookaheadRejected m r0 r1
    | .inr (.inr (.inl (m, r0, r1, mix))) => .mixedRejected m r0 r1 mix
    | .inr (.inr (.inr (m, r0, r1, mix))) => .ready m r0 r1 mix
  left_inv r := by cases r <;> rfl
  right_inv p := by rcases p with p | p | p | p <;> rfl

instance coarsePrefixResultSpace (N : ℕ) : MeasurableSpace (CoarsePrefixResult N ι) :=
  MeasurableSpace.comap (prefixDataEquiv N (ι := ι)) inferInstance

variable {α : Type v} [MeasurableSpace α]

theorem measurable_queryList_ofFn {n : ℕ} {f : α → Fin n → Oracle.ScoreEvaluation (ι := ι)}
    (hf : ∀ i, Measurable (fun a => f a i)) : Measurable (fun a => List.ofFn (f a)) := by
  have hm : Measurable (List.ofFn : (Fin n → Oracle.ScoreEvaluation (ι := ι)) →
    List (Oracle.ScoreEvaluation (ι := ι))) := Measurable.of_le_map (iInf_le _ n)
  exact hm.comp (Measurable.of_eval hf)

theorem measurable_queryList_head {n : ℕ} {head : α → Oracle.ScoreEvaluation (ι := ι)}
    (hh : Measurable head) {f : α → Fin n → Oracle.ScoreEvaluation (ι := ι)}
    (hf : ∀ i, Measurable (fun a => f a i)) : Measurable (fun a => head a :: List.ofFn (f a)) := by
  have hm : Measurable (fun a => List.ofFn
      (Fin.cases (motive := fun _ => Oracle.ScoreEvaluation (ι := ι)) (head a) (f a))) :=
    measurable_queryList_ofFn (fun i => Fin.cases hh hf i)
  simpa only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ] using hm

theorem measurable_scoreTrace_head {n : ℕ} {head : α → ScoreEvent ι}
    (hh : Measurable head) {f : α → Fin n → ScoreEvent ι}
    (hf : ∀ i, Measurable (fun a => f a i)) : Measurable (fun a => head a :: List.ofFn (f a)) := by
  have hm : Measurable (fun a => List.ofFn
      (Fin.cases (motive := fun _ => ScoreEvent ι) (head a) (f a))) :=
    measurable_scoreTrace_ofFn (fun i => Fin.cases hh hf i)
  simpa only [List.ofFn_succ, Fin.cases_zero, Fin.cases_succ] using hm

theorem measurable_momentRun {N : ℕ} {f : α → Tests.ExactMomentRun (ι := ι) N}
    (hs : Measurable (fun a => (f a).step)) (hn : Measurable (fun a => (f a).nominalMean))
    (ho : Measurable (fun a => (f a).offset)) (hp : Measurable (fun a => (f a).probes))
    (hm : Measurable (fun a => (f a).momentStatistic)) (ht : Measurable (fun a => (f a).traceEstimate))
    (hq : Measurable (fun a => (f a).evaluations)) : Measurable f := by
  apply measurable_comap_iff.2
  exact hs.prodMk (hn.prodMk (ho.prodMk (hp.prodMk (hm.prodMk (ht.prodMk hq)))))

theorem measurable_momentStatistic {N : ℕ} :
    Measurable (fun r : Tests.ExactMomentRun (ι := ι) N => r.momentStatistic) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (comap_measurable (momentDataEquiv N (ι := ι)))))))

theorem measurable_momentTrace {N : ℕ} :
    Measurable (fun r : Tests.ExactMomentRun (ι := ι) N => r.traceEstimate) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (comap_measurable (momentDataEquiv N (ι := ι))))))))

theorem measurable_momentNominal {N : ℕ} :
    Measurable (fun r : Tests.ExactMomentRun (ι := ι) N => r.nominalMean) :=
  measurable_fst.comp (measurable_snd.comp (comap_measurable (momentDataEquiv N (ι := ι))))

theorem measurable_momentOffset {N : ℕ} :
    Measurable (fun r : Tests.ExactMomentRun (ι := ι) N => r.offset) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (comap_measurable (momentDataEquiv N (ι := ι)))))

end SqrtDiffusion.Algorithm.Execution
