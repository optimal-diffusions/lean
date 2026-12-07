import SqrtDiffusion.Algorithm.Execution.MomentExecutionMeasurable

/-! # Full-data measurable equivalences and reached-stage flags -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
universe u v
variable {ι : Type u} {α : Type v} [MeasurableSpace α]
local notation "E" => EuclideanSpace ℝ ι

/-- The installed structure is exactly the full numerical-product structure. -/
def momentDataMeasurableEquiv (N : ℕ) : Tests.ExactMomentRun (ι := ι) N ≃ᵐ MomentData N ι where
  toEquiv := momentDataEquiv N
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    apply measurable_comap_iff.2
    change Measurable (fun p : MomentData N ι => p)
    exact measurable_id

def prefixDataMeasurableEquiv (N : ℕ) : CoarsePrefixResult N ι ≃ᵐ PrefixData N ι where
  toEquiv := prefixDataEquiv N
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    apply measurable_comap_iff.2
    have he : (prefixDataEquiv N (ι := ι)) ∘ (prefixDataEquiv N).symm = id :=
      (prefixDataEquiv N).self_comp_symm
    rw [he]
    exact measurable_id

variable {N : ℕ} {m : α → EuclideanSpace ℝ ι} {r0 r1 : α → Tests.ExactMomentRun (ι := ι) N} {mix : α → ℝ}

theorem measurable_startRejected (hm : Measurable m) (h0 : Measurable r0) :
    Measurable (fun a => CoarsePrefixResult.startRejected (m a) (r0 a)) := by
  apply measurable_comap_iff.2
  exact measurable_inl.comp (hm.prodMk h0)

theorem measurable_lookaheadRejected (hm : Measurable m) (h0 : Measurable r0) (h1 : Measurable r1) :
    Measurable (fun a => CoarsePrefixResult.lookaheadRejected (m a) (r0 a) (r1 a)) := by
  apply measurable_comap_iff.2
  exact measurable_inr.comp (measurable_inl.comp (hm.prodMk (h0.prodMk h1)))

theorem measurable_mixedRejected (hm : Measurable m) (h0 : Measurable r0) (h1 : Measurable r1)
    (hS : Measurable mix) :
    Measurable (fun a => CoarsePrefixResult.mixedRejected (m a) (r0 a) (r1 a) (mix a)) := by
  apply measurable_comap_iff.2
  exact measurable_inr.comp (measurable_inr.comp (measurable_inl.comp (hm.prodMk (h0.prodMk (h1.prodMk hS)))))

theorem measurable_ready (hm : Measurable m) (h0 : Measurable r0) (h1 : Measurable r1)
    (hS : Measurable mix) :
    Measurable (fun a => CoarsePrefixResult.ready (m a) (r0 a) (r1 a) (mix a)) := by
  apply measurable_comap_iff.2
  exact measurable_inr.comp (measurable_inr.comp (measurable_inr.comp (hm.prodMk (h0.prodMk (h1.prodMk hS)))))

theorem measurable_startPassed : Measurable (CoarsePrefixResult.startPassed (N := N) (ι := ι)) := by
  have h : Measurable (fun p : PrefixData N ι => p.elim (fun _ => false) (fun _ => true)) :=
    measurable_const.sumElim measurable_const
  convert h.comp (comap_measurable (prefixDataEquiv N (ι := ι))) using 1
  ext r
  cases r <;> rfl

theorem measurable_lookaheadPassed : Measurable (CoarsePrefixResult.lookaheadPassed (N := N) (ι := ι)) := by
  have h : Measurable (fun p : PrefixData N ι => p.elim (fun _ => false)
    (fun q => q.elim (fun _ => false) (fun _ => true))) :=
    measurable_const.sumElim (measurable_const.sumElim measurable_const)
  convert h.comp (comap_measurable (prefixDataEquiv N (ι := ι))) using 1
  ext r
  cases r <;> rfl

theorem measurable_prefixIsReady : Measurable (CoarsePrefixResult.isReady (N := N) (ι := ι)) := by
  have h : Measurable (fun p : PrefixData N ι => p.elim (fun _ => false)
    (fun q => q.elim (fun _ => false) (fun t => t.elim (fun _ => false) (fun _ => true)))) :=
    measurable_const.sumElim (measurable_const.sumElim (measurable_const.sumElim measurable_const))
  convert h.comp (comap_measurable (prefixDataEquiv N (ι := ι))) using 1
  ext r
  cases r <;> rfl

theorem measurable_prefixQueryCount : Measurable (CoarsePrefixResult.queryCount (N := N) (ι := ι)) := by
  have hp := measurableSet_eq_fun (measurable_startPassed (N := N) (ι := ι)) (measurable_const (a := true))
  exact Measurable.ite hp measurable_const measurable_const

end SqrtDiffusion.Algorithm.Execution
