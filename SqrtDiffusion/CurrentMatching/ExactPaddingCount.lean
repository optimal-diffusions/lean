import SqrtDiffusion.CurrentMatching.ExactPadding

/-! Exact N-query preprocessing remains exact after native zero-padding
simulation; finite counts imply actual termination, including N=0. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactPadding
open DiffusionLower DiffusionLower.Revision20261203

theorem haltTime_of_count_eq {Ω Q R O : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace R] [MeasurableSpace O] (A : Algorithm Ω Q R O)
    (f : Q → R) (ω : Ω) (N : ℕ) (hc : A.queryCount f ω=(N:ℝ≥0∞)) : A.haltTime f ω=N := by
  have hh : A.Halts f ω := by
    by_contra hn
    rw [A.queryCount_eq_top_of_not_halts hn] at hc
    exact ENNReal.natCast_ne_top N hc.symm
  have ht := A.queryCount_eq_haltTime hh
  exact_mod_cast ht.symm.trans hc

theorem pad_haltTime {m p N : ℕ} {esc : ℝ} {Ω Λ T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]
    (hm : 0<m) (I : Input m m 1 esc)
    (A : OriginalPrep (m+p) N Ω T) (F : OriginalFresh (m+p) N T Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (hc : ∀ o s, A.queryCount o s=(N:ℝ≥0∞))
    (x : PairData m N × (PairData p N × Ω)) :
    (originalPadNativePrep A).haltTime I.positiveOracle x=N := by
  let w : Λ := Classical.choice (nonempty_of_isProbabilityMeasure fresh)
  have h := (originalPad_counts_and_output hm (asPaddable (p:=p) I) A F x w).2.1
  apply haltTime_of_count_eq
  exact h.trans (hc _ _)

end SqrtDiffusion.CurrentMatching.ExactPadding
