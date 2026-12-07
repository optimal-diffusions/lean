import DiffusionLower.Model.PositiveQueries

/-! A total-address legacy program whose actual queries are positive can be
represented by exactly the same positive-query algorithm. Only unreachable
addresses are replaced; neither a stopped output nor a charged call changes. -/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower
noncomputable section

variable {d : ℕ}

def positiveAddress (q : Query d) : PositiveQuery d :=
  if h : 0 < q.1 then ⟨q,h⟩ else ⟨(1,0),zero_lt_one⟩

theorem measurable_positiveAddress : Measurable (positiveAddress (d:=d)) := by
  let S : Set (Query d) := {q | 0 < q.1}
  change Measurable (fun q : Query d => if h : q ∈ S then (⟨q,h⟩ : PositiveQuery d)
    else ⟨(1,0),zero_lt_one⟩)
  exact Measurable.dite (s:=S) measurable_id measurable_const
    (measurableSet_lt measurable_const measurable_fst)

namespace Algorithm
variable {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d))

def restrictPositive : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d) :=
  A.readdress positiveAddress measurable_positiveAddress

variable {D δ esc : ℝ} (I : Input d D δ esc) (μ : Measure Ω)

theorem restrictPositive_actual (ω : Ω) (h : A.Halts I.oracle ω)
    (hSafe : ∀ n, A.Active I.oracle ω n → 0 < (A.nthQuery I.oracle ω n).1) :
    A.restrictPositive.Halts I.positiveOracle ω ∧
      A.restrictPositive.queryCount I.positiveOracle ω = A.queryCount I.oracle ω ∧
      A.restrictPositive.result I.positiveOracle ω = A.result I.oracle ω := by
  let g : Query d → Euc d := I.positiveOracle ∘ positiveAddress
  have hagree : ∀ n, A.Active I.oracle ω n →
      I.oracle (A.nthQuery I.oracle ω n) = g (A.nthQuery I.oracle ω n) := by
    intro n hn
    simp only [g,Function.comp_def,positiveAddress,dite_eq_left (hSafe n hn),Input.positiveOracle]
  obtain ⟨hg,ht,hout⟩ := A.result_congr h hagree
  have hc : A.queryCount g ω = A.queryCount I.oracle ω := by
    rw [A.queryCount_eq_haltTime hg,A.queryCount_eq_haltTime h,ht]
  exact ⟨hg,hc,hout⟩

theorem restrictPositive_run_ae
    (h : ∀ᵐ ω ∂μ, A.Halts I.oracle ω)
    (hSafe : ∀ ω n, A.Active I.oracle ω n → 0 < (A.nthQuery I.oracle ω n).1) :
    ∀ᵐ ω ∂μ, A.restrictPositive.Halts I.positiveOracle ω ∧
      A.restrictPositive.queryCount I.positiveOracle ω = A.queryCount I.oracle ω ∧
      A.restrictPositive.result I.positiveOracle ω = A.result I.oracle ω :=
  h.mono (fun ω hω => A.restrictPositive_actual I ω hω (hSafe ω))

theorem restrictPositive_count
    (h : ∀ᵐ ω ∂μ, A.Halts I.oracle ω)
    (hSafe : ∀ ω n, A.Active I.oracle ω n → 0 < (A.nthQuery I.oracle ω n).1) :
    A.restrictPositive.expectedCount I.positiveOracle μ = A.expectedCount I.oracle μ :=
  lintegral_congr_ae ((A.restrictPositive_run_ae I μ h hSafe).mono (fun _ hω => hω.2.1))

theorem restrictPositive_output
    (h : ∀ᵐ ω ∂μ, A.Halts I.oracle ω)
    (hSafe : ∀ ω n, A.Active I.oracle ω n → 0 < (A.nthQuery I.oracle ω n).1) :
    positiveOutput A.restrictPositive μ I = outputLaw A μ I :=
  Measure.map_congr ((A.restrictPositive_run_ae I μ h hSafe).mono (fun _ hω => hω.2.2))

end Algorithm
end
end DiffusionLower
