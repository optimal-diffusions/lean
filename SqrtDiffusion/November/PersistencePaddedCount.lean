import SqrtDiffusion.November.PersistenceScheduledJacobianCap

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector
/-- Number of unpadded visits read directly from the first N transitions. -/
def persistencePaidRows (N : ℕ) (index : ℕ→ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, if index i<N then 1 else 0

theorem persistence_measurable_paid_rows {H : Type*} [MeasurableSpace H] (N : ℕ)
    (index : ℕ→H→ℕ) (hi : ∀ i,Measurable (index i)) :
    Measurable (fun h => persistencePaidRows N (fun t => index t h)) := by
  unfold persistencePaidRows
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_lt (hi i) measurable_const) measurable_const measurable_const

/-- Agreement of the current site and one-step selector rule only up to N
already identifies the measurable paid-row count and terminal index. -/
theorem persistence_paid_rows_of_steps (N J : ℕ) (hf σ : ℝ) (est : ℕ→ℝ) (index : ℕ→ℕ)
    (start : index 0=0) (advance : ∀ t<N,index (t+1)=nextIndex N J hf σ (est t) (index t)) :
    persistencePaidRows N index=fullVisits N J hf σ est ∧ index N=N := by
  let K := fullVisits N J hf σ est
  have agreement (t) (ht : t≤N) : index t=run N J hf σ est t := by
    induction t with
    | zero => exact start
    | succ t ih => rw [advance _ (by omega),ih (by omega)];rfl
  have kn : K≤N := Nat.find_min' (p:=fun t => run N J hf σ est t=N) _ (run_terminal ..)
  have stays (j : ℕ) : run N J hf σ est (K+j)=N := by
    induction j with
    | zero => exact run_fullVisits ..
    | succ j ih => rw [Nat.add_succ,run,ih,nextIndex_terminal]
  have same (t) (ht : t<N) : index t<N ↔ t<K := by
    rw [agreement _ ht.le]
    constructor
    · intro prior
      by_contra! h
      have stop := stays (t-K)
      rw [Nat.add_sub_of_le h] at stop
      omega
    · exact run_lt_before_full
  refine ⟨?_,(agreement _ le_rfl).trans (run_terminal ..)⟩
  unfold persistencePaidRows
  calc
    _ = ∑ i ∈ Finset.range N, if i<K then (1:ℕ) else 0 :=
      Finset.sum_congr rfl fun i hi => by simp only [same _ (Finset.mem_range.mp hi)]
    _ = (Finset.range K).card := by
      rw [←Finset.sum_filter]
      have eq : (Finset.range N).filter (fun t => t<K)=Finset.range K := by
        ext i;simp only [Finset.mem_filter,Finset.mem_range];omega
      simp [eq]
    _ = _ := Finset.card_range _

end SqrtDiffusion.November
