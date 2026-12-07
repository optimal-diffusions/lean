import SqrtDiffusion.November.PersistenceRecordedTrace
import SqrtDiffusion.November.PersistenceStoppedSampler

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open Finset Preorder
universe u
variable {N J : ℕ} {Z A Ξ : Type u} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

omit [MeasurableSpace Ξ] in
/-- If the actual carried has not reached the terminal site, its first
M+1 sites are all live, even though only M transitions were paid for. -/
theorem persistence_incomplete_prefix (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (M : ℕ) (v : Sample N Z Ξ)
    (live : (siteRun D pad v (min M N)).val≠N) :
    M<persistencePaidRows N (fun t => persistenceRecordedIndex N t (recorded D pad v N)) := by
  have mN : M<N := by
    by_contra! h
    rw [min_eq_right h,siteRun_terminal D pad v le_rfl] at live
    exact live rfl
  rw [min_eq_left mN.le] at live
  have alive (i) (hi : i<M+1) : persistenceRecordedIndex N i (recorded D pad v N)<N := by
    rw [persistence_recorded_index D pad v (by omega)]
    have le := (siteRun_mono D pad v (Nat.le_of_lt_succ hi) : siteRun D pad v i≤siteRun D pad v M)
    have bound := (siteRun D pad v M).isLt
    change (siteRun D pad v i).val≤(siteRun D pad v M).val at le
    omega
  change M<∑ i ∈ range N,if persistenceRecordedIndex N i (recorded D pad v N)<N then 1 else 0
  have sm : (∑ i ∈ range (M+1),if persistenceRecordedIndex N i (recorded D pad v N)<N then 1 else 0)=M+1 := by
    calc
      _ = ∑ _i ∈ range (M+1),(1:ℕ) := sum_congr rfl fun i hi => ite_eq_left (alive _ (mem_range.mp hi))
      _ = _ := by simp
  have sub := sum_le_sum_of_subset_of_nonneg (s:=range (M+1)) (t:=range N)
    (f:=fun i => if persistenceRecordedIndex N i (recorded D pad v N)<N then (1:ℕ) else 0)
    (range_mono (by omega)) (fun i _ _ => Nat.zero_le _)
  omega

/-- A common stopped-carried readout compares to the exact terminal law
using an exact-law success identity only. No statement about the future of
the approximate path conditional on stopping enters. -/
theorem persistence_prefix_transfer {H Y : Type*} [MeasurableSpace H] [MeasurableSpace Y] [Zero Y]
    (P Q : Measure H) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ok : Set H} (hOk : MeasurableSet ok) {carried last : H→Y}
    (hp : Measurable carried) (hl : Measurable last)
    (agree : ∀ᵐ h ∂P,h∈ok → carried h=last h) :
    let result := ok.indicator carried
    squaredHellinger (P.map last) (Q.map result)≤2*squaredHellinger P Q+4*P.real okᶜ := by
  classical
  intro result
  let K := fun h => if h∈ok then (0:ℕ) else 1
  let raw := fun h => if h∈ok then carried h else last h
  have hK : Measurable K := Measurable.ite hOk measurable_const measurable_const
  have hr : Measurable raw := hp.piecewise hOk hl
  have same : P.map raw=P.map last := Measure.map_congr (by
    filter_upwards [agree] with h hh
    by_cases hin : h∈ok
    · simpa only [raw,ite_eq_left hin] using hh hin
    · simp only [raw,ite_eq_right hin])
  have stop : cappedOutput K 0 raw=result := by
    funext h
    by_cases hin : h∈ok <;> simp [cappedOutput,K,raw,result,hin]
  have ov : {h | 0<K h}=okᶜ := by
    ext h;by_cases hin : h∈ok <;> simp [K,hin]
  simpa only [same,stop,ov] using cap_transfer P Q hK 0 hr

/-- The implemented finite-carried measure is literally the restriction of
the named full implemented history. -/
theorem persistence_impl_prefix_map
    (S : Kernel (State N Z) (Level J)) (P : Kernel (State N Z × Level J) A) (pad : Draw J A)
    [IsMarkovKernel S] [IsMarkovKernel P] (D : Addr N J → Kernel (Z×A) Z)
    [∀ i,IsMarkovKernel (D i)] (ν : Measure Z) [IsProbabilityMeasure ν] {m n : ℕ} (hm : m≤n) :
    (implLaw S P pad D ν n).map (frestrictLe₂ hm)=implLaw S P pad D ν m :=
  finiteHistoryLaw_map_frestrictLe₂ _ _ hm

end SqrtDiffusion.November
