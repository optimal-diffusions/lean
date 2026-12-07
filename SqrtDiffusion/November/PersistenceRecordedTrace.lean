import SqrtDiffusion.November.PersistencePaddedCount
import SqrtDiffusion.November.PersistenceTapeHistory
import SqrtDiffusion.Algorithm.NovemberGridExactRealization

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open Finset Preorder

universe u
variable {N J : ℕ} {Z A Ξ : Type u} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

/-- Read a paid row from the peer's actual finite padded history. -/
def persistenceRecordedIndex (n t : ℕ) (h : History N J Z A n) : ℕ :=
  if ht : t≤n then (stateAt t (frestrictLe₂ ht h)).1.val else N

theorem persistence_measurable_recorded_index (n t : ℕ) :
    Measurable (persistenceRecordedIndex (N:=N) (J:=J) (Z:=Z) (A:=A) n t) := by
  unfold persistenceRecordedIndex
  split
  next ht =>
    exact (Measurable.of_discrete.comp measurable_fst).comp
      ((measurable_stateAt t).comp (measurable_frestrictLe₂ ht))
  next => exact measurable_const

omit [MeasurableSpace Ξ] in
theorem persistence_recorded_index (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (v : Sample N Z Ξ) {n t : ℕ} (ht : t≤n) :
    persistenceRecordedIndex n t (recorded D pad v n)=(siteRun D pad v t).val := by
  simp only [persistenceRecordedIndex,dite_eq_left ht,recorded_restrict D pad v ht,stateAt_recorded]
  rfl

omit [MeasurableSpace Ξ] in
/-- The numerical selector is used only through the chosen level at one
live site. Integrate that equality through the checked peer recording. -/
theorem persistence_recorded_count (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (hf σ : ℝ) (scalar : State N Z × Ξ → ℝ)
    (level : ∀ (x : State N Z) (w : Ξ) (hi : x.1.val<N),
      (D (x,w)).1.val=chooseLevel J x.1.val hi hf σ (scalar (x,w)))
    (v : Sample N Z Ξ) :
    let est := fun t => scalar (current D pad v t,v.2 t)
    let K := fun h : History N J Z A N => persistencePaidRows N (fun t => persistenceRecordedIndex N t h)
    K (recorded D pad v N)=fullVisits N J hf σ est := by
  intro est K
  apply (persistence_paid_rows_of_steps N J hf σ est _ _ _).1
  · rw [persistence_recorded_index D pad v (Nat.zero_le N)];rfl
  · intro t ht
    rw [persistence_recorded_index D pad v (Nat.succ_le_of_lt ht),persistence_recorded_index D pad v ht.le]
    let s := siteRun D pad v t
    let x := readState v.1 s
    change (nextSite s (drawAt D pad v t s).1).val=nextIndex N J hf σ (est t) s.val
    by_cases hi : s.val<N
    · have lev := level x (v.2 t) hi
      change (D (x,v.2 t)).1.val=chooseLevel J s.val hi hf σ (est t) at lev
      have pick := (chooseLevel_progress (J:=J) hi hf σ (est t)).2.2.2
      simp only [drawAt,ite_eq_left hi,nextSite,lengthSlots,nextIndex,dite_eq_left hi]
      change min N (s.val+2^(D (x,v.2 t)).1.val)=_
      rw [lev]
      exact min_eq_right pick
    · have term : s.val=N := by have := s.isLt;omega
      rw [nextSite_terminal _ _ term,term,nextIndex_terminal]

/-- Push the actual continuous path, first through its physical grid, then
through the joint tape recording. The conclusion names the peer exactLaw. -/
theorem persistence_recorded_physical_law {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (grid : X→Path N Z) (hg : Measurable grid)
    (D : State N Z × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)
    (T : Measure (ℕ→Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (fresh : FreshCuts T τ) (K : Site N × Site N → Kernel Z Z) [∀ i,IsMarkovKernel (K i)]
    (markov : DeterministicMarkov (P.map grid) K) (diag : ∀ s,K (s,s)=Kernel.id)
    (selector : Kernel (State N Z) (Level J)) (predictor : Kernel (State N Z × Level J) A)
    [IsMarkovKernel selector] [IsMarkovKernel predictor]
    (row : ∀ x : State N Z,x.1.val<N → τ.map (fun w => D (x,w))=(selector ⊗ₖ predictor) x)
    (n : ℕ) :
    MeasurePreserving (fun w : X×(ℕ→Ξ) => recorded D pad (grid w.1,w.2) n) (P.prod T)
      (exactLaw selector predictor pad (pairRows K) (initialMarginal (P.map grid)) n) := by
  exact (persistence_tape_history P T grid hg (fun v => recorded D pad v n) (measurable_recorded D pad hD n) _
    (recorded_law_eq_exactLaw D pad hD (P.map grid) T τ fresh K markov diag selector predictor row n)).2

end SqrtDiffusion.November
