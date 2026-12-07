import SqrtDiffusion.Algorithm.NovemberGridCappedPhysicalTarget
import SqrtDiffusion.Algorithm.NovemberGridRecordingHorizon

/-! Horizon invariance for the actual padded, implemented physical output.
Equality of timeout events would not alone identify an endpoint law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {ι A : Type u} [Fintype ι] [MeasurableSpace A]
local notation "V" => EuclideanSpace ℝ ι

/-- At and after the full deterministic horizon, one more sampled row has
exactly the same state law, including its carried Euclidean endpoint.
The proof uses the true history extension and the Dirac padding kernel. -/
theorem sharedRecording_terminal_state_map_succ
    (S : Kernel (State N V) (Level J)) (K : Kernel (State N V × Level J) A)
    (pad : Draw J A) [IsMarkovKernel S] [IsMarkovKernel K]
    (E : Kernel (Input N J V A) V) [IsMarkovKernel E]
    (μ : Measure (State N V)) [IsProbabilityMeasure μ] {i : ℕ} (hi : N ≤ i) :
    (sharedRecordingLaw μ (liftedRecording S K pad) (liftedCompletion E) (i+1)).map (stateAt (i+1)) =
      (sharedRecordingLaw μ (liftedRecording S K pad) (liftedCompletion E) i).map (stateAt i) := by
  let L := liftedRecording S K pad
  let C := liftedCompletion E
  let P := sharedRecordingLaw μ L C i
  let Q := sharedRecordingLaw μ L C (i+1)
  let R := P ⊗ₘ (L i ⊗ₖ C i)
  let f := fun v : History N J V A i × (Draw J A × State N V) => v.2.2
  let g := fun v : History N J V A i × (Draw J A × State N V) => stateAt i v.1
  have mf : Measurable f := measurable_snd.comp measurable_snd
  have mg : Measurable g := (measurable_stateAt i).comp measurable_fst
  have happ : Q.map (recordedAppend i).symm = R := finiteHistoryLaw_recorded_next μ _ i
  have habs : f =ᵐ[R] g := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun mf mg)
    filter_upwards [sharedRecordingLaw_terminal_ae S K pad E μ hi] with h hh
    have hr : ¬ (stateAt i h).1.val < N := by rw [hh]; exact Nat.lt_irrefl N
    change ∀ᵐ v : Draw J A × State N V ∂(L i ⊗ₖ C i) h, v.2 = stateAt i h
    apply Kernel.ae_compProd_of_ae_ae
      (measurableSet_eq_fun (measurable_snd : Measurable (Prod.snd : Draw J A × State N V → _))
        (measurable_const (a:=stateAt i h)))
    refine Filter.Eventually.of_forall fun d => ?_
    change ∀ᵐ y ∂C i (h,d), y = stateAt i h
    have hd : C i (h,d) = Measure.dirac (stateAt i h) :=
      paddedCompletion_inactive E (liftedInput i (h,d)) hr
    rw [hd, ae_dirac_eq]
    exact rfl
  have rawFst : R.map Prod.fst = P := Measure.fst_compProd P (L i ⊗ₖ C i)
  change Q.map (stateAt (i+1)) = P.map (stateAt i)
  calc
    _ = (Q.map (recordedAppend i).symm).map f := by
      rw [Measure.map_map mf (recordedAppend i).symm.measurable]
      congr 1
    _ = R.map f := by rw [happ]
    _ = R.map g := Measure.map_congr habs
    _ = (R.map Prod.fst).map (stateAt i) := (Measure.map_map (measurable_stateAt i) measurable_fst).symm
    _ = _ := by rw [rawFst]



/-- Implemented state law is unchanged by truncation at the finest-grid
horizon. At a stricter cap both run lengths are the same by definition. -/
theorem implLaw_map_stateAt_min
    (S : Kernel (State N V) (Level J)) (K : Kernel (State N V × Level J) A) (pad : Draw J A)
    [IsMarkovKernel S] [IsMarkovKernel K]
    (E : Addr N J → Kernel (V × A) V) [∀ k, IsMarkovKernel (E k)]
    (ν : Measure V) [IsProbabilityMeasure ν] (M : ℕ) :
    (implLaw S K pad E ν M).map (stateAt M) =
      (implLaw S K pad E ν (min M N)).map (stateAt (min M N)) := by
  by_cases hm : M ≤ N
  · rw [min_eq_left hm]
  · have hn : N ≤ M := Nat.le_of_not_ge hm
    rw [min_eq_right hn]
    refine Nat.le_induction (m:=N) (P:=fun n _ => (implLaw S K pad E ν n).map (stateAt n) =
      (implLaw S K pad E ν N).map (stateAt N)) rfl ?_ M hn
    intro i hi ih
    exact (sharedRecording_terminal_state_map_succ S K pad (implementedLookup E)
      (ν.map (startTag (N:=N))) hi).trans ih

/-- Exact identity of the discharged sampler's *output laws*, including
the timeout value zero and physical √δ scaling, for every M (also M=0,
M=N and M>N). No hypotheses on containment or selector success. -/
theorem implLaw_map_capOutput_min
    (S : Kernel (State N V) (Level J)) (K : Kernel (State N V × Level J) A) (pad : Draw J A)
    [IsMarkovKernel S] [IsMarkovKernel K]
    (E : Addr N J → Kernel (V × A) V) [∀ k, IsMarkovKernel (E k)]
    (ν : Measure V) [IsProbabilityMeasure ν] (M : ℕ) (δ : ℝ) :
    (implLaw S K pad E ν M).map (capOutput M δ) =
      (implLaw S K pad E ν (min M N)).map (capOutput (min M N) δ) := by
  let f : State N (EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι := fun x => if x.1 = terminal N then Real.sqrt δ • x.2 else 0
  have hf : Measurable f := Measurable.ite ((measurableSet_singleton (terminal N)).preimage measurable_fst)
    ((measurable_const (a:=Real.sqrt δ)).smul (measurable_snd : Measurable (Prod.snd : State N V → V))) measurable_const
  change (implLaw S K pad E ν M).map (f ∘ stateAt M) =
    (implLaw S K pad E ν (min M N)).map (f ∘ stateAt (min M N))
  rw [← Measure.map_map hf (measurable_stateAt M), ← Measure.map_map hf (measurable_stateAt (min M N)),
    implLaw_map_stateAt_min S K pad E ν M]

end SqrtDiffusion.NovemberGridPadding.SinglePath
