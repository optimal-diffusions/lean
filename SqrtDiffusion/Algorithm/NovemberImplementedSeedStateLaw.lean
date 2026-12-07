import SqrtDiffusion.Algorithm.NovemberGridRecordingHorizon

/-! The endpoint-state marginal of the implemented full history. The one-step
kernel retains both the selected predictor draw and its matching completion
until the last projection; in particular these draws are not made independent. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A : Type u} [MeasurableSpace Z] [MeasurableSpace A]
variable (S : Kernel (State N Z) (Level J)) (K : Kernel (State N Z × Level J) A)
  (pad : Draw J A) (E : Addr N J → Kernel (Z × A) Z)

/-- One implemented step of the native state chain, with exactly the
original terminal padding, selector, predictor and completion kernels. -/
def implStateKernel : Kernel (State N Z) (State N Z) :=
  ((paddedRecording S K pad) ⊗ₖ paddedCompletion (implementedLookup E)).map Prod.snd

variable [IsMarkovKernel S] [IsMarkovKernel K] [∀ a, IsMarkovKernel (E a)]

instance : IsMarkovKernel (implStateKernel S K pad E) :=
  Kernel.IsMarkovKernel.map _ measurable_snd

/-- Conditioning on a given history uses the native one-step joint row at
exactly the final state of that history. -/
theorem implLiftedJointRow (i : ℕ) (h : History N J Z A i) :
    (liftedRecording S K pad i ⊗ₖ liftedCompletion (implementedLookup E) i) h =
    (paddedRecording S K pad ⊗ₖ paddedCompletion (implementedLookup E)) (stateAt i h) := by
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR]
  rfl

/-- The marginal identity at one further round is obtained by splitting
the actual next coordinate of the implemented history. -/
theorem implLaw_map_stateAt_succ (ν : Measure Z) [IsProbabilityMeasure ν] (i : ℕ) :
    (implLaw S K pad E ν (i+1)).map (stateAt (i+1)) =
      (implStateKernel S K pad E) ∘ₘ ((implLaw S K pad E ν i).map (stateAt i)) := by
  let L := liftedRecording S K pad
  let C := liftedCompletion (implementedLookup E)
  let P := implLaw S K pad E ν i
  let Q := implLaw S K pad E ν (i+1)
  let R := P ⊗ₘ (L i ⊗ₖ C i)
  have happ : Q.map (recordedAppend i).symm = R :=
    finiteHistoryLaw_recorded_next (ν.map (startTag (N:=N))) _ i
  have hr : (L i ⊗ₖ C i).map Prod.snd =
      (implStateKernel S K pad E).comap (stateAt i) (measurable_stateAt i) := by
    apply Kernel.ext
    intro h
    rw [Kernel.comap_apply, implStateKernel, Kernel.map_apply _ measurable_snd,
      Kernel.map_apply _ measurable_snd, implLiftedJointRow S K pad E i h]
  calc
    Q.map (stateAt (i+1)) = (Q.map (recordedAppend i).symm).map (Prod.snd ∘ Prod.snd) := by
      rw [Measure.map_map (measurable_snd.comp measurable_snd) (recordedAppend i).symm.measurable]
      congr 1
    _ = R.map (Prod.snd ∘ Prod.snd) := by rw [happ]
    _ = R.snd.map Prod.snd := (Measure.map_map measurable_snd measurable_snd).symm
    _ = _ := by
      change ((P ⊗ₘ (L i ⊗ₖ C i)).snd).map Prod.snd = _
      rw [Measure.snd_compProd, Measure.map_comp _ _ measurable_snd, hr,
        ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
        Measure.deterministic_comp_eq_map]

/-- All implemented history state marginals are precisely the iterates of
the native state kernel, from the same tagged initial law. -/
theorem implLaw_map_stateAt_eq_bind_pow (ν : Measure Z) [IsProbabilityMeasure ν] (m : ℕ) :
    (implLaw S K pad E ν m).map (stateAt m) =
      (ν.map (startTag (N:=N))).bind (implStateKernel S K pad E ^ m) := by
  induction m with
  | zero =>
    rw [implLaw, sharedRecordingLaw, finiteHistoryLaw_zero,
      Measure.map_map (measurable_stateAt 0) initialRecorded.measurable, pow_zero]
    change (ν.map (startTag (N:=N))).map id = Kernel.id ∘ₘ (ν.map (startTag (N:=N)))
    rw [Measure.map_id, Measure.id_comp]
  | succ m ih =>
    rw [implLaw_map_stateAt_succ, ih, Measure.comp_assoc, pow_succ']
    rfl

end SqrtDiffusion.NovemberGridPadding.SinglePath
