import SqrtDiffusion.November.PersistenceStoppedSampler
import SqrtDiffusion.Algorithm.NovemberGridRecording

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.NovemberGridPadding
universe u
/-- Unhalved H² on the actual named exact/implemented padded histories.
Only live endpoint losses remain; decisions are the same kernel on both
sides. The integrals are on the exact history. -/
theorem persistence_recorded_history_loss {N J : ℕ} {Z A : Type u}
    [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace.CountablyGenerated Z]
    [MeasurableSpace.CountablyGenerated A]
    (S : Kernel (State N Z) (Level J)) (P : Kernel (State N Z × Level J) A) (pad : Draw J A)
    [IsMarkovKernel S] [IsMarkovKernel P]
    (E₀ : Addr N J → Kernel Z Z) (D : Addr N J → Kernel (Z×A) Z)
    [∀ i,IsMarkovKernel (E₀ i)] [∀ i,IsMarkovKernel (D i)]
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    squaredHellinger (exactLaw S P pad E₀ μ n) (implLaw S P pad D ν n) ≤
      4*squaredHellinger μ ν+4*∫ h,∑ i : Fin n,liveLoss E₀ D i (recordedAugmentation i n i.isLt h)
        ∂(exactLaw S P pad E₀ μ n) := by
  have h := squaredHellinger_sharedRecordingLaw_map_le_active
    (μ.map (startTag (N:=N))) (ν.map (startTag (N:=N)))
    (liftedRecording S P pad) (exactComplete (Ω:=A) E₀) (implComplete D) n id measurable_id
    active (liftedCompletion_inactive (exactLookup E₀) (implementedLookup D))
  have heq (i : ℕ) (p : History N J Z A i × Draw J A) :
      (if active i p then sharedRecordingLocalLoss (exactComplete (Ω:=A) E₀) (implComplete D) i p else 0)=liveLoss E₀ D i p := by
    by_cases hp : (liftedInput i p).1.1.val<N
    · simpa [active,hp,liveLoss,sharedRecordingLocalLoss,exactComplete,implComplete,liftedCompletion,Kernel.comap_apply]
        using squaredHellinger_paddedCompletion_active (exactLookup E₀) (implementedLookup D) (liftedInput i p) hp
    · simp [active,liveLoss,hp]
  have embed : MeasurableEmbedding (startTag (N:=N) (Z:=Z)) :=
    measurableEmbedding_prodMk_left (⟨0,Nat.zero_lt_succ N⟩ : Site N)
  rw [squaredHellinger_map μ ν embed] at h
  simpa only [Measure.map_id,heq,exactLaw,implLaw] using h

end SqrtDiffusion.November
