import SqrtDiffusion.CurrentMatching.PreprocessingOfflineExecution
import SqrtDiffusion.CurrentMatching.KernelPublicParameters

/-! The canonical public saved-data law equals the actual offline program's
law. Its construction contains no offline tape in the saved vector. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler
variable {L Q R : Type*} [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace R]
  [Nonempty Q] [Nonempty R] [StandardBorelSpace Q]
variable (N : ℕ) [StandardBorelSpace (Saved N Q R ⊕ Q)]

def publicSavedKernel (q₀ : Q) (r₀ : R) (κ : Kernel (L × History Q R) Q) [IsMarkovKernel κ]
    (f : Q → R) (hf : Measurable f) : Kernel L (Saved N Q R) :=
  publicOutputKernel (offlinePolicy N q₀ r₀ κ) f hf

theorem offline_public_termination (q₀ : Q) (r₀ : R)
    (κ : Kernel (L × History Q R) Q) [IsMarkovKernel κ]
    (f : Q → R) (hf : Measurable f) (l : L) :
    publicOutputProbability (offlinePolicy N q₀ r₀ κ) l f univ = 1 := by
  obtain ⟨G,hG,hrep⟩ := κ.exists_measurable_map_eq_unitInterval
  let G' := Function.uncurry G
  have hG' : Measurable G' := hG
  have hrep' : ∀ p, (volume : Measure unitInterval).map (fun u => G' (p,u)) = κ p := hrep
  let F := offlineAction N q₀ r₀ G'
  let hF := measurable_offlineAction N q₀ r₀ G' hG'
  have hFrep := offlineAction_represents N q₀ r₀ κ G' hG' hrep'
  apply (public_termination_iff (offlinePolicy N q₀ r₀ κ) F hF hFrep q₀ (fun _ => (q₀,r₀)) l f hf).mpr
  exact Filter.Eventually.of_forall fun w => (offline_fixed_run N q₀ r₀ G' hG' l f w).1

instance publicSavedKernel_markov (q₀ : Q) (r₀ : R)
    (κ : Kernel (L × History Q R) Q) [IsMarkovKernel κ]
    (f : Q → R) (hf : Measurable f) : IsMarkovKernel (publicSavedKernel N q₀ r₀ κ f hf) := by
  refine ⟨fun l => ⟨?_⟩⟩
  rw [publicSavedKernel,publicOutputKernel_apply,publicOutputLaw_apply _ _ _ _ _ MeasurableSet.univ]
  exact offline_public_termination N q₀ r₀ κ f hf l

theorem offline_result_kernel (q₀ : Q) (r₀ : R)
    (κ : Kernel (L × History Q R) Q) [IsMarkovKernel κ]
    (G : ((L × History Q R) × unitInterval) → Q) (hG : Measurable G)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => G (p,u)) = κ p)
    (f : Q → R) (hf : Measurable f) :
    parameterResultKernel (offlineAction N q₀ r₀ G) (measurable_offlineAction N q₀ r₀ G hG)
      q₀ (fun _ => (q₀,r₀)) f = publicSavedKernel N q₀ r₀ κ f hf := by
  apply Kernel.ext
  intro l
  exact parameterResultKernel_public_of_termination (offlinePolicy N q₀ r₀ κ) _ _
    (offlineAction_represents N q₀ r₀ κ G hG hrep) q₀ (fun _ => (q₀,r₀)) f hf l
    (offline_public_termination N q₀ r₀ κ f hf l)

end SqrtDiffusion.CurrentMatching.Preprocessing
