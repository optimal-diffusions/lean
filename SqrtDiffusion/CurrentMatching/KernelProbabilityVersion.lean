import Mathlib.Probability.Kernel.Basic

/-! A probability-law version for conditional losses on a.e. terminating
data. The original stopped kernel remains the execution law. Outside its
mass-one set this version is an arbitrary Dirac law, used only on null data. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L O : Type*} [MeasurableSpace L] [MeasurableSpace O]

def probabilityVersion (K : Kernel L O) (o₀ : O) : Kernel L O :=
  Kernel.piecewise (measurableSet_eq_fun (K.measurable_coe MeasurableSet.univ) (measurable_const (a:=(1:ENNReal))))
    K (Kernel.const L (Measure.dirac o₀))

instance probabilityVersion_markov (K : Kernel L O) (o₀ : O) : IsMarkovKernel (probabilityVersion K o₀) := by
  refine ⟨fun l => ?_⟩
  rw [probabilityVersion,Kernel.piecewise_apply]
  split_ifs with h
  · exact ⟨h⟩
  · infer_instance

theorem probabilityVersion_eq (K : Kernel L O) (o₀ : O) (l : L) (h : K l univ = 1) :
    probabilityVersion K o₀ l = K l := by
  rw [probabilityVersion,Kernel.piecewise_apply]
  exact ite_eq_left h

theorem probabilityVersion_ae (K : Kernel L O) (o₀ : O) (ν : Measure L)
    (h : ∀ᵐ l ∂ν, K l univ = 1) : (fun l => probabilityVersion K o₀ l) =ᵐ[ν] K :=
  h.mono fun l hl => probabilityVersion_eq K o₀ l hl

end SqrtDiffusion.CurrentMatching.KernelCompiler
