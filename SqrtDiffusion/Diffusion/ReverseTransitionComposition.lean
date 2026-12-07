import SqrtDiffusion.Diffusion.ReverseCutLaw

/-! # Time-inhomogeneous composition of the actual returned-endpoint kernels -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b c : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hac : a ≤ c) (hcb : c ≤ b)

/-- The posterior clock and fixed eta are unchanged on both pieces. -/
theorem reverseTransitionKernel_comp :
    reverseTransitionKernel prior hD hm heta (hac.trans hcb) =
      (reverseTransitionKernel prior hD hm heta hcb) ∘ₖ
        (reverseTransitionKernel prior hD hm heta hac) := by
  ext x A hA
  let e : VectorPath a c ι → EuclideanSpace ℝ ι :=
    fun v => reverseSolutionPath prior hD hm heta hac (x,v) ⟨c,hac,le_rfl⟩
  have he : Measurable e := by
    simpa only [e,Function.comp_def] using
      (measurable_reverseSolutionPath_eval prior hD hm heta hac ⟨c,hac,le_rfl⟩).comp
        measurable_prodMk_left
  let f : VectorPath a c ι × VectorPath c b ι → EuclideanSpace ℝ ι :=
    fun p => reverseSolutionPath prior hD hm heta hcb (e p.1,p.2) ⟨b,hcb,le_rfl⟩
  have hf : Measurable f := by
    simpa only [f,Function.comp_def] using
      (measurable_reverseSolutionPath_eval prior hD hm heta hcb ⟨b,hcb,le_rfl⟩).comp
        ((he.comp measurable_fst).prodMk measurable_snd)
  have hret : reverseTransitionKernel prior hD hm heta (hac.trans hcb) x =
      ((vectorPathLaw hac ι).prod (vectorPathLaw hcb ι)).map f := by
    rw [reverseTransitionKernel_apply,← vectorPathLaw_cut hac hcb,
      Measure.map_map hf ((measurable_vectorPast hcb).prodMk (measurable_vectorFuture hac hcb))]
    congr 1
    funext w
    exact reverseSolutionPath_terminal_cut prior hD hm heta hac hcb x w
  rw [hret,Measure.map_apply hf hA,Measure.prod_apply (hf hA),
    Kernel.comp_apply' _ _ _ hA,reverseTransitionKernel_apply]
  rw [lintegral_map ((reverseTransitionKernel prior hD hm heta hcb).measurable_coe hA) he]
  apply lintegral_congr
  intro v
  have hv : Measurable (fun q : VectorPath c b ι =>
      reverseSolutionPath prior hD hm heta hcb (e v,q) ⟨b,hcb,le_rfl⟩) := by
    simpa only [Function.comp_def] using
      (measurable_reverseSolutionPath_eval prior hD hm heta hcb ⟨b,hcb,le_rfl⟩).comp
        measurable_prodMk_left
  rw [reverseTransitionKernel_apply,Measure.map_apply hv hA]
  rfl

theorem reverseTransitionKernel_comp_measure (μ : Measure (EuclideanSpace ℝ ι)) :
    (reverseTransitionKernel prior hD hm heta (hac.trans hcb)) ∘ₘ μ =
      (reverseTransitionKernel prior hD hm heta hcb) ∘ₘ
        ((reverseTransitionKernel prior hD hm heta hac) ∘ₘ μ) := by
  rw [Measure.comp_assoc,reverseTransitionKernel_comp prior hD hm heta hac hcb]

theorem reverseTransitionKernel_comp_apply (x : EuclideanSpace ℝ ι)
    (A : Set (EuclideanSpace ℝ ι)) (hA : MeasurableSet A) :
    reverseTransitionKernel prior hD hm heta (hac.trans hcb) x A =
      ∫⁻ z, reverseTransitionKernel prior hD hm heta hcb z A
        ∂reverseTransitionKernel prior hD hm heta hac x := by
  rw [reverseTransitionKernel_comp prior hD hm heta hac hcb,Kernel.comp_apply' _ _ _ hA]

end SqrtDiffusion.Diffusion
