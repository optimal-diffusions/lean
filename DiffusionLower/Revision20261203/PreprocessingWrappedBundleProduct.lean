import DiffusionLower.Revision20261203.PreprocessingWrappedProspectiveRows
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Independence.Integration

/-! Product of the actual fixed-label book/row kernel couplings.
The conditional kernel after grouping books is precisely the product of
the local row kernels, and not a surrogate independent-observation law. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3200000

variable {I B D : Type*} [Fintype I] [MeasurableSpace B] [MeasurableSpace D]

def wrappedProductBookKernel (κ : I → Kernel B D) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (I → B) (I → D) where
  toFun a := Measure.pi (fun i => κ i (a i))
  measurable' := by
    let W := fun (a : I → B) => Measure.pi (fun i => κ i (a i))
    let _ (a : I → B) : IsProbabilityMeasure (W a) := by unfold W; infer_instance
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨s,hs,rfl⟩
    change Measurable (fun a : I → B => (Measure.pi (fun i => κ i (a i))) (univ.pi s))
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ (fun i _ =>
      (Kernel.measurable_coe (κ i) (hs i (mem_univ i))).comp (measurable_pi_apply i))

instance wrappedProductBookKernel_markov (κ : I → Kernel B D) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (wrappedProductBookKernel κ) :=
  ⟨fun a => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => κ i (a i))))⟩

@[simp] theorem wrappedProductBookKernel_apply (κ : I → Kernel B D)
    [∀ i, IsMarkovKernel (κ i)] (a : I → B) :
    wrappedProductBookKernel κ a=Measure.pi (fun i => κ i (a i)) := rfl

theorem wrapped_bundle_product_eq_exact_conditional_book_and_rows
    (μ : I → Measure B) [∀ i, IsProbabilityMeasure (μ i)]
    (κ : I → Kernel B D) [∀ i, IsMarkovKernel (κ i)] :
    ((Measure.pi μ) ⊗ₘ wrappedProductBookKernel κ).map
      (fun p : (I → B) × (I → D) => fun i => (p.1 i,p.2 i)) =
        Measure.pi (fun i => μ i ⊗ₘ κ i) := by
  let F : (I → B) × (I → D) → I → B × D := fun p i => (p.1 i,p.2 i)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  symm
  apply Measure.pi_eq
  intro T hT
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hT), Measure.compProd_apply
    ((MeasurableSet.univ_pi hT).preimage hF)]
  let g : I → B → ℝ≥0∞ := fun i a => κ i a (Prod.mk a ⁻¹' T i)
  have hg (i : I) : Measurable (g i) := Kernel.measurable_kernel_prodMk_left (hT i)
  have hE (a : I → B) : Prod.mk a ⁻¹' (F ⁻¹' (univ.pi T)) =
      univ.pi (fun i => Prod.mk (a i) ⁻¹' T i) := by
    ext x
    simp only [F,mem_preimage,mem_univ_pi]
  simp_rw [hE,wrappedProductBookKernel_apply,Measure.pi_pi]
  change (∫⁻ a : I → B, ∏ i, g i (a i) ∂Measure.pi μ) = _
  have hInd : iIndepFun (fun i (a : I → B) => g i (a i)) (Measure.pi μ) :=
    iIndepFun_pi (μ:=μ) (X:=g) (fun i => (hg i).aemeasurable)
  have HH := lintegral_prod_eq_prod_lintegral_of_indepFun
    Finset.univ (fun i (a : I → B) => g i (a i)) hInd
    (fun i => (hg i).comp (measurable_pi_apply i))
  rw [HH]
  apply Finset.prod_congr rfl
  intro i _
  rw [← lintegral_map (hg i) (measurable_pi_apply i),(measurePreserving_eval μ i).map_eq,
    Measure.compProd_apply (hT i)]

/-- A separate actual product-kernel expression for the rows consumed
after selectors are given. In particular, repeated generating labels
still select distinct row indices and thus independent observations. -/
theorem wrapped_bundle_selected_rows_conditional
    {J X : Type*} [Fintype J] [MeasurableSpace X]
    (κ : I → Kernel B (J → X)) [∀ i, IsMarkovKernel (κ i)]
    (rows : I → B → J → Measure X) [∀ i a k, IsProbabilityMeasure (rows i a k)]
    (hκ : ∀ i a, κ i a = Measure.pi (rows i a)) (a : I → B) (j : J → I) :
    (wrappedProductBookKernel κ a).map (fun x k => x (j k) k) =
      Measure.pi (fun k => rows (j k) (a (j k)) k) := by
  simp_rw [wrappedProductBookKernel_apply,hκ]
  exact wrapped_prospective_given_selected_labels (fun i => rows i (a i)) j

end
end DiffusionLower.Revision20261203
