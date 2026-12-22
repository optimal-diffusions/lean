import DiffusionLower.Revision20261203.PreprocessingProductFamilyObserved
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Book/row grouping with actual conditional observation measures,
and an independent selector/offline-seed tape. This is only a
pushforward identity for the experiment, not a new revealed input. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1600000

variable {B U V R H : Type*} [MeasurableSpace B] [MeasurableSpace U]
  [MeasurableSpace V] [MeasurableSpace R] [MeasurableSpace H]

private theorem dependent_const_compProd_eq_prod (L : Kernel B U) [IsMarkovKernel L]
    (σ : Measure V) [IsProbabilityMeasure σ] :
    L ⊗ₖ Kernel.const (B × U) σ=L ×ₖ Kernel.const B σ := by
  ext b t ht
  rw [Kernel.compProd_apply ht,Kernel.prod_apply,Kernel.const_apply,Measure.prod_apply ht]
  simp only [Kernel.const_apply]

theorem productFamily_group_actual_observation_law
    (μ : Measure B) [IsProbabilityMeasure μ] (L : Kernel B U) [IsMarkovKernel L]
    (σ : Measure V) [IsProbabilityMeasure σ] (G : B × U ≃ᵐ H)
    (ν : Measure H) (hν : ν=(μ ⊗ₘ L).map G)
    (observe : U × V → R) (ho : Measurable observe) :
    (ν.prod σ).map (fun x => ((G.symm x.1).1,observe ((G.symm x.1).2,x.2)))=
      μ ⊗ₘ ((L ×ₖ Kernel.const B σ).map observe) := by
  let f : H × V → B × R := fun x => ((G.symm x.1).1,observe ((G.symm x.1).2,x.2))
  have hG : Measurable (fun x : H × V => G.symm x.1) := G.symm.measurable.comp measurable_fst
  have hf : Measurable f :=
    (measurable_fst.comp hG).prodMk (ho.comp ((measurable_snd.comp hG).prodMk measurable_snd))
  let e : (B × U) × V ≃ᵐ B × (U × V) := MeasurableEquiv.prodAssoc
  let a : B × (U × V) → B × R := Prod.map id observe
  have ha : Measurable a := measurable_id.prodMap ho
  have hPa : (ν.prod σ)=((μ ⊗ₘ L).prod σ).map (Prod.map G id) := by
    rw [hν,← Measure.map_prod_map _ _ G.measurable measurable_id,Measure.map_id]
  have hP : ((μ ⊗ₘ L).prod σ).map e=μ ⊗ₘ (L ×ₖ Kernel.const B σ) := by
    change ((μ ⊗ₘ L).prod σ).map MeasurableEquiv.prodAssoc=_
    rw [← Measure.compProd_const,Measure.compProd_assoc',dependent_const_compProd_eq_prod]
  have hT : f ∘ Prod.map G id=a ∘ e := by
    funext x
    change ((G.symm (G x.1)).1,observe ((G.symm (G x.1)).2,x.2))=(x.1.1,observe (x.1.2,x.2))
    rw [G.symm_apply_apply]
  change (ν.prod σ).map f=_
  rw [hPa,Measure.map_map hf (G.measurable.prodMap measurable_id),hT,
    ← Measure.map_map ha e.measurable,hP,Measure.compProd_map ho]

end
end DiffusionLower.Revision20261203
