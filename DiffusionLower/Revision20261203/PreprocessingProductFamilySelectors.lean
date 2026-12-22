import DiffusionLower.Revision20261203.PreprocessingProductFamilyGrouping

/-! A finite selector law existentially labels independent real rows.
After forgetting the labels, the joint observation law is the actual
finite mixture of projections, together with the independent true
offline seed. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {J U D Ω : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSpace U]
  [MeasurableSpace D] [MeasurableSpace Ω]

def finiteWeightedSelector (w : J → ℝ≥0∞) : Measure J :=
  Measure.sum (fun j => w j • Measure.dirac j)

theorem finiteWeightedSelector_probability (w : J → ℝ≥0∞) (hw : ∑ j, w j=1) :
    IsProbabilityMeasure (finiteWeightedSelector w) := by
  constructor
  rw [finiteWeightedSelector,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simpa only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one] using hw

theorem finiteWeightedSelector_map_rows (μ : Measure U) [IsProbabilityMeasure μ]
    (w : J → ℝ≥0∞) (f : U × J → D) (hf : Measurable f) :
    (μ.prod (finiteWeightedSelector w)).map f =
      ∑ j, w j • (μ.map (fun x => f (x,j))) := by
  classical
  unfold finiteWeightedSelector
  rw [Measure.prod_sum_right,Measure.map_sum hf.aemeasurable,Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  have hj : Measurable (fun x : U => (x,j)) := measurable_id.prodMk measurable_const
  rw [Measure.prod_smul_right,Measure.map_smul _ hf.aemeasurable,
    Measure.prod_dirac,Measure.map_map hf hj]
  rfl

theorem finiteWeightedSelector_map_rows_and_seed (μ : Measure U) [IsProbabilityMeasure μ]
    (w : J → ℝ≥0∞) (hW : ∑ j, w j=1) (f : U × J → D) (hf : Measurable f)
    (off : Measure Ω) [IsProbabilityMeasure off] :
    (μ.prod ((finiteWeightedSelector w).prod off)).map (fun p => (f (p.1,p.2.1),p.2.2)) =
      (∑ j, w j • (μ.map (fun x => f (x,j)))).prod off := by
  let _ := finiteWeightedSelector_probability w hW
  let e : U × (J × Ω) ≃ᵐ (U × J) × Ω := MeasurableEquiv.prodAssoc.symm
  let g : (U × J) × Ω → D × Ω := Prod.map f id
  have hg : Measurable g := hf.prodMap measurable_id
  have hE := (measurePreserving_prodAssoc μ (finiteWeightedSelector w) off).symm.map_eq
  change (μ.prod ((finiteWeightedSelector w).prod off)).map (g ∘ e)=_
  rw [← Measure.map_map hg e.measurable,hE]
  unfold g
  rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id,finiteWeightedSelector_map_rows μ w f hf]

def uniformIndependentDesignWeights (I : Type*) [Fintype I] (N : ℕ) :
    (Fin N → I) → ℝ≥0∞ :=
  fun _ => ∏ _i : Fin N, ((Fintype.card I : ℝ≥0∞))⁻¹

theorem uniformIndependentDesignWeights_total (I : Type*) [Fintype I] [Nonempty I] (N : ℕ) :
    ∑ j, uniformIndependentDesignWeights I N j=1 := by
  classical
  let c := (Fintype.card I:ℝ≥0∞)
  have hc : c≠0 := by simpa only [c,Nat.cast_ne_zero] using (Fintype.card_ne_zero : Fintype.card I≠0)
  have hC : c≠∞ := by unfold c; simp
  unfold uniformIndependentDesignWeights
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change c^N*(c⁻¹)^N=1
  rw [← mul_pow,ENNReal.mul_inv_cancel hc hC,one_pow]

end
end DiffusionLower.Revision20261203
