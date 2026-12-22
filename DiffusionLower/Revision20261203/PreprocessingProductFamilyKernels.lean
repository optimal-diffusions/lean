import DiffusionLower.Revision20261203.PreprocessingProductPositiveQuery

/-! Reusable measurable kernels for a literal family of observed
instances and its genuine conditional fresh outputs. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2350000

variable {d N : ℕ} {B Ω Λ S : Type*} [MeasurableSpace B] [MeasurableSpace Ω]
  [MeasurableSpace Λ] [MeasurableSpace S]

abbrev ProductFamilyHistory (d N : ℕ) (B Ω : Type*) := B × (PairData d N × Ω)

def productFamilyTarget (prior : Kernel B (Euc d)) : Kernel (ProductFamilyHistory d N B Ω) (Euc d) :=
  ((prior ×ₖ Kernel.const _ (stdGaussian (Euc d))).map (fun z : Euc d × Euc d => z.1+z.2))
    |>.comap Prod.fst measurable_fst

theorem productFamilyTarget_apply (prior : Kernel B (Euc d)) [IsMarkovKernel prior]
    (x : ProductFamilyHistory d N B Ω) :
    productFamilyTarget prior x=smoothed (prior x.1) 1 := by
  unfold productFamilyTarget
  rw [Kernel.comap_apply,Kernel.map_apply _ (by fun_prop),Kernel.prod_apply,Kernel.const_apply,smoothed]
  simp only [Real.sqrt_one,one_smul]

instance productFamilyTarget_markov (prior : Kernel B (Euc d)) [IsMarkovKernel prior] :
    IsMarkovKernel (productFamilyTarget (N:=N) (Ω:=Ω) prior) := by
  refine ⟨fun x => ?_⟩
  rw [productFamilyTarget_apply]
  exact isProbabilityMeasure_smoothed _ _

variable (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (oracle : B → ProductPositiveQuery d → Euc d)

def productFamilyOffCost (x : ProductFamilyHistory d N B Ω) : ℝ≥0∞ :=
  (prepToProductQuery A).queryCount (oracle x.1) x.2

def productFamilyFreshArgs (x : ProductFamilyHistory d N B Ω × Λ) :
    B × ((PairData d N × S) × Λ) :=
  (x.1.1,((x.1.2.1,(prepToProductQuery A).result (oracle x.1.1) x.1.2),x.2))

def productFamilyFreshCost (x : ProductFamilyHistory d N B Ω × Λ) : ℝ≥0∞ :=
  let a := productFamilyFreshArgs A oracle x
  (freshToProductQuery F).queryCount (oracle a.1) a.2

def productFamilyFreshOut (x : ProductFamilyHistory d N B Ω × Λ) : Euc d :=
  let a := productFamilyFreshArgs A oracle x
  (freshToProductQuery F).result (oracle a.1) a.2

variable (hOracle : Measurable (fun z : B × ProductPositiveQuery d => oracle z.1 z.2))
include hOracle

theorem productFamilyOffCost_measurable : Measurable (productFamilyOffCost A oracle) :=
  measurable_family_query_count (prepToProductQuery A) oracle hOracle

theorem productFamilyFreshArgs_measurable :
    Measurable (productFamilyFreshArgs (Λ:=Λ) A oracle) := by
  let g : ProductFamilyHistory d N B Ω → S :=
    fun x => (prepToProductQuery A).result (oracle x.1) x.2
  have hg : Measurable g := (prepToProductQuery A).measurable_result hOracle
  exact (measurable_fst.comp measurable_fst).prodMk
    ((((measurable_fst.comp measurable_snd).prodMk hg).comp measurable_fst).prodMk measurable_snd)

theorem productFamilyFreshCost_measurable : Measurable (productFamilyFreshCost A F oracle) := by
  let g := productFamilyFreshArgs (Λ:=Λ) A oracle
  have hg : Measurable g := productFamilyFreshArgs_measurable A oracle hOracle
  let f : B × ((PairData d N × S) × Λ) → ℝ≥0∞ :=
    fun x => (freshToProductQuery F).queryCount (oracle x.1) x.2
  have hf : Measurable f := measurable_family_query_count (freshToProductQuery F) oracle hOracle
  exact hf.comp hg

theorem productFamilyFreshOut_measurable : Measurable (productFamilyFreshOut A F oracle) := by
  let g := productFamilyFreshArgs (Λ:=Λ) A oracle
  have hg : Measurable g := productFamilyFreshArgs_measurable A oracle hOracle
  let f : B × ((PairData d N × S) × Λ) → Euc d :=
    fun x => (freshToProductQuery F).result (oracle x.1) x.2
  have hf : Measurable f := (freshToProductQuery F).measurable_result hOracle
  exact hf.comp hg

def productFamilyOutput (fresh : Measure Λ) [IsProbabilityMeasure fresh] :
    Kernel (ProductFamilyHistory d N B Ω) (Euc d) := by
  let f := productFamilyFreshOut A F oracle
  have hf : Measurable f := productFamilyFreshOut_measurable A F oracle hOracle
  refine ⟨fun x => fresh.map (fun l => f (x,l)),?_⟩
  apply Measure.measurable_of_measurable_coe
  intro T hT
  have he (x : ProductFamilyHistory d N B Ω) :
      fresh.map (fun l => f (x,l)) T=fresh (Prod.mk x ⁻¹' (f ⁻¹' T)) :=
    Measure.map_apply (hf.comp measurable_prodMk_left) hT
  simp_rw [he]
  exact measurable_measure_prodMk_left (hf hT)

instance productFamilyOutput_markov (fresh : Measure Λ) [IsProbabilityMeasure fresh] :
    IsMarkovKernel (productFamilyOutput A F oracle hOracle fresh) := by
  refine ⟨fun x => ?_⟩
  exact (Measure.isProbabilityMeasure_map_iff
    ((productFamilyFreshOut_measurable A F oracle hOracle).comp (measurable_prodMk_left (x:=x))).aemeasurable).2
    inferInstance

def productFamilyTV (prior : Kernel B (Euc d)) [IsMarkovKernel prior]
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (x : ProductFamilyHistory d N B Ω) : ℝ :=
  totalVariationDistance (productFamilyTarget prior x) (productFamilyOutput A F oracle hOracle fresh x)

theorem productFamilyTV_measurable (prior : Kernel B (Euc d)) [IsMarkovKernel prior]
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] :
    Measurable (productFamilyTV A F oracle hOracle prior fresh) :=
  measurable_conditional_TV_kernel (productFamilyTarget prior) (productFamilyOutput A F oracle hOracle fresh)

theorem productFamilyTV_integrable (prior : Kernel B (Euc d)) [IsMarkovKernel prior]
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (μ : Measure (ProductFamilyHistory d N B Ω))
    [IsFiniteMeasure μ] : Integrable (productFamilyTV A F oracle hOracle prior fresh) μ :=
  integrable_conditional_TV_kernel μ (productFamilyTarget prior) (productFamilyOutput A F oracle hOracle fresh)

end
end DiffusionLower.Revision20261203
