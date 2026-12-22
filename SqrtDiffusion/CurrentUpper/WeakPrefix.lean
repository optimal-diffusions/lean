import SqrtDiffusion.CurrentUpper.ParametrixGuideDrift

/-! Restriction of an original filtered weak solution to any initial subpanel.
The original measure, driver, filtration information and equation are retained. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian

/-- Inclusion of actual prefix times into the original interval. -/
def weakPrefixTime {H u : ℝ} (hu : u∈Icc (0:ℝ) H) (t : Icc (0:ℝ) u) : Icc (0:ℝ) H :=
  ⟨t,t.property.1,t.property.2.trans hu.2⟩

theorem continuous_weakPrefixTime {H u : ℝ} (hu : u∈Icc (0:ℝ) H) : Continuous (weakPrefixTime hu) :=
  continuous_subtype_val.subtype_mk _

def weakPrefixFiltration {Ω : Type*} [MeasurableSpace Ω] {H u : ℝ}
    (hu : u∈Icc (0:ℝ) H) (F : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)) :
    Filtration (Icc (0:ℝ) u) (inferInstance : MeasurableSpace Ω) where
  seq t:=F (weakPrefixTime hu t)
  mono' _ _ h:=F.mono h
  le' _:=F.le _

/-- A prefix of the same filtered Brownian driver remains Brownian relative to
its full original past at the restricted times. -/
theorem filteredBrownian_weakPrefix {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {H u : ℝ} (hH : 0≤H) (hu : u∈Icc (0:ℝ) H)
    {F : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B : Ω → VectorPath 0 H ι} (hB : IsFilteredBrownianPath hH F Q B) :
    IsFilteredBrownianPath hu.1 (weakPrefixFiltration hu F) Q (fun omega => vectorPast hu.2 (B omega)) := by
  refine ⟨hB.probability,(measurable_vectorPast hu.2).comp hB.measurable,?_,?_,?_⟩
  · intro t
    exact hB.adapted (weakPrefixTime hu t)
  · exact hB.initial
  · intro t A hA
    let t':=weakPrefixTime hu t
    let R : VectorPath (t:ℝ) H ι → VectorPath (t:ℝ) u ι:=vectorPast hu.2
    have hR : Measurable R:=measurable_vectorPast hu.2
    have he : (fun omega => vectorFuture t.property.1 t.property.2 (vectorPast hu.2 (B omega)))=
        R ∘ (fun omega => vectorFuture t'.property.1 t'.property.2 (B omega)) := by
      funext omega
      ext v i
      rfl
    have hfuture:=hB.future t' A hA
    have hFut : Measurable (fun omega => vectorFuture t'.property.1 t'.property.2 (B omega)) :=
      (measurable_vectorFuture t'.property.1 t'.property.2).comp hB.measurable
    dsimp only [t',weakPrefixTime] at he hfuture hFut ⊢
    rw [he,← Measure.map_map hR hFut]
    have hpush := congrArg (fun M : Measure (VectorPath (t:ℝ) H ι) => M.map R) hfuture
    calc
      _=(Q A • vectorPathLaw (t.property.2.trans hu.2) ι).map R := hpush
      _=Q A • vectorPathLaw t.property.2 ι := by
        rw [Measure.map_smul _ hR.aemeasurable]
        congr 1
        exact vectorPathLaw_prefix hu.2 t.property.2

/-- Original arbitrary filtered weak solutions restrict without adding any
regularity or separate perturbation-integrability assumption. -/
theorem weakSolution_prefix {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {eta H u : ℝ} (hH : 0≤H) (hu : u∈Icc (0:ℝ) H) (x : EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {F : Filtration (Icc (0:ℝ) H) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 H ι}
    (hsol : IsWeakAdditiveSolution hH eta x f F Q B X) :
    IsWeakAdditiveSolution hu.1 eta x f (weakPrefixFiltration hu F) Q
      (fun omega => vectorPast hu.2 (B omega)) (fun omega => vectorPast hu.2 (X omega)) := by
  have he (w : VectorPath 0 H ι) (r : ℝ) (hr : r∈Icc (0:ℝ) u) :
      forcingExtension hu.1 (vectorPast hu.2 w) r=forcingExtension hH w r := by
    rw [forcingExtension_of_mem hu.1 _ hr,forcingExtension_of_mem hH _ ⟨hr.1,hr.2.trans hu.2⟩]
    rfl
  refine ⟨filteredBrownian_weakPrefix hH hu hsol.brownian,
    (measurable_vectorPast hu.2).comp hsol.measurable,?_,?_,?_⟩
  · intro t
    exact hsol.adapted (weakPrefixTime hu t)
  · filter_upwards [hsol.drift_integrable] with omega hi
    have hi' := hi.mono_set (by
      rw [uIcc_of_le hu.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl hu.2)
    apply hi'.congr
    intro r hr
    rw [uIoc_of_le hu.1] at hr
    dsimp only
    rw [he _ r ⟨hr.1.le,hr.2⟩]
  · filter_upwards [hsol.equation] with omega hx
    intro t
    have hI : (∫ r in (0:ℝ)..(t:ℝ),f r (forcingExtension hu.1 (vectorPast hu.2 (X omega)) r))=
        ∫ r in (0:ℝ)..(t:ℝ),f r (forcingExtension hH (X omega) r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le t.property.1] at hr
      dsimp only
      rw [he _ r ⟨hr.1,hr.2.trans t.property.2⟩]
    rw [hI]
    exact hx (weakPrefixTime hu t)

end SqrtDiffusion.CurrentUpper
