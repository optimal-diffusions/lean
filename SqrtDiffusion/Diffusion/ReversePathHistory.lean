import SqrtDiffusion.Diffusion.ReversePathKernel

/-! # Full unnormalized initial histories for the actual reverse path law -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hab : a ≤ b)
variable {H : Type*} [MeasurableSpace H]

def reverseHistoryRun (x : H → EuclideanSpace ℝ ι) (p : H × VectorPath a b ι) :
    H × VectorPath a b ι := (p.1,reverseSolutionPath prior hD hm heta hab (x p.1,p.2))

theorem measurable_reverseHistoryRun (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    Measurable (reverseHistoryRun prior hD hm heta hab x) := by
  apply measurable_fst.prodMk
  simpa only [Function.comp_def] using
    (measurable_reverseSolutionPath prior hD hm heta hab).comp
      ((hx.comp measurable_fst).prodMk measurable_snd)

def reverseHistoryLaw (μ : Measure H) (x : H → EuclideanSpace ℝ ι) :
    Measure (H × VectorPath a b ι) :=
  (μ.prod (vectorPathLaw hab ι)).map (reverseHistoryRun prior hD hm heta hab x)

theorem reverseHistoryLaw_eq_compProd (μ : Measure H) [IsFiniteMeasure μ]
    (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    reverseHistoryLaw prior hD hm heta hab μ x =
      μ ⊗ₘ (reversePathKernel prior hD hm heta hab).comap x hx := by
  ext A hA
  rw [reverseHistoryLaw,Measure.map_apply (measurable_reverseHistoryRun prior hD hm heta hab x hx) hA,
    Measure.prod_apply ((measurable_reverseHistoryRun prior hD hm heta hab x hx) hA),
    Measure.compProd_apply hA]
  apply lintegral_congr
  intro h
  rw [Kernel.comap_apply,reversePathKernel_apply]
  have hh : Measurable (fun w : VectorPath a b ι =>
      reverseSolutionPath prior hD hm heta hab (x h,w)) := by
    simpa only [Function.comp_def] using
      (measurable_reverseSolutionPath prior hD hm heta hab).comp measurable_prodMk_left
  rw [Measure.map_apply hh (hA.preimage measurable_prodMk_left)]
  rfl

theorem reverseHistoryLaw_fst (μ : Measure H) [IsFiniteMeasure μ]
    (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    (reverseHistoryLaw prior hD hm heta hab μ x).fst = μ := by
  rw [reverseHistoryLaw_eq_compProd prior hD hm heta hab μ x hx]
  exact Measure.fst_compProd _ _

theorem reverseHistoryLaw_mass (μ : Measure H) [IsFiniteMeasure μ]
    (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    reverseHistoryLaw prior hD hm heta hab μ x univ = μ univ := by
  rw [reverseHistoryLaw_eq_compProd prior hD hm heta hab μ x hx]
  exact Measure.compProd_apply_univ

theorem reverseHistoryLaw_initial (μ : Measure H) [IsFiniteMeasure μ]
    (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    (reverseHistoryLaw prior hD hm heta hab μ x).map
      (fun p => (p.1,p.2 ⟨a,le_rfl,hab⟩)) = μ.map (fun h => (h,x h)) := by
  have hp : Measurable (fun p : H × VectorPath a b ι => (p.1,p.2 ⟨a,le_rfl,hab⟩)) :=
    measurable_fst.prodMk ((ContinuousMap.measurable_eval _).comp measurable_snd)
  rw [reverseHistoryLaw,Measure.map_map hp (measurable_reverseHistoryRun prior hD hm heta hab x hx)]
  have he : (fun p : H × VectorPath a b ι => (p.1,x p.1)) =
      (fun h => (h,x h)) ∘ Prod.fst := rfl
  simp only [Function.comp_def,reverseHistoryRun,reverseSolutionPath_initial]
  have hm' : Measurable (fun h => (h,x h)) := by fun_prop
  rw [he,← Measure.map_map hm' measurable_fst]
  change ((μ.prod (vectorPathLaw hab ι)).fst).map (fun h => (h,x h)) = _
  simp only [Measure.fst_prod]

theorem lintegral_reverseHistoryLaw (μ : Measure H) [IsFiniteMeasure μ]
    (x : H → EuclideanSpace ℝ ι) (hx : Measurable x)
    (f : H × VectorPath a b ι → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p, f p ∂reverseHistoryLaw prior hD hm heta hab μ x =
      ∫⁻ h, ∫⁻ w, f (h,reverseSolutionPath prior hD hm heta hab (x h,w))
        ∂vectorPathLaw hab ι ∂μ := by
  rw [reverseHistoryLaw,lintegral_map hf (measurable_reverseHistoryRun prior hD hm heta hab x hx)]
  simpa only [Function.comp_def,reverseHistoryRun] using
    (lintegral_prod (f ∘ reverseHistoryRun prior hD hm heta hab x)
      (hf.comp (measurable_reverseHistoryRun prior hD hm heta hab x hx)).aemeasurable)

/-- The candidate satisfies the whole equation on one common product-measure full set. -/
theorem reverseHistoryLaw_eq_candidate (μ : Measure H) [IsFiniteMeasure μ]
    (x : H → EuclideanSpace ℝ ι) (z : H × VectorPath a b ι → VectorPath a b ι)
    (hz : ∀ᵐ p ∂μ.prod (vectorPathLaw hab ι),
      IsForcedReversePath prior eta hab (x p.1) (Real.sqrt (2*eta) • p.2) (z p)) :
    (μ.prod (vectorPathLaw hab ι)).map (fun p => (p.1,z p)) =
      reverseHistoryLaw prior hD hm heta hab μ x := by
  apply Measure.map_congr
  filter_upwards [hz] with p hp
  exact congrArg (Prod.mk p.1)
    (reverseSolutionPath_eq_of_isSolution prior hD hm heta hab (x p.1,p.2) hp).symm

end SqrtDiffusion.Diffusion
