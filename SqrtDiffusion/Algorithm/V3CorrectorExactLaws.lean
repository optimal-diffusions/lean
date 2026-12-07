import SqrtDiffusion.Algorithm.V3CorrectorExactPath
import SqrtDiffusion.Probability.TotalVariation

/-!
# Laws of the clipped and of the exact corrector in physical coordinates

The map `ω ↦ (label, physical state path)` does not depend on the clipping radius.  Under the exact clipped
tilt `Q*_R` the law of `(label, physical noise)` is the product `μ ⊗ Wiener` (`physicalNoisePath_joint_label_law`),
and on the event that the clipping stays inactive the physical state is the exact reverse diffusion driven by the
physical noise (`isForcedReversePath_physicalState`).  Hence the total variation distance between the law of
`(label, physical state)` under `Q*_R` and the law of `(label, exact reverse diffusion)` is at most the
probability that the exit function `exitFunction` exceeds `R`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable {H : Type v} [MeasurableSpace H]
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)

/-- The physical coordinate map `ω ↦ (label, physical state path)`: independent of the clipping radius. -/
def physicalCoordinates (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    H × VectorPath 0 h ι :=
  (ω.1, physicalStatePath hJ s h eta z m stored heta hh ω)

include hz hm hp in
theorem measurable_physicalCoordinates :
    Measurable (physicalCoordinates hJ s h eta z m stored heta hh) :=
  measurable_fst.prodMk (measurable_physicalStatePath hJ s h eta z m stored heta hh hz hm hp)

variable (hscore : Measurable (Function.uncurry (exactVarianceScore prior)))

/-- The law of `(label, physical state path)` under the exact clipped corrector tilt `Q*_R`. -/
def clippedPhysicalLaw (μ : Measure H) [IsProbabilityMeasure μ] : Measure (H × VectorPath 0 h ι) :=
  (auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp hscore μ).map
    (physicalCoordinates hJ s h eta z m stored heta hh)

instance isProbabilityMeasure_clippedPhysicalLaw (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (clippedPhysicalLaw hJ s h eta R z m stored prior heta hh hR hz hm hp hscore μ) := by
  have := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior)
    heta hh hR hz hm hp hscore μ
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_physicalCoordinates hJ s h eta z m stored heta hh hz hm hp).aemeasurable).mpr inferInstance

/-- The law of `(label, exact reverse diffusion path)` in the elapsed time `τ`, started at `z(label)`,
for labels `~ μ` and independent Brownian noise. -/
def exactPhysicalLaw (hab : s ≤ s + h) (μ : Measure H) [IsProbabilityMeasure μ] :
    Measure (H × VectorPath 0 h ι) :=
  (μ.prod (vectorPathLaw hh ι)).map
    (fun p => (p.1, exactPhysicalPath s h eta prior hD hmom heta hab (z p.1) p.2))

theorem measurable_exactPhysicalPath_comp {α : Type*} [MeasurableSpace α] (hab : s ≤ s + h)
    {f : α → EuclideanSpace ℝ ι} {g : α → VectorPath 0 h ι} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => exactPhysicalPath s h eta prior hD hmom heta hab (f a) (g a)) :=
  (measurable_unshiftPath s h).comp
    ((measurable_reverseSolutionPath prior hD hmom heta.le hab).comp
      (hf.prodMk ((measurable_shiftPath s h).comp hg)))

include hz in
theorem measurable_exactPhysicalCoordinates (hab : s ≤ s + h) :
    Measurable (fun p : H × VectorPath 0 h ι =>
      (p.1, exactPhysicalPath s h eta prior hD hmom heta hab (z p.1) p.2)) :=
  Measurable.prodMk measurable_fst
    (measurable_exactPhysicalPath_comp s h eta prior hD hmom heta hab (hz.comp measurable_fst) measurable_snd)

instance instIsProbabilityMeasureExactPhysicalLaw (hab : s ≤ s + h) (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ) := by
  unfold exactPhysicalLaw
  infer_instance

include hz in
theorem isProbabilityMeasure_exactPhysicalLaw (hab : s ≤ s + h) (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_exactPhysicalCoordinates s h eta z prior hD hmom heta hz hab).aemeasurable).mpr inferInstance

/-- The exit function: the exact clipped dynamics coincide with the exact reverse diffusion on the
event that it does not exceed the clipping radius. -/
def exitFunction (AM rho : ℝ) (p : H × VectorPath 0 h ι) : ℝ :=
  clipThreshold h eta AM rho (‖z p.1‖ + Real.sqrt (2 * eta) * ‖p.2‖)

include hz in
theorem measurable_exitFunction (AM rho : ℝ) :
    Measurable (exitFunction h eta z AM rho) := by
  unfold exitFunction clipThreshold growthBound
  have h1 : Measurable (fun p : H × VectorPath 0 h ι => ‖z p.1‖ + Real.sqrt (2 * eta) * ‖p.2‖) :=
    ((hz.comp measurable_fst).norm).add
      (measurable_const.mul (continuous_norm.measurable.comp measurable_snd))
  fun_prop


omit [MeasurableSpace H] in
theorem abs_measureReal_sub_le_of_subset {α : Type*} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
    {S T U : Set α} (_hS : MeasurableSet S) (_hT : MeasurableSet T) (_hU : MeasurableSet U)
    (h1 : S ⊆ T ∪ U) (h2 : T ⊆ S ∪ U) : |Q.real S - Q.real T| ≤ Q.real U := by
  have a1 : Q.real S ≤ Q.real T + Q.real U :=
    (measureReal_mono h1).trans (measureReal_union_le _ _)
  have a2 : Q.real T ≤ Q.real S + Q.real U :=
    (measureReal_mono h2).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

include hD hmom hz hm hp hscore in
/-- **Total variation distance between the exact clipped corrector and the exact reverse diffusion**, in
physical coordinates: at most the probability that the exit function exceeds the clipping radius. -/
theorem totalVariation_clipped_exact_le (hab : s ≤ s + h) (AM : ℝ)
    (hAM : ∀ ℓ, ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + τ)‖ ≤ AM)
    (μ : Measure H) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ)] :
    SqrtDiffusion.totalVariationDistance
      (clippedPhysicalLaw hJ s h eta R z m stored prior heta hh hR hz hm hp hscore μ)
      (exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ) ≤
    (μ.prod (vectorPathLaw hh ι)).real
      {p | R < exitFunction h eta z AM (signalGrowthRadius (s + h) D) p} := by
  set Q := auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp hscore μ
    with hQ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored
    (exactVarianceScore prior) heta hh hR hz hm hp hscore μ
  set B := physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp hscore
    with hB
  set G : (H × VectorPath 0 (correctorClock eta h) ι) → H × VectorPath 0 h ι := fun ω => (ω.1, B ω) with hG
  set Φ : H × VectorPath 0 h ι → H × VectorPath 0 h ι := fun p =>
    (p.1, exactPhysicalPath s h eta prior hD hmom heta hab (z p.1) p.2) with hΦ
  set Ψ := physicalCoordinates hJ s h eta z m stored heta hh with hΨ
  have hBm : Measurable B := measurable_physicalNoisePath hJ s h eta R z m stored (exactVarianceScore prior)
    heta hh hR hz hm hp hscore
  have hGm : Measurable G := measurable_fst.prodMk hBm
  have hΦm : Measurable Φ := measurable_exactPhysicalCoordinates s h eta z prior hD hmom heta hz hab
  have hΨm : Measurable Ψ := measurable_physicalCoordinates hJ s h eta z m stored heta hh hz hm hp
  have hlaw : Q.map G = μ.prod (vectorPathLaw hh ι) :=
    physicalNoisePath_joint_label_law hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp
      hscore μ
  have hex : Q.map (Φ ∘ G) = exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ := by
    rw [← Measure.map_map hΦm hGm, hlaw]; rfl
  let bad : Set (H × VectorPath 0 h ι) := {p | R < exitFunction h eta z AM (signalGrowthRadius (s + h) D) p}
  let zero : Set (H × VectorPath 0 h ι) := {p | p.2 ⟨0, le_rfl, hh⟩ ≠ 0}
  have hbadm : MeasurableSet bad :=
    measurableSet_lt measurable_const (measurable_exitFunction h eta z hz _ _)
  have hzerom : MeasurableSet zero :=
    (measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp measurable_snd) measurable_const).compl
  have hzero0 : (μ.prod (vectorPathLaw hh ι)).real zero = 0 := by
    have : ∀ᵐ p ∂(μ.prod (vectorPathLaw hh ι)), p.2 ⟨0, le_rfl, hh⟩ = 0 :=
      Measure.quasiMeasurePreserving_snd.ae (vectorPathLaw_initial (ι := ι) hh)
    simp only [measureReal_def, ENNReal.toReal_eq_zero_iff]
    left
    exact ae_iff.mp this
  -- pointwise identification on the good event
  have hident : ∀ ω, G ω ∉ bad ∪ zero → Ψ ω = Φ (G ω) := by
    intro ω hω
    have hω' := not_or.mp hω
    have hb : ¬ R < exitFunction h eta z AM (signalGrowthRadius (s + h) D) (G ω) := hω'.1
    have hz0 : B ω ⟨0, le_rfl, hh⟩ = 0 := not_not.mp hω'.2
    have hAMω := hAM ω.1
    have hnorm := fun u (hu : u ∈ Icc 0 h) => norm_physicalState_le hJ s h eta z m stored prior hD hmom R
      hz hm hp hscore ω AM hAMω heta hh hR ⟨u, hu⟩
    have hclip : ∀ u (hu : u ∈ Icc 0 h), ‖(1 + eta) • (Channel.posteriorMean prior (s + u)
        (physicalState hJ s h eta z m stored heta hh ω ⟨u, hu⟩) -
          correctorGuidingMean hJ s h eta (z ω.1) (m ω.1) (stored ω.1) (s + u))‖ ≤ R := by
      intro u hu
      refine (norm_remaining_exact_le s h eta prior hD hmom heta _ hu.2 _).trans ?_
      have h1 := hnorm u hu
      have h2 := hAMω u hu
      refine le_trans ?_ (not_lt.mp hb)
      unfold exitFunction clipThreshold
      have hη : 0 ≤ 1 + eta := by linarith
      exact mul_le_mul_of_nonneg_left (by simp only [hG]; linarith) hη
    have hsol := isForcedReversePath_physicalState hJ s h eta z m stored prior R heta hh hR hab hz hm hp hscore
      ω hz0 hclip
    have := reverseSolutionPath_eq_of_isSolution prior hD hmom heta.le hab
      (p := (z ω.1, shiftPath s h (B ω))) hsol
    simp only [hΨ, hΦ, hG, physicalCoordinates, exactPhysicalPath]
    refine Prod.ext rfl ?_
    simp only
    rw [this, unshiftPath_shiftPath]
  -- the two laws
  have final : ∀ (P' : Measure (H × VectorPath 0 h ι)) [IsProbabilityMeasure P'], P' = Q.map (Φ ∘ G) →
      SqrtDiffusion.totalVariationDistance
        (clippedPhysicalLaw hJ s h eta R z m stored prior heta hh hR hz hm hp hscore μ) P' ≤
      (μ.prod (vectorPathLaw hh ι)).real
        {p | R < exitFunction h eta z AM (signalGrowthRadius (s + h) D) p} := by
    intro P' _ hP'
    subst hP'
    refine SqrtDiffusion.totalVariationDistance_le_of_forall _ _ _ (fun A hA => ?_)
    have e1 : (clippedPhysicalLaw hJ s h eta R z m stored prior heta hh hR hz hm hp hscore μ).real A = Q.real (Ψ ⁻¹' A) := by
      show (Q.map Ψ).real A = _
      simp only [measureReal_def, Measure.map_apply hΨm hA]
    have e2 : (Q.map (Φ ∘ G)).real A = Q.real ((Φ ∘ G) ⁻¹' A) := by
      simp only [measureReal_def, Measure.map_apply (hΦm.comp hGm) hA]
    rw [e1, e2]
    have hU : MeasurableSet (G ⁻¹' (bad ∪ zero)) := hGm (hbadm.union hzerom)
    have key := abs_measureReal_sub_le_of_subset Q (S := Ψ ⁻¹' A) (T := (Φ ∘ G) ⁻¹' A)
      (U := G ⁻¹' (bad ∪ zero)) (hΨm hA) ((hΦm.comp hGm) hA) hU
      (fun ω hω => by
        by_cases hg : G ω ∈ bad ∪ zero
        · exact Or.inr hg
        · left; show Φ (G ω) ∈ A; rw [← hident ω hg]; exact hω)
      (fun ω hω => by
        by_cases hg : G ω ∈ bad ∪ zero
        · exact Or.inr hg
        · left; show Ψ ω ∈ A; rw [hident ω hg]; exact hω)
    refine key.trans ?_
    have e3 : Q.real (G ⁻¹' (bad ∪ zero)) = (μ.prod (vectorPathLaw hh ι)).real (bad ∪ zero) := by
      rw [← hlaw]
      simp only [measureReal_def, Measure.map_apply hGm (hbadm.union hzerom)]
    rw [e3]
    calc _ ≤ (μ.prod (vectorPathLaw hh ι)).real bad + (μ.prod (vectorPathLaw hh ι)).real zero :=
          measureReal_union_le _ _
      _ = _ := by rw [hzero0, add_zero]

  exact final _ hex.symm

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
