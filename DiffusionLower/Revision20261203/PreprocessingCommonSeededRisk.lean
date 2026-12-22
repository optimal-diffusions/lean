import DiffusionLower.Revision20261203.PreprocessingCommonData
import DiffusionLower.Revision20261203.PreprocessingCommonTrainingProduct

/-! Actual data and reused random seed coupling for the small-tolerance
common-score lower bound. The offline and fresh algorithms have the
same conditional output law if their observed data and offline seed
match. This theorem does not couple the final output marginal only. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace Ω] {N : ℕ}

theorem commonSeededTraining_expected_conditional_risk_incompatible
    (μ₀ μ₁ : Fin N → Measure X) [∀ i, IsProbabilityMeasure (μ₀ i)] [∀ i, IsProbabilityMeasure (μ₁ i)]
    {p q : ℝ} (hp : 0≤p) (hpq : p≤q) (hq : q≤1) (hSmall : (N:ℝ)*(q-p)≤1/2)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (u v : ((Fin N → X) × Ω) → ℝ)
    (hu0 : ∀ z, 0≤u z) (hv0 : ∀ z, 0≤v z)
    {α Δ : ℝ} (hα : 0≤α) (hsep : 4*α<Δ) (hmatch : ∀ D ω, Δ≤u (D,ω)+v (D,ω)) :
    let P := (Measure.pi (fun i => commonTrainingMixture (μ₀ i) (μ₁ i) p)).prod ν
    let Q := (Measure.pi (fun i => commonTrainingMixture (μ₀ i) (μ₁ i) q)).prod ν
    Integrable u P → Integrable v Q →
    (∫ z, u z ∂P)≤α → (∫ z, v z ∂Q)≤α → False := by
  intro P Q hu hv hU hV
  let D := Fin N → X
  let κ := commonDatasetCoupling μ₀ μ₁ p q
  let _ : IsProbabilityMeasure κ := commonDatasetCoupling_probability μ₀ μ₁ hp hpq hq
  let Z := (D × D) × Ω
  let F : Z → D × Ω := Prod.map Prod.fst id
  let G : Z → D × Ω := Prod.map Prod.snd id
  have hF : Measurable F := measurable_fst.prodMap measurable_id
  have hG : Measurable G := measurable_snd.prodMap measurable_id
  let C := κ.prod ν
  have hP : C.map F=P := by
    change (κ.prod ν).map (Prod.map Prod.fst id)=_
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,Measure.map_id,
      commonDatasetCoupling_fst μ₀ μ₁ hp hpq hq]
  have hQ : C.map G=Q := by
    change (κ.prod ν).map (Prod.map Prod.snd id)=_
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id,Measure.map_id,
      commonDatasetCoupling_snd μ₀ μ₁ hp hpq hq]
  let M : Set (D × D) := {z | z.1=z.2}
  let H : Set Z := M ×ˢ univ
  have hMeas : MeasurableSet M := by
    have he : M=⋂ i : Fin N, {z : D × D | z.1 i=z.2 i} := by
      ext z
      simp only [M,mem_ofPred_eq,mem_iInter]
      exact funext_iff
    rw [he]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd))
  have hH : MeasurableSet H := hMeas.prod MeasurableSet.univ
  have hM : 1/2≤C.real H := by
    unfold C H Measure.real
    rw [Measure.prod_prod,measure_univ,mul_one]
    exact commonDatasetCoupling_matching μ₀ μ₁ hp hpq hq hSmall
  have hu' : Integrable (u ∘ F) C := by
    have H : Integrable u (C.map F) := hP ▸ hu
    exact (integrable_map_measure H.aestronglyMeasurable hF.aemeasurable).1 H
  have hv' : Integrable (v ∘ G) C := by
    have H : Integrable v (C.map G) := hQ ▸ hv
    exact (integrable_map_measure H.aestronglyMeasurable hG.aemeasurable).1 H
  have HH : (∫ z : Z, H.indicator (fun _ => Δ) z ∂C)≤∫ z : Z, (u ∘ F) z+(v ∘ G) z ∂C := by
    apply integral_mono ((integrable_const Δ).indicator hH) (hu'.add hv')
    intro z
    by_cases hz : z∈H
    · have hZ : z.1.1=z.1.2 := hz.1
      rw [indicator_of_mem hz]
      change Δ≤u (z.1.1,z.2)+v (z.1.2,z.2)
      rw [hZ]
      exact hmatch _ _
    · rw [indicator_of_notMem hz]
      exact add_nonneg (hu0 _) (hv0 _)
  have hFU : (∫ z : Z, (u ∘ F) z ∂C)=(∫ z, u z ∂P) := by
    have h := (integral_map hF.aemeasurable (hP ▸ hu.aestronglyMeasurable)).symm
    rw [hP] at h
    exact h
  have hGV : (∫ z : Z, (v ∘ G) z ∂C)=(∫ z, v z ∂Q) := by
    have h := (integral_map hG.aemeasurable (hQ ▸ hv.aestronglyMeasurable)).symm
    rw [hQ] at h
    exact h
  rw [integral_indicator hH,integral_const,integral_add hu' hv',hFU,hGV,
    measureReal_restrict_apply_univ,smul_eq_mul] at HH
  have hΔ : 0≤Δ := by linarith only [hsep,hα]
  have hB := mul_le_mul_of_nonneg_right hM hΔ
  linarith only [HH,hB,hsep,hU,hV]

end
end DiffusionLower.Revision20261203
