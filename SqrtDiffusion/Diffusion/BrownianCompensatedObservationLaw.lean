import SqrtDiffusion.Diffusion.BrownianCompensatedGridAggregation

/-! Insert arbitrary finite observations into the actual finite grid and remove
only the almost-sure Brownian initial value, under both original and tilted laws. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N M : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- A deterministic sorted covering grid contains the carrier start and every
requested observation, even for an empty or unordered/repeated query family. -/
theorem exists_brownianObservationRefinement (hab : a≤b)
    (times : Fin (N+1) → Icc a b) (query : Fin M → Icc a b) :
    ∃ R : ℕ, ∃ fine : Fin (R+1) → Icc a b, ∃ index : Fin M → Fin (R+1),
      StrictMono fine ∧ Set.range times ⊆ Set.range fine ∧
      fine 0 = ⟨a,le_rfl,hab⟩ ∧ ∀ q, fine (index q) = query q := by
  classical
  let other : Fin (M+1) → Icc a b := Fin.cases ⟨a,le_rfl,hab⟩ query
  obtain ⟨R,fine,hfine,hrange⟩ := exists_brownianCommonRefinement times other
  have ha : (⟨a,le_rfl,hab⟩ : Icc a b) ∈ Set.range fine := by
    rw [hrange]
    exact Or.inr ⟨0,rfl⟩
  have hq : ∀ q, ∃ k, fine k = query q := by
    intro q
    change query q ∈ Set.range fine
    rw [hrange]
    exact Or.inr ⟨q.succ,rfl⟩
  refine ⟨R,fine,fun q => Classical.choose (hq q),hfine,?_,?_,fun q => Classical.choose_spec (hq q)⟩
  · rw [hrange]
    exact subset_union_left
  · apply le_antisymm
    · obtain ⟨k,hk⟩ := ha
      rw [← hk]
      exact hfine.monotone (Fin.zero_le k)
    · exact (fine 0).property.1

/-- Arbitrary finite deterministic observations, retaining the actual B(a)
baseline and the ORIGINAL finite field and terminal exponential. -/
theorem brownianPredictableExponential_compensated_observationLaw_baseline [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (query : Fin M → Icc a b) :
    Measure.map (fun ω q => brownianValue (query q) ω - brownianValue ⟨a,le_rfl,hab⟩ ω -
      lambda • (∫ t in Icc a (query q).val, brownianPredictableField times theta t ω))
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))) =
    Measure.map (fun ω q => brownianValue (query q) ω - brownianValue ⟨a,le_rfl,hab⟩ ω)
      (μ.prod (vectorPathLaw hab ι)) := by
  obtain ⟨R,fine,index,hfine,hcover,hfirst,hquery⟩ := exists_brownianObservationRefinement hab times query
  have h := brownianPredictableExponential_compensated_refined_nodeLaw hab μ times htimes theta htheta
    fine hfine.monotone hcover lambda index
  simpa only [hfirst,hquery] using h

/-- Canonical Brownian start is zero almost surely on the full labelled law,
not on every continuous-path representative. -/
theorem ae_brownianValue_initial_zero [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ] :
    (fun ω : Ω => brownianValue ⟨a,le_rfl,hab⟩ ω) =ᵐ[μ.prod (vectorPathLaw hab ι)] fun _ => 0 :=
  (measurePreserving_snd (μ := μ) (ν := vectorPathLaw hab ι)).quasiMeasurePreserving.ae
    (vectorPathLaw_initial hab)

/-- The actual finite compensated observations have the original Brownian
observation law. Initial-value removal transfers through absolute continuity. -/
theorem brownianPredictableExponential_compensated_observationLaw [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (query : Fin M → Icc a b) :
    Measure.map (fun ω q => brownianValue (query q) ω -
      lambda • (∫ t in Icc a (query q).val, brownianPredictableField times theta t ω))
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))) =
    Measure.map (fun ω q => brownianValue (query q) ω) (μ.prod (vectorPathLaw hab ι)) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let density := fun ω => ENNReal.ofReal (brownianPredictableExponential times theta lambda (Fin.last N) ω)
  have hP := ae_brownianValue_initial_zero (ι := ι) hab μ
  have hQ := (withDensity_absolutelyContinuous P density).ae_eq hP
  have h := brownianPredictableExponential_compensated_observationLaw_baseline hab μ times htimes theta htheta lambda query
  have hl : (fun ω q => brownianValue (query q) ω -
      lambda • (∫ t in Icc a (query q).val, brownianPredictableField times theta t ω)) =ᵐ[P.withDensity density]
      (fun ω q => brownianValue (query q) ω - brownianValue ⟨a,le_rfl,hab⟩ ω -
        lambda • (∫ t in Icc a (query q).val, brownianPredictableField times theta t ω)) := by
    filter_upwards [hQ] with ω hω
    funext q
    simp only [hω,sub_zero]
  have hr : (fun ω : Ω => fun q => brownianValue (query q) ω - brownianValue ⟨a,le_rfl,hab⟩ ω) =ᵐ[P]
      (fun ω q => brownianValue (query q) ω) := by
    filter_upwards [hP] with ω hω
    funext q
    simp only [hω,sub_zero]
  exact (Measure.map_congr hl).trans (h.trans (Measure.map_congr hr))

end SqrtDiffusion.Diffusion
