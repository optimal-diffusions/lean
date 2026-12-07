import SqrtDiffusion.Posterior.GaussianTiltQuotient
import SqrtDiffusion.Posterior.InterpolationBounds
import Mathlib.MeasureTheory.Order.Lattice

/-! # Actual positive common-reference densities and their finite overlap -/
noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The actual probability law associated with a real positive reference density. -/
def positiveDensityLaw (μ : Measure Ω) (ψ : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (ψ x))

theorem positiveDensityLaw_isProbability (ψ : Ω → ℝ) (hψ : Integrable ψ μ)
    (hpos : ∀ x, 0 ≤ ψ x) (hmass : ∫ x, ψ x ∂μ = 1) :
    IsProbabilityMeasure (positiveDensityLaw μ ψ) := by
  constructor
  unfold positiveDensityLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hψ (Filter.Eventually.of_forall hpos), hmass]
  norm_num

/-- Strictly positive probability density implies sigma-finiteness of its reference. -/
theorem sigmaFinite_of_positive_density (ψ : Ω → ℝ) (hψmeas : Measurable ψ)
    (hψ : Integrable ψ μ) (hpos : ∀ x, 0 < ψ x) (hmass : ∫ x, ψ x ∂μ = 1) : SigmaFinite μ := by
  let f := fun x => ENNReal.ofReal (ψ x)
  let ν := positiveDensityLaw μ ψ
  have : IsProbabilityMeasure ν := positiveDensityLaw_isProbability ψ hψ (fun x => (hpos x).le) hmass
  have hzero : ∀ x, f x ≠ 0 := fun x => ENNReal.ofReal_ne_zero_iff.2 (hpos x)
  have htop : ∀ x, f x ≠ ∞ := fun x => ENNReal.ofReal_ne_top
  have hrestore : ν.withDensity (fun x => (f x)⁻¹) = μ :=
    withDensity_inv_same hψmeas.ennreal_ofReal (Filter.Eventually.of_forall hzero)
      (Filter.Eventually.of_forall htop)
  have hs : SigmaFinite (ν.withDensity (fun x => (f x)⁻¹)) :=
    SigmaFinite.withDensity_of_ne_top' (fun x => by simpa using hzero x)
  rwa [hrestore] at hs

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Pointwise minimum of a nonempty finite family; no empty-family filler. -/
def twoPointMinimum (ψ : ι → Ω → ℝ) : Ω → ℝ :=
  Finset.univ.inf' Finset.univ_nonempty ψ

omit [MeasurableSpace Ω] in
theorem twoPointMinimum_apply (ψ : ι → Ω → ℝ) (x : Ω) :
    twoPointMinimum ψ x = Finset.univ.inf' Finset.univ_nonempty (fun i => ψ i x) := by
  exact Finset.inf'_apply _ _ _

theorem measurable_twoPointMinimum (ψ : ι → Ω → ℝ) (hψmeas : ∀ i, Measurable (ψ i)) :
    Measurable (twoPointMinimum ψ) :=
  Finset.inf'_induction Finset.univ_nonempty ψ (fun _ hf _ hg => hf.inf hg)
    (fun i _ => hψmeas i)

omit [MeasurableSpace Ω] in
theorem twoPointMinimum_le (ψ : ι → Ω → ℝ) (i : ι) (x : Ω) : twoPointMinimum ψ x ≤ ψ i x := by
  rw [twoPointMinimum_apply]
  exact Finset.inf'_le _ (Finset.mem_univ i)

omit [MeasurableSpace Ω] in
theorem twoPointMinimum_pos (ψ : ι → Ω → ℝ) (hpos : ∀ i x, 0 < ψ i x) (x : Ω) :
    0 < twoPointMinimum ψ x := by
  rw [twoPointMinimum_apply]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => ψ i x)
  rw [hi]
  exact hpos i x

theorem integrable_twoPointMinimum (ψ : ι → Ω → ℝ) (hψmeas : ∀ i, Measurable (ψ i))
    (hψ : ∀ i, Integrable (ψ i) μ) (hpos : ∀ i x, 0 < ψ i x) :
    Integrable (twoPointMinimum ψ) μ := by
  let i := Classical.choice (inferInstance : Nonempty ι)
  refine (hψ i).mono' (measurable_twoPointMinimum ψ hψmeas).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (twoPointMinimum_pos ψ hpos x).le]
  exact twoPointMinimum_le ψ i x

omit [MeasurableSpace Ω] in
theorem twoPointMinimum_gap_le_sum_positiveParts (ψ : ι → Ω → ℝ) (i : ι) (x : Ω) :
    ψ i x - twoPointMinimum ψ x ≤ ∑ j, max (ψ i x - ψ j x) 0 := by
  classical
  rw [twoPointMinimum_apply]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => ψ j x)
  rw [hj]
  exact (le_max_left (ψ i x - ψ j x) 0).trans
    (Finset.single_le_sum (f := fun k => max (ψ i x - ψ k x) 0)
      (fun k _ => le_max_right _ _) (Finset.mem_univ j))

theorem integral_twoPointMinimum_gap_le_sum_positiveParts (ψ : ι → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (i : ι) :
    ∫ x, ψ i x - twoPointMinimum ψ x ∂μ ≤ ∑ j, ∫ x, max (ψ i x - ψ j x) 0 ∂μ := by
  have hg := integrable_twoPointMinimum ψ hψmeas hψ hpos
  have hp (j : ι) : Integrable (fun x => max (ψ i x - ψ j x) 0) μ := by
    have h : Integrable (fun x => ψ i x - ψ j x) μ := (hψ i).sub (hψ j)
    exact h.pos_part
  calc
    _ ≤ ∫ x, ∑ j, max (ψ i x - ψ j x) 0 ∂μ :=
      integral_mono (hψ i |>.sub hg) (integrable_finsetSum _ (fun j _ => hp j))
        (fun x => twoPointMinimum_gap_le_sum_positiveParts ψ i x)
    _ = _ := integral_finsetSum _ (fun j _ => hp j)

end SqrtDiffusion.Posterior
