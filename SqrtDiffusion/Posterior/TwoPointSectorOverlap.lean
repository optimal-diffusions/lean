import SqrtDiffusion.Posterior.TwoPointPartition
import SqrtDiffusion.Probability.MeanHellinger

/-! # Square-root aggregate Hellinger control of finite common-density overlap

The Hellinger convention is the unhalved square used throughout the library.
All square-root factors are genuinely in L² of the common reference measure.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SqrtDiffusion.Posterior

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An integrable nonnegative density has a square root in L², even if the
reference measure is not finite. -/
theorem memLp_sqrt_of_integrable_density (ψ : Ω → ℝ) (hψmeas : Measurable ψ)
    (hψ : Integrable ψ μ) (hpos : ∀ x, 0 ≤ ψ x) :
    MemLp (fun x => Real.sqrt (ψ x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq hψmeas.sqrt.aestronglyMeasurable).2
  simpa only [Real.sq_sqrt (hpos _)] using hψ

/-- The common-density expression for Hellinger uses the actual supplied
nonnegative densities, rather than only their Radon–Nikodym representatives. -/
theorem squaredHellinger_eq_integral_positiveDensities [SigmaFinite μ]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ψ χ : Ω → ℝ) (hψmeas : Measurable ψ) (hχmeas : Measurable χ)
    (hψpos : ∀ x, 0 ≤ ψ x) (hχpos : ∀ x, 0 ≤ χ x)
    (hP : P = positiveDensityLaw μ ψ) (hQ : Q = positiveDensityLaw μ χ) :
    squaredHellinger P Q = ∫ x, (Real.sqrt (ψ x) - Real.sqrt (χ x)) ^ 2 ∂μ := by
  have hPac : P ≪ μ := by rw [hP]; exact withDensity_absolutelyContinuous μ _
  have hQac : Q ≪ μ := by rw [hQ]; exact withDensity_absolutelyContinuous μ _
  have hp : (fun x => (P.rnDeriv μ x).toReal) =ᵐ[μ] ψ := by
    rw [hP]
    filter_upwards [Measure.rnDeriv_withDensity μ hψmeas.ennreal_ofReal] with x hx
    rw [positiveDensityLaw, hx, ENNReal.toReal_ofReal (hψpos x)]
  have hq : (fun x => (Q.rnDeriv μ x).toReal) =ᵐ[μ] χ := by
    rw [hQ]
    filter_upwards [Measure.rnDeriv_withDensity μ hχmeas.ennreal_ofReal] with x hx
    rw [positiveDensityLaw, hx, ENNReal.toReal_ofReal (hχpos x)]
  rw [squaredHellinger_eq_integral P Q μ hPac hQac]
  apply integral_congr_ae
  filter_upwards [hp, hq] with x hpx hqx
  simp only [Probability.sqrtDensity, hpx, hqx]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [MeasurableSpace Ω] in
/-- The square of the gap to a finite minimum is bounded by the sum of
squared gaps to the members; no factor depending on the cardinality is lost. -/
theorem twoPointMinimum_sqrt_gap_sq_le_sum (ψ : ι → Ω → ℝ) (i : ι) (x : Ω) :
    (Real.sqrt (ψ i x) - Real.sqrt (twoPointMinimum ψ x)) ^ 2 ≤
      ∑ j, (Real.sqrt (ψ i x) - Real.sqrt (ψ j x)) ^ 2 := by
  classical
  rw [twoPointMinimum_apply]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => ψ j x)
  rw [hj]
  exact Finset.single_le_sum (f := fun k => (Real.sqrt (ψ i x) - Real.sqrt (ψ k x)) ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)

/-- Dimension-free overlap control by the sum of Hellinger squares against
one fixed reference law. Positivity derives sigma-finiteness of the common
reference; it is not imposed as an additional assumption. -/
theorem twoPoint_overlap_deficit_le_two_mul_sqrt_sum_squaredHellinger
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (ψ : ι → Ω → ℝ)
    (hψmeas : ∀ i, Measurable (ψ i)) (hψ : ∀ i, Integrable (ψ i) μ)
    (hpos : ∀ i x, 0 < ψ i x) (hmass : ∀ i, ∫ x, ψ i x ∂μ = 1)
    (hP : ∀ i, P i = positiveDensityLaw μ (ψ i)) (i : ι) :
    1 - ∫ x, twoPointMinimum ψ x ∂μ ≤
      2 * Real.sqrt (∑ j, squaredHellinger (P i) (P j)) := by
  let : SigmaFinite μ := sigmaFinite_of_positive_density (ψ i) (hψmeas i)
    (hψ i) (hpos i) (hmass i)
  have hmem (j : ι) : MemLp (fun x => Real.sqrt (ψ j x)) 2 μ :=
    memLp_sqrt_of_integrable_density (ψ j) (hψmeas j) (hψ j) (fun x => (hpos j x).le)
  have hig := integrable_twoPointMinimum ψ hψmeas hψ hpos
  have hmg : MemLp (fun x => Real.sqrt (twoPointMinimum ψ x)) 2 μ :=
    memLp_sqrt_of_integrable_density (twoPointMinimum ψ)
      (measurable_twoPointMinimum ψ hψmeas) hig (fun x => (twoPointMinimum_pos ψ hpos x).le)
  have ha : MemLp (fun x => Real.sqrt (ψ i x) - Real.sqrt (twoPointMinimum ψ x)) 2 μ :=
    (hmem i).sub hmg
  have hb : MemLp (fun x => Real.sqrt (ψ i x) + Real.sqrt (twoPointMinimum ψ x)) 2 μ :=
    (hmem i).add hmg
  have hhell (j : ι) : (∫ x, (Real.sqrt (ψ i x) - Real.sqrt (ψ j x)) ^ 2 ∂μ) =
      squaredHellinger (P i) (P j) :=
    (squaredHellinger_eq_integral_positiveDensities (P i) (P j) (ψ i) (ψ j)
      (hψmeas i) (hψmeas j) (fun x => (hpos i x).le) (fun x => (hpos j x).le)
      (hP i) (hP j)).symm
  have hgap : (∫ x, (Real.sqrt (ψ i x) - Real.sqrt (twoPointMinimum ψ x)) ^ 2 ∂μ) ≤
      ∑ j, squaredHellinger (P i) (P j) := by
    calc
      _ ≤ ∫ x, ∑ j, (Real.sqrt (ψ i x) - Real.sqrt (ψ j x)) ^ 2 ∂μ :=
        integral_mono ha.integrable_sq
          (integrable_finsetSum _ (fun j _ => ((hmem i).sub (hmem j)).integrable_sq))
          (fun x => twoPointMinimum_sqrt_gap_sq_le_sum ψ i x)
      _ = _ := by
        rw [integral_finsetSum Finset.univ
          (f := fun j x => (Real.sqrt (ψ i x) - Real.sqrt (ψ j x)) ^ 2)
          (fun j _ => ((hmem i).sub (hmem j)).integrable_sq)]
        simp_rw [hhell]
  have hplus : (∫ x, (Real.sqrt (ψ i x) + Real.sqrt (twoPointMinimum ψ x)) ^ 2 ∂μ) ≤ 4 := by
    calc
      _ ≤ ∫ x, 4 * ψ i x ∂μ := integral_mono hb.integrable_sq ((hψ i).const_mul 4) (fun x => by
        have hp := Real.sq_sqrt (hpos i x).le
        have hg := Real.sq_sqrt (twoPointMinimum_pos ψ hpos x).le
        have hmin := twoPointMinimum_le ψ i x
        nlinarith [sq_nonneg (Real.sqrt (ψ i x) - Real.sqrt (twoPointMinimum ψ x))])
      _ = 4 := by rw [integral_const_mul, hmass]; ring
  have hproduct : (∫ x, (Real.sqrt (ψ i x) - Real.sqrt (twoPointMinimum ψ x)) *
      (Real.sqrt (ψ i x) + Real.sqrt (twoPointMinimum ψ x)) ∂μ) =
      1 - ∫ x, twoPointMinimum ψ x ∂μ := by
    calc
      _ = ∫ x, ψ i x - twoPointMinimum ψ x ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        nlinarith only [Real.sq_sqrt (hpos i x).le,
          Real.sq_sqrt (twoPointMinimum_pos ψ hpos x).le]
      _ = _ := by rw [integral_sub (hψ i) hig, hmass]
  have hcs := Probability.integral_mul_sq_le_integral_sq_mul_integral_sq μ
    (fun x => Real.sqrt (ψ i x) - Real.sqrt (twoPointMinimum ψ x))
    (fun x => Real.sqrt (ψ i x) + Real.sqrt (twoPointMinimum ψ x)) ha hb
  rw [hproduct] at hcs
  have hmul := mul_le_mul_of_nonneg_left hplus
    (show 0 ≤ ∫ x, (Real.sqrt (ψ i x) - Real.sqrt (twoPointMinimum ψ x)) ^ 2 ∂μ from
      integral_nonneg (fun x => sq_nonneg _))
  have hsq : (1 - ∫ x, twoPointMinimum ψ x ∂μ) ^ 2 ≤
      4 * ∑ j, squaredHellinger (P i) (P j) := by nlinarith only [hcs, hmul, hgap]
  have hnonneg : 0 ≤ ∑ j, squaredHellinger (P i) (P j) :=
    Finset.sum_nonneg (fun j _ => squaredHellinger_nonneg (P i) (P j))
  nlinarith [Real.sq_sqrt hnonneg, Real.sqrt_nonneg (∑ j, squaredHellinger (P i) (P j))]

end SqrtDiffusion.Posterior
