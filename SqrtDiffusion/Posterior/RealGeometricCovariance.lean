import SqrtDiffusion.Posterior.InterpolationCovariance
import SqrtDiffusion.Posterior.SegmentTiltCovariance
import SqrtDiffusion.Posterior.TwoPointHellinger
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sharp real geometric-interpolation covariance

Equivalent probability laws with endpoint centered Frobenius covariance at most `L`
and unhalved Hellinger square at most `1/16` have covariance at most `2*L`
under their normalized real geometric interpolation. No positive lower bound on `L`
is imposed. All moments and normalization are proved from the endpoint hypotheses.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The geometric likelihood lies between the overlap and arithmetic mixture. -/
theorem exp_mul_between_min_and_mixture (θ x : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    min 1 (Real.exp x) ≤ Real.exp (θ * x) ∧
      Real.exp (θ * x) ≤ (1 - θ) + θ * Real.exp x := by
  constructor
  · by_cases hx : 0 ≤ x
    · exact (min_le_left _ _).trans (Real.one_le_exp (mul_nonneg hθ.1 hx))
    · exact (min_le_right _ _).trans (Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonpos_right hθ.2 (le_of_not_ge hx)))
  · have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
      (sub_nonneg.mpr hθ.2) hθ.1 (by ring : 1 - θ + θ = 1)
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] using h

/-- Real geometric interpolation has a genuine finite partition. -/
theorem integrable_exp_mul_reverse_llr (hμν : μ ≪ ν)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => Real.exp (θ * llr ν μ x)) μ := by
  apply ((integrable_const (1 - θ)).add ((integrable_exp_reverse_llr hμν).const_mul θ)).mono'
    (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (exp_mul_between_min_and_mixture θ (llr ν μ x) hθ).2

/-- Hellinger controls the partition from below by the two-law overlap. -/
theorem one_sub_sqrt_hellinger_le_geometric_partition (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    1 - Real.sqrt (squaredHellinger μ ν) ≤ ∫ x, Real.exp (θ * llr ν μ x) ∂μ := by
  have hi := integrable_exp_reverse_llr hμν
  have hm : Measurable (fun x => Real.exp (llr ν μ x)) := (measurable_llr _ _).exp
  have hgap := integral_density_positivePart_le_sqrt_squaredHellinger μ ν
    (fun _ => 1) (fun x => Real.exp (llr ν μ x)) measurable_const hm
    (integrable_const 1) hi (fun _ => by norm_num) (fun _ => (Real.exp_pos _).le)
    (by simp [positiveDensityLaw]) (positiveWeightMeasure_exp_reverse_llr_eq hμν hνμ).symm
  have hminInt : Integrable (fun x => min 1 (Real.exp (llr ν μ x))) μ :=
    (integrable_const (1 : ℝ)).inf hi
  have hgapInt : Integrable (fun x => max (1 - Real.exp (llr ν μ x)) 0) μ :=
    ((integrable_const (1 : ℝ)).sub hi).sup (integrable_const 0)
  have heq : (∫ x, min 1 (Real.exp (llr ν μ x)) ∂μ) =
      1 - ∫ x, max (1 - Real.exp (llr ν μ x)) 0 ∂μ := by
    calc
      _ = ∫ x, 1 - max (1 - Real.exp (llr ν μ x)) 0 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [min_def, max_def]
        split_ifs <;> linarith
      _ = _ := by
        rw [integral_sub (integrable_const 1) hgapInt]
        simp
  have hbound := integral_mono hminInt (integrable_exp_mul_reverse_llr hμν θ hθ)
    (fun x => (exp_mul_between_min_and_mixture θ (llr ν μ x) hθ).1)
  rw [heq] at hbound
  linarith

/-- At the audited Hellinger threshold the true partition is at least `3/4`. -/
theorem geometric_partition_ge_three_quarters (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hH : squaredHellinger μ ν ≤ 1 / 16) :
    (3 : ℝ) / 4 ≤ ∫ x, Real.exp (θ * llr ν μ x) ∂μ := by
  have hs : Real.sqrt (squaredHellinger μ ν) ≤ 1 / 4 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  have h := one_sub_sqrt_hellinger_le_geometric_partition hμν hνμ θ hθ
  linarith

/-- Exact positive normalized likelihood domination, with the audited constant. -/
theorem geometric_density_le_four_thirds_mixture (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hH : squaredHellinger μ ν ≤ 1 / 16)
    (x : Ω) :
    0 ≤ Real.exp (θ * llr ν μ x) / (∫ y, Real.exp (θ * llr ν μ y) ∂μ) ∧
    Real.exp (θ * llr ν μ x) / (∫ y, Real.exp (θ * llr ν μ y) ∂μ) ≤
      (4 / 3 : ℝ) * ((1 - θ) + θ * Real.exp (llr ν μ x)) := by
  have hZ := geometric_partition_ge_three_quarters hμν hνμ θ hθ hH
  have hZpos : 0 < ∫ y, Real.exp (θ * llr ν μ y) ∂μ := by linarith
  constructor
  · positivity
  · apply (div_le_iff₀ hZpos).2
    have hmix := (exp_mul_between_min_and_mixture θ (llr ν μ x) hθ).2
    have hmixnonneg : 0 ≤ (1 - θ) + θ * Real.exp (llr ν μ x) :=
      (Real.exp_pos _).le.trans hmix
    nlinarith [mul_le_mul_of_nonneg_right hZ hmixnonneg]

variable {ι : Type*} [Fintype ι]

/-- The actual real geometric interpolation has centered Frobenius covariance `≤2L`.
The signal's intermediate moments are derived, never assumed. The endpoint scale may be zero. -/
theorem sqrt_covariance_geometric_interpolation_le_two
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ)
    (Y : Ω → EuclideanSpace ℝ ι) (hYm : Measurable Y)
    (hYμ : MemLp Y 2 μ) (hYν : MemLp Y 2 ν)
    {L : ℝ} (hL : 0 ≤ L)
    (hcovμ : Real.sqrt (frobeniusSq (realCenteredSecondMoment μ Y)) ≤ L)
    (hcovν : Real.sqrt (frobeniusSq (realCenteredSecondMoment ν Y)) ≤ L)
    (hH : squaredHellinger μ ν ≤ 1 / 16)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (frobeniusSq (realCenteredSecondMoment
      (μ.tilted (fun x => θ * llr ν μ x)) Y)) ≤ 2 * L := by
  let m₀ := realCoordinateMean μ Y
  let U : Ω → EuclideanSpace ℝ ι := fun x => Y x - m₀
  let w : Ω → ℝ := fun x => Real.exp (llr ν μ x)
  let d : Ω → ℝ := fun x => Real.exp (θ * llr ν μ x) /
    (∫ y, Real.exp (θ * llr ν μ y) ∂μ)
  let s : Ω → ℝ := fun x => (4 / 3 : ℝ) * ((1 - θ) + θ * w x)
  let ρ := positiveWeightMeasure μ d
  have hρeq : ρ = μ.tilted (fun x => θ * llr ν μ x) := rfl
  let : IsProbabilityMeasure ρ := by
    rw [hρeq]
    exact isProbabilityMeasure_tilted (integrable_exp_mul_reverse_llr hμν θ hθ)
  have hwm : Measurable w := (measurable_llr _ _).exp
  have hdm : Measurable d := by dsimp [d]; fun_prop
  have hUm : Measurable U := hYm.sub measurable_const
  have hUc (i : ι) : Measurable (fun x => U x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUm
  have hUμ : MemLp U 2 μ := hYμ.sub (memLp_const _)
  have hUν : MemLp U 2 ν := hYν.sub (memLp_const _)
  have hμfirst (i : ι) : Integrable (fun x => Y x i) μ :=
    (memLp_real_coordinate Y hYμ i).integrable (by norm_num)
  have hνfirst (i : ι) : Integrable (fun x => Y x i) ν :=
    (memLp_real_coordinate Y hYν i).integrable (by norm_num)
  have hUsecondμ := integrable_real_coordinate_products U hUμ
  have hUsecondν := integrable_real_coordinate_products U hUν
  have hwsecond (i j : ι) : Integrable (fun x => w x * (U x i * U x j)) μ :=
    (integrable_exp_reverse_llr_smul_iff _ hμν hνμ).2 (hUsecondν i j)
  have hssecond (i j : ι) : Integrable (fun x => s x * (U x i * U x j)) μ := by
    have hi := (((hUsecondμ i j).const_mul (1 - θ)).add
      ((hwsecond i j).const_mul θ)).const_mul (4 / 3 : ℝ)
    convert hi using 1
    ext x
    dsimp [s]
    ring
  have hds : ∀ᵐ x ∂μ, 0 ≤ d x ∧ d x ≤ s x :=
    Filter.Eventually.of_forall (geometric_density_le_four_thirds_mixture hμν hνμ θ hθ hH)
  have hdsecond := integrable_weighted_coordinate_product_of_le d s U hdm hUc hds hssecond
  have hρsecond (i j : ι) : Integrable (fun x => U x i * U x j) ρ :=
    integrable_positiveWeightMeasure_of_weighted d _ hdm (hds.mono fun _ hx => hx.1)
      (hdsecond i j)
  have hρfirst := integrable_coordinate_of_second U hUc hρsecond
  have hρYfirst (i : ι) : Integrable (fun x => Y x i) ρ := by
    have hi := (hρfirst i).add (integrable_const (m₀ i))
    exact hi.congr (Filter.Eventually.of_forall fun x => by dsimp [U]; simp)
  have hcenter : realCenteredSecondMoment ρ U = realCenteredSecondMoment ρ Y :=
    realCenteredSecondMoment_sub_const Y m₀ hρYfirst
  have hcenternorm := sqrt_realCenteredSecondMoment_le_secondMoment U hρfirst hρsecond
  rw [hcenter] at hcenternorm
  have hmono := sqrt_frobeniusSq_realWeightedSecondMoment_mono d s U hdsecond hssecond hds
  rw [realWeightedSecondMoment_eq_secondMomentMatrix d U hdm
    (hds.mono fun _ hx => hx.1)] at hmono
  have hwM : realWeightedSecondMoment μ w U = secondMomentMatrix (μ := ν) U := by
    rw [realWeightedSecondMoment_eq_secondMomentMatrix w U hwm
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le),
      show positiveWeightMeasure μ w = ν from positiveWeightMeasure_exp_reverse_llr_eq hμν hνμ]
  have hsM : realWeightedSecondMoment μ s U = fun i j => (4 / 3 : ℝ) *
      ((1 - θ) * secondMomentMatrix (μ := μ) U i j +
        θ * secondMomentMatrix (μ := ν) U i j) := by
    ext i j
    have heq (x : Ω) : s x * (U x i * U x j) = (4 / 3 : ℝ) *
      ((1 - θ) * (U x i * U x j) + θ * (w x * (U x i * U x j))) := by
      dsimp [s]; ring
    simp only [realWeightedSecondMoment, heq, integral_const_mul]
    rw [integral_add ((hUsecondμ i j).const_mul _) ((hwsecond i j).const_mul _),
      integral_const_mul, integral_const_mul]
    have hwMij := congrFun (congrFun hwM i) j
    exact congrArg (fun v => (4 / 3 : ℝ) * ((1 - θ) * secondMomentMatrix (μ := μ) U i j + θ * v)) hwMij
  have hrawμ : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L := hcovμ
  have hrawν : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := ν) U)) ≤ (3 / 2 : ℝ) * L := by
    have hfirstU (i : ι) : Integrable (fun x => U x i) ν :=
      (memLp_real_coordinate U hUν i).integrable (by norm_num)
    have hraw := sqrt_secondMoment_le_centered_add_mean_sq U hfirstU hUsecondν
    rw [show U = fun x => Y x - m₀ from rfl,
      realCenteredSecondMoment_sub_const Y m₀ hνfirst,
      realCoordinateMean_sub_const Y m₀ hνfirst,
      realCoordinateMean_eq_integral Y (hYν.integrable (by norm_num))] at hraw
    have hm₀ : m₀ = ∫ x, Y x ∂μ :=
      realCoordinateMean_eq_integral Y (hYμ.integrable (by norm_num))
    rw [hm₀] at hraw
    have hshift := norm_mean_sub_sq_le_hellinger_frobenius Y hYμ hYν hL hcovμ hcovν
      (hH.trans (by norm_num))
    have hbudget := mul_le_mul_of_nonneg_right hH hL
    change Real.sqrt (frobeniusSq (secondMomentMatrix (μ := ν) (fun x => Y x - m₀))) ≤ _
    rw [hm₀]
    nlinarith
  have hsbound : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ s U)) ≤ 2 * L := by
    rw [hsM, sqrt_frobeniusSq_const_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    have hadd := sqrt_frobeniusSq_add_le
      (fun i j => (1 - θ) * secondMomentMatrix (μ := μ) U i j)
      (fun i j => θ * secondMomentMatrix (μ := ν) U i j)
    rw [sqrt_frobeniusSq_const_mul, sqrt_frobeniusSq_const_mul,
      abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1] at hadd
    have ha := mul_le_mul_of_nonneg_left hrawμ (sub_nonneg.mpr hθ.2)
    have hb := mul_le_mul_of_nonneg_left hrawν hθ.1
    have hθL := mul_le_mul_of_nonneg_right hθ.2 hL
    nlinarith
  rw [← hρeq]
  exact hcenternorm.trans (hmono.trans hsbound)

end SqrtDiffusion.Posterior
