import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Normalized complex tilts

Reusable measure-theoretic identities for a complex weight and its partition
integral. These weights are not probability measures. In particular, this file
does not assume or assert analytic dependence on any parameter.
-/

noncomputable section

open MeasureTheory

namespace SqrtDiffusion.Posterior

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- The partition integral of a complex weight. -/
def partition (w : α → ℂ) : ℂ := ∫ x, w x ∂μ

/-- A complex weight divided by its partition integral. -/
def normalizedDensity (w : α → ℂ) (x : α) : ℂ := w x / partition μ w

variable {μ} {w : α → ℂ}

/-- A nonzero partition also rules out Mathlib's zero default for a
nonintegrable Bochner integral. -/
theorem integrable_of_partition_ne_zero (hZ : partition μ w ≠ 0) : Integrable w μ :=
  Integrable.of_integral_ne_zero hZ

/-- Normalization preserves integrability, including when the partition vanishes. -/
theorem integrable_normalizedDensity (hw : Integrable w μ) :
    Integrable (normalizedDensity μ w) μ :=
  hw.div_const _

theorem memLp_normalizedDensity {p : ENNReal} (hw : MemLp w p μ) :
    MemLp (normalizedDensity μ w) p μ := by
  unfold normalizedDensity
  simpa only [div_eq_mul_inv] using hw.mul_const (partition μ w)⁻¹

/-- A nonzero partition gives a complex density whose integral is one. -/
theorem integral_normalizedDensity (hZ : partition μ w ≠ 0) :
    (∫ x, normalizedDensity μ w x ∂μ) = 1 := by
  simp only [normalizedDensity, integral_div]
  exact div_self hZ

theorem normalizedDensity_sub_one (hZ : partition μ w ≠ 0) (x : α) :
    normalizedDensity μ w x - 1 = (w x - partition μ w) / partition μ w :=
  div_sub_one hZ

/-- Pointwise likelihood perturbation before inserting a lower partition bound. -/
theorem norm_normalizedDensity_sub_one_le (hZ : partition μ w ≠ 0) (x : α) :
    ‖normalizedDensity μ w x - 1‖ ≤
      (‖w x - 1‖ + ‖partition μ w - 1‖) / ‖partition μ w‖ := by
  rw [normalizedDensity_sub_one hZ, norm_div]
  have hn := norm_sub_le_norm_sub_add_norm_sub (w x) 1 (partition μ w)
  rw [norm_sub_rev (1 : ℂ) (partition μ w)] at hn
  exact div_le_div_of_nonneg_right hn (norm_nonneg _)

section Probability

variable [IsProbabilityMeasure μ]

@[simp] theorem partition_one : partition μ (fun _ => 1) = 1 := by
  simp [partition]

/-- Integrability of a perturbation of one supplies integrability of the weight. -/
theorem integrable_of_integrable_sub_one
    (hw : Integrable (fun x => w x - 1) μ) : Integrable w μ := by
  convert hw.add (integrable_const (1 : ℂ)) using 1
  ext x
  simp

/-- L² control of a perturbation supplies L² control of the full weight. -/
theorem memLp_of_memLp_sub_one (hw : MemLp (fun x => w x - 1) 2 μ) :
    MemLp w 2 μ := by
  convert hw.add (memLp_const (1 : ℂ)) using 1
  ext x
  simp

theorem integrable_of_memLp_sub_one (hw : MemLp (fun x => w x - 1) 2 μ) :
    Integrable w μ :=
  (memLp_of_memLp_sub_one hw).integrable (by norm_num)

/-- The partition perturbation is the integral of the weight perturbation. -/
theorem partition_sub_one (hw : Integrable w μ) :
    partition μ w - 1 = ∫ x, (w x - 1) ∂μ := by
  rw [integral_sub hw (integrable_const (1 : ℂ))]
  simp [partition]

/-- The triangle inequality used to exclude cancellation of a complex partition. -/
theorem norm_partition_sub_one_le (hw : Integrable w μ) :
    ‖partition μ w - 1‖ ≤ ∫ x, ‖w x - 1‖ ∂μ := by
  rw [partition_sub_one hw]
  exact norm_integral_le_integral_norm _

/-- Quantitative lower bound from an integrated perturbation bound. -/
theorem one_sub_le_norm_partition (hw : Integrable w μ) {δ : ℝ}
    (hδ : (∫ x, ‖w x - 1‖ ∂μ) ≤ δ) :
    1 - δ ≤ ‖partition μ w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (partition μ w)
  rw [norm_sub_rev, norm_one] at h
  have hp := (norm_partition_sub_one_le hw).trans hδ
  linarith

theorem half_le_norm_partition (hw : Integrable w μ)
    (hδ : (∫ x, ‖w x - 1‖ ∂μ) ≤ (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ ‖partition μ w‖ := by
  have h := one_sub_le_norm_partition hw hδ
  linarith

theorem partition_ne_zero_of_perturbation (hw : Integrable w μ)
    (hδ : (∫ x, ‖w x - 1‖ ∂μ) ≤ (1 / 2 : ℝ)) :
    partition μ w ≠ 0 := by
  intro hZ
  have h := half_le_norm_partition hw hδ
  rw [hZ, norm_zero] at h
  norm_num at h

theorem norm_inv_partition_le_two (hw : Integrable w μ)
    (hδ : (∫ x, ‖w x - 1‖ ∂μ) ≤ (1 / 2 : ℝ)) :
    ‖(partition μ w)⁻¹‖ ≤ 2 := by
  rw [norm_inv]
  have h := half_le_norm_partition hw hδ
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) h
  simpa using hi

/-- Near one, normalization amplifies the pointwise perturbation by at most two,
plus the integrated perturbation. -/
theorem norm_normalizedDensity_sub_one_le_two (hw : Integrable w μ)
    (hδ : (∫ x, ‖w x - 1‖ ∂μ) ≤ (1 / 2 : ℝ)) (x : α) :
    ‖normalizedDensity μ w x - 1‖ ≤
      2 * (‖w x - 1‖ + ∫ y, ‖w y - 1‖ ∂μ) := by
  have hZ := partition_ne_zero_of_perturbation hw hδ
  have hi := norm_inv_partition_le_two hw hδ
  rw [norm_inv] at hi
  calc
    ‖normalizedDensity μ w x - 1‖ ≤
        (‖w x - 1‖ + ‖partition μ w - 1‖) / ‖partition μ w‖ :=
      norm_normalizedDensity_sub_one_le hZ x
    _ ≤ (‖w x - 1‖ + ∫ y, ‖w y - 1‖ ∂μ) / ‖partition μ w‖ :=
      div_le_div_of_nonneg_right (add_le_add_right (norm_partition_sub_one_le hw) _)
        (norm_nonneg _)
    _ ≤ 2 * (‖w x - 1‖ + ∫ y, ‖w y - 1‖ ∂μ) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hi
        (add_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))

/-- The integrated complex likelihood perturbation is at most four times the
integrated unnormalized perturbation. -/
theorem integral_norm_normalizedDensity_sub_one_le_four (hw : Integrable w μ)
    (hδ : (∫ x, ‖w x - 1‖ ∂μ) ≤ (1 / 2 : ℝ)) :
    (∫ x, ‖normalizedDensity μ w x - 1‖ ∂μ) ≤
      4 * ∫ x, ‖w x - 1‖ ∂μ := by
  have hp : Integrable (fun x => ‖w x - 1‖) μ :=
    (hw.sub (integrable_const (1 : ℂ))).norm
  have hn : Integrable (fun x => ‖normalizedDensity μ w x - 1‖) μ :=
    ((integrable_normalizedDensity hw).sub (integrable_const (1 : ℂ))).norm
  have hbound : Integrable
      (fun x => 2 * (‖w x - 1‖ + ∫ y, ‖w y - 1‖ ∂μ)) μ := by
    exact (hp.add (integrable_const _)).const_mul 2
  calc
    (∫ x, ‖normalizedDensity μ w x - 1‖ ∂μ) ≤
        ∫ x, 2 * (‖w x - 1‖ + ∫ y, ‖w y - 1‖ ∂μ) ∂μ :=
      integral_mono hn hbound (norm_normalizedDensity_sub_one_le_two hw hδ)
    _ = 4 * ∫ x, ‖w x - 1‖ ∂μ := by
      rw [integral_const_mul, integral_add hp (integrable_const _)]
      simp
      ring

end Probability

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : α → E}

/-- Hölder's inequality supplies actual integrability of an L² weighted observable. -/
theorem integrable_smul_of_memLp_two (hw : MemLp w 2 μ) (hU : MemLp U 2 μ) :
    Integrable (fun x => w x • U x) μ := by
  exact memLp_one_iff_integrable.mp (hw.smul hU : MemLp (w • U) 1 μ)

/-- Cauchy--Schwarz for the norm of a complex scalar times a vector. -/
theorem integral_norm_smul_le_sqrt (hw : MemLp w 2 μ) (hU : MemLp U 2 μ) :
    (∫ x, ‖w x • U x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖U x‖ ^ 2 ∂μ) := by
  have hf : MemLp (fun x => ‖w x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hw.norm
  have hg : MemLp (fun x => ‖U x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hU.norm
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
  simpa only [norm_smul, Real.norm_eq_abs, abs_norm, Real.rpow_two,
    ← Real.sqrt_eq_rpow] using h

end Vector

section ProbabilityL2

variable [IsProbabilityMeasure μ]

/-- On a probability space, Cauchy--Schwarz controls L¹ by L². -/
theorem integral_norm_sub_one_le_sqrt (hw : MemLp (fun x => w x - 1) 2 μ) :
    (∫ x, ‖w x - 1‖ ∂μ) ≤ Real.sqrt (∫ x, ‖w x - 1‖ ^ 2 ∂μ) := by
  have h := integral_norm_smul_le_sqrt hw (memLp_const (1 : ℂ))
  simpa using h

theorem norm_partition_sub_one_le_sqrt (hw : MemLp (fun x => w x - 1) 2 μ) :
    ‖partition μ w - 1‖ ≤ Real.sqrt (∫ x, ‖w x - 1‖ ^ 2 ∂μ) :=
  (norm_partition_sub_one_le (integrable_of_memLp_sub_one hw)).trans
    (integral_norm_sub_one_le_sqrt hw)

/-- L² smallness proves nonvanishing; integrability is derived rather than assumed. -/
theorem partition_ne_zero_of_memLp_two (hw : MemLp (fun x => w x - 1) 2 μ)
    (hδ : Real.sqrt (∫ x, ‖w x - 1‖ ^ 2 ∂μ) ≤ (1 / 2 : ℝ)) :
    partition μ w ≠ 0 :=
  partition_ne_zero_of_perturbation (integrable_of_memLp_sub_one hw)
    ((integral_norm_sub_one_le_sqrt hw).trans hδ)

theorem half_le_norm_partition_of_memLp_two (hw : MemLp (fun x => w x - 1) 2 μ)
    (hδ : Real.sqrt (∫ x, ‖w x - 1‖ ^ 2 ∂μ) ≤ (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ ‖partition μ w‖ :=
  half_le_norm_partition (integrable_of_memLp_sub_one hw)
    ((integral_norm_sub_one_le_sqrt hw).trans hδ)

end ProbabilityL2

section ProbabilityVariance

open scoped ComplexConjugate

variable [IsProbabilityMeasure μ]

/-- The squared normalized perturbation is a genuine integrable function. -/
theorem integrable_sq_norm_normalizedDensity_sub_one
    (hw : MemLp (fun x => w x - 1) 2 μ) :
    Integrable (fun x => ‖normalizedDensity μ w x - 1‖ ^ 2) μ := by
  have hn : MemLp (fun x => normalizedDensity μ w x - 1) 2 μ :=
    (memLp_normalizedDensity (memLp_of_memLp_sub_one hw)).sub (memLp_const (1 : ℂ))
  exact hn.integrable_norm_pow (by norm_num)

/-- The complex variance identity: subtracting the partition minimizes the
squared L² distance to a constant. -/
theorem integral_norm_sub_partition_sq (hw : MemLp w 2 μ) :
    (∫ x, ‖w x - partition μ w‖ ^ 2 ∂μ) =
      (∫ x, ‖w x‖ ^ 2 ∂μ) - ‖partition μ w‖ ^ 2 := by
  have hw1 := hw.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hs : Integrable (fun x => ‖w x‖ ^ 2) μ := hw.integrable_norm_pow (by norm_num)
  have hr : Integrable (fun x => (w x * conj (partition μ w)).re) μ :=
    (hw1.mul_const _).re
  have hsum : Integrable (fun x => ‖w x‖ ^ 2 + ‖partition μ w‖ ^ 2) μ :=
    hs.add (integrable_const _)
  have htwo : Integrable (fun x => 2 * (w x * conj (partition μ w)).re) μ :=
    hr.const_mul 2
  have hre : (∫ x, (w x * conj (partition μ w)).re ∂μ) =
      (partition μ w * conj (partition μ w)).re := by
    have h := integral_re (hw1.mul_const (conj (partition μ w)))
    simpa only [RCLike.re_eq_complex_re, Pi.mul_apply, integral_mul_const, partition] using h
  have hexp (x : α) : ‖w x - partition μ w‖ ^ 2 =
      ‖w x‖ ^ 2 + ‖partition μ w‖ ^ 2 -
        2 * (w x * conj (partition μ w)).re := by
    simpa only [Complex.normSq_eq_norm_sq] using
      Complex.normSq_sub (w x) (partition μ w)
  simp_rw [hexp]
  rw [integral_sub hsum htwo,
    integral_add hs (integrable_const _), integral_const_mul, hre]
  simp [partition, Complex.mul_conj', pow_two, Complex.mul_re]
  ring

/-- Centering at the partition costs no more in L² than centering at one. -/
theorem integral_norm_sub_partition_sq_le (hw : MemLp (fun x => w x - 1) 2 μ) :
    (∫ x, ‖w x - partition μ w‖ ^ 2 ∂μ) ≤ ∫ x, ‖w x - 1‖ ^ 2 ∂μ := by
  have h := integral_norm_sub_partition_sq hw
  have hZ : partition μ (fun x => w x - 1) = partition μ w - 1 :=
    (partition_sub_one (integrable_of_memLp_sub_one hw)).symm
  rw [hZ] at h
  have heq (x : α) : w x - 1 - (partition μ w - 1) = w x - partition μ w := by
    abel
  simp only [heq] at h
  rw [h]
  exact sub_le_self _ (sq_nonneg _)

/-- A sharp squared L² normalization estimate near one. -/
theorem integral_sq_norm_normalizedDensity_sub_one_le_four
    (hw : MemLp (fun x => w x - 1) 2 μ)
    (hδ : (∫ x, ‖w x - 1‖ ∂μ) ≤ (1 / 2 : ℝ)) :
    (∫ x, ‖normalizedDensity μ w x - 1‖ ^ 2 ∂μ) ≤
      4 * ∫ x, ‖w x - 1‖ ^ 2 ∂μ := by
  have hw1 := integrable_of_memLp_sub_one hw
  have hZ := partition_ne_zero_of_perturbation hw1 hδ
  have hi := norm_inv_partition_le_two hw1 hδ
  rw [norm_inv] at hi
  have hi2 : (‖partition μ w‖⁻¹) ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hi 2
    norm_num at h ⊢
    exact h
  simp_rw [normalizedDensity_sub_one hZ, norm_div, div_pow]
  rw [integral_div]
  calc
    (∫ x, ‖w x - partition μ w‖ ^ 2 ∂μ) / ‖partition μ w‖ ^ 2 ≤
        (∫ x, ‖w x - 1‖ ^ 2 ∂μ) / ‖partition μ w‖ ^ 2 :=
      div_le_div_of_nonneg_right (integral_norm_sub_partition_sq_le hw) (sq_nonneg _)
    _ = (∫ x, ‖w x - 1‖ ^ 2 ∂μ) * (‖partition μ w‖⁻¹) ^ 2 := by
      rw [div_eq_mul_inv, inv_pow]
    _ ≤ (∫ x, ‖w x - 1‖ ^ 2 ∂μ) * 4 :=
      mul_le_mul_of_nonneg_left hi2 (integral_nonneg fun _ => sq_nonneg _)
    _ = 4 * ∫ x, ‖w x - 1‖ ^ 2 ∂μ := mul_comm _ _

theorem integral_sq_norm_normalizedDensity_sub_one_le_four_of_sqrt
    (hw : MemLp (fun x => w x - 1) 2 μ)
    (hδ : Real.sqrt (∫ x, ‖w x - 1‖ ^ 2 ∂μ) ≤ (1 / 2 : ℝ)) :
    (∫ x, ‖normalizedDensity μ w x - 1‖ ^ 2 ∂μ) ≤
      4 * ∫ x, ‖w x - 1‖ ^ 2 ∂μ :=
  integral_sq_norm_normalizedDensity_sub_one_le_four hw
    ((integral_norm_sub_one_le_sqrt hw).trans hδ)

end ProbabilityVariance

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : α → E}

theorem integrable_normalizedDensity_smul
    (hU : Integrable (fun x => w x • U x) μ) :
    Integrable (fun x => normalizedDensity μ w x • U x) μ := by
  have heq (x : α) : normalizedDensity μ w x • U x =
      (partition μ w)⁻¹ • (w x • U x) := by
    rw [normalizedDensity, div_eq_mul_inv, mul_comm, mul_smul]
  convert hU.smul (partition μ w)⁻¹ using 1
  ext x
  exact heq x

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The normalized weighted expectation has its partition factored out. -/
theorem integral_normalizedDensity_smul [CompleteSpace E] :
    (∫ x, normalizedDensity μ w x • U x ∂μ) =
      (partition μ w)⁻¹ • ∫ x, w x • U x ∂μ := by
  have heq (x : α) : normalizedDensity μ w x • U x =
      (partition μ w)⁻¹ • (w x • U x) := by
    rw [normalizedDensity, div_eq_mul_inv, mul_comm, mul_smul]
  simp only [heq, integral_smul]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- The centered perturbation is integrable whenever both terms are integrable. -/
theorem integrable_sub_one_smul (hwU : Integrable (fun x => w x • U x) μ)
    (hU : Integrable U μ) : Integrable (fun x => (w x - 1) • U x) μ := by
  convert hwU.sub hU using 1
  ext x
  simp [sub_smul]

/-- Centering removes the untilted expectation from the numerator. -/
theorem integral_centered_normalizedDensity_smul
    [CompleteSpace E]
    (hwU : Integrable (fun x => w x • U x) μ) (hU : Integrable U μ)
    (hcenter : (∫ x, U x ∂μ) = 0) :
    (∫ x, normalizedDensity μ w x • U x ∂μ) =
      (partition μ w)⁻¹ • ∫ x, (w x - 1) • U x ∂μ := by
  rw [integral_normalizedDensity_smul]
  simp only [sub_smul, one_smul, integral_sub hwU hU, hcenter, sub_zero]

/-- A quantitative centered-expectation bound after controlling cancellation. -/
theorem norm_integral_centered_normalizedDensity_smul_le
    [CompleteSpace E]
    [IsProbabilityMeasure μ] (hw : Integrable w μ)
    (hwU : Integrable (fun x => w x • U x) μ) (hU : Integrable U μ)
    (hcenter : (∫ x, U x ∂μ) = 0)
    (hδ : (∫ x, ‖w x - 1‖ ∂μ) ≤ (1 / 2 : ℝ)) :
    ‖∫ x, normalizedDensity μ w x • U x ∂μ‖ ≤
      2 * ∫ x, ‖(w x - 1) • U x‖ ∂μ := by
  rw [integral_centered_normalizedDensity_smul hwU hU hcenter, norm_smul]
  calc
    ‖(partition μ w)⁻¹‖ * ‖∫ x, (w x - 1) • U x ∂μ‖ ≤
        2 * ‖∫ x, (w x - 1) • U x ∂μ‖ :=
      mul_le_mul_of_nonneg_right (norm_inv_partition_le_two hw hδ) (norm_nonneg _)
    _ ≤ 2 * ∫ x, ‖(w x - 1) • U x‖ ∂μ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)

/-- L² hypotheses discharge the integrability premises of the centered identity. -/
theorem integral_centered_normalizedDensity_smul_of_memLp_two
    [CompleteSpace E]
    [IsProbabilityMeasure μ] (hw : MemLp (fun x => w x - 1) 2 μ)
    (hU : MemLp U 2 μ) (hcenter : (∫ x, U x ∂μ) = 0) :
    (∫ x, normalizedDensity μ w x • U x ∂μ) =
      (partition μ w)⁻¹ • ∫ x, (w x - 1) • U x ∂μ :=
  integral_centered_normalizedDensity_smul
    (integrable_smul_of_memLp_two (memLp_of_memLp_sub_one hw) hU)
    (hU.integrable (by norm_num)) hcenter

/-- The centered normalized mean bound with actual Cauchy--Schwarz factors. -/
theorem norm_integral_centered_normalizedDensity_smul_le_sqrt
    [CompleteSpace E]
    [IsProbabilityMeasure μ] (hw : MemLp (fun x => w x - 1) 2 μ)
    (hU : MemLp U 2 μ) (hcenter : (∫ x, U x ∂μ) = 0)
    (hδ : (∫ x, ‖w x - 1‖ ∂μ) ≤ (1 / 2 : ℝ)) :
    ‖∫ x, normalizedDensity μ w x • U x ∂μ‖ ≤
      2 * (Real.sqrt (∫ x, ‖w x - 1‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖U x‖ ^ 2 ∂μ)) := by
  calc
    ‖∫ x, normalizedDensity μ w x • U x ∂μ‖ ≤
        2 * ∫ x, ‖(w x - 1) • U x‖ ∂μ :=
      norm_integral_centered_normalizedDensity_smul_le
        (integrable_of_memLp_sub_one hw)
        (integrable_smul_of_memLp_two (memLp_of_memLp_sub_one hw) hU)
        (hU.integrable (by norm_num)) hcenter hδ
    _ ≤ 2 * (Real.sqrt (∫ x, ‖w x - 1‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖U x‖ ^ 2 ∂μ)) :=
      mul_le_mul_of_nonneg_left (integral_norm_smul_le_sqrt hw hU) (by norm_num)

end Vector

end SqrtDiffusion.Posterior
