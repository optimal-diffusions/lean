import SqrtDiffusion.Diffusion.BrownianCompensatedInitialLaw
import SqrtDiffusion.Diffusion.BrownianAdaptedBilinear

/-! # Actual compensated and raw increment moments under the bounded terminal tilt -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
local notation "Q" => (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)
local notation "X" => (brownianCompensatedPath hab Theta hTheta hK hbound lambda)

theorem memLp_compensatedVectorIncrement_four (s t : Icc a b) :
    MemLp (fun ω => X ω t - X ω s) 4 Q := by
  let T := fun ω => (ω.1, X ω)
  have hT : Measurable T := measurable_fst.prodMk
    (measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda)
  have hlaw : (Q).map T = μ.prod (vectorPathLaw hab ι) :=
    brownianCompensatedPath_joint_label_law hab μ Theta hTheta hK hbound lambda
  have hi := memLp_brownianVectorIncrement_four (ι := ι) hab μ s t
  rw [← hlaw] at hi
  exact hi.comp_of_map hT.aemeasurable

theorem integral_compensatedVectorIncrement_norm_four_le {s t : Icc a b} (hst : s ≤ t) :
    (∫ ω, ‖X ω t - X ω s‖^4 ∂Q) ≤ 3*(Fintype.card ι:ℝ)^2*(t.val-s.val)^2 := by
  let T := fun ω => (ω.1, X ω)
  have hT : Measurable T := measurable_fst.prodMk
    (measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda)
  have hlaw : (Q).map T = μ.prod (vectorPathLaw hab ι) :=
    brownianCompensatedPath_joint_label_law hab μ Theta hTheta hK hbound lambda
  have hi := (memLp_brownianVectorIncrement_four (ι := ι) hab μ s t).integrable_norm_pow (by norm_num : (4:ℕ)≠0)
  have he := integral_brownianVectorIncrement_norm_four_le (ι := ι) hab μ hst
  rw [← hlaw] at hi he
  rw [integral_map hT.aemeasurable hi.aestronglyMeasurable] at he
  exact he

private theorem integral_brownianVectorIncrement_norm_sq (s t : Icc a b) (hst : s ≤ t) :
    (∫ ω, ‖brownianVectorIncrement s t ω‖^2 ∂μ.prod (vectorPathLaw hab ι)) =
      (Fintype.card ι:ℝ)*(t.val-s.val) := by
  have he (ω : H × VectorPath a b ι) : ‖brownianVectorIncrement s t ω‖^2 =
      ∑ i, brownianCoordinateIncrement s t i ω * brownianCoordinateIncrement s t i ω := by
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    simp [brownianVectorIncrement,brownianCoordinateIncrement,Real.norm_eq_abs,pow_two]
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (f := fun i ω => brownianCoordinateIncrement s t i ω * brownianCoordinateIncrement s t i ω) (fun i _ =>
    (memLp_brownianCoordinateIncrement_two (ι := ι) hab μ hst i).integrable_mul
      (memLp_brownianCoordinateIncrement_two (ι := ι) hab μ hst i))]
  simp [integral_brownianCoordinateIncrement_mul (ι := ι) hab μ hst, mul_sub]

theorem integral_compensatedVectorIncrement_norm_sq {s t : Icc a b} (hst : s ≤ t) :
    (∫ ω, ‖X ω t - X ω s‖^2 ∂Q) = (Fintype.card ι:ℝ)*(t.val-s.val) := by
  let T := fun ω => (ω.1, X ω)
  have hT : Measurable T := measurable_fst.prodMk
    (measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda)
  have hlaw : (Q).map T = μ.prod (vectorPathLaw hab ι) :=
    brownianCompensatedPath_joint_label_law hab μ Theta hTheta hK hbound lambda
  have hi := ((memLp_brownianVectorIncrement_four (ι := ι) hab μ s t).mono_exponent
    (by norm_num : (2:ℝ≥0∞)≤4)).integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have he := integral_brownianVectorIncrement_norm_sq (ι := ι) hab μ s t hst
  rw [← hlaw] at hi he
  rw [integral_map hT.aemeasurable hi.aestronglyMeasurable] at he
  exact he

/-- The original increment splits into the actual compensated increment and the
literal integral of the original bounded field. -/
theorem brownianVectorIncrement_eq_compensated_add_integral
    (s t : Icc a b) (ω : H × VectorPath a b ι) :
    brownianVectorIncrement s t ω = X ω t - X ω s +
      lambda • (∫ u in s.val..t.val, intervalZero Theta u ω) := by
  have hi := integrable_intervalZero Theta (measurable_process _ hab Theta hTheta) hK hbound ω
  have he := intervalIntegral.integral_interval_sub_left
    (hi.intervalIntegrable (a := a) (b := t.val)) (hi.intervalIntegrable (a := a) (b := s.val))
  change ω.2 t - ω.2 s =
    (ω.2 t-lambda • (∫ u in a..t.val, intervalZero Theta u ω)) -
    (ω.2 s-lambda • (∫ u in a..s.val, intervalZero Theta u ω)) + _
  rw [← he]
  module

theorem norm_brownianVectorIncrement_le_compensated {s t : Icc a b} (hst : s ≤ t)
    (ω : H × VectorPath a b ι) :
    ‖brownianVectorIncrement s t ω‖ ≤ ‖X ω t - X ω s‖ + |lambda| * K*(t.val-s.val) := by
  have hd : ‖∫ u in s.val..t.val, intervalZero Theta u ω‖ ≤ K*(t.val-s.val) := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s.val) (b := t.val) (C := K)
      (fun u _ => intervalZero_norm_le Theta hK hbound u ω)
    simpa [abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from hst)),mul_comm] using he
  rw [brownianVectorIncrement_eq_compensated_add_integral hab Theta hTheta hK hbound lambda]
  calc
    _ ≤ ‖X ω t-X ω s‖ + ‖lambda • (∫ u in s.val..t.val, intervalZero Theta u ω)‖ := norm_add_le _ _
    _ = ‖X ω t-X ω s‖ + |lambda| * ‖∫ u in s.val..t.val, intervalZero Theta u ω‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg lambda)]

theorem memLp_tilted_brownianVectorIncrement_four {s t : Icc a b} (hst : s ≤ t) :
    MemLp (brownianVectorIncrement (H := H) (ι := ι) s t) 4 Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hi := (memLp_compensatedVectorIncrement_four hab μ Theta hTheta hK hbound lambda s t).norm.add
    (memLp_const (|lambda| * K*(t.val-s.val)))
  apply hi.mono (measurable_brownianVectorIncrement s t).aestronglyMeasurable
  filter_upwards [] with ω
  have hw : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have hn : 0 ≤ ‖X ω t-X ω s‖ + |lambda| * K*(t.val-s.val) := by positivity
  simpa only [Pi.add_apply,Pi.ofNat_apply,Real.norm_eq_abs,abs_of_nonneg hn] using
    norm_brownianVectorIncrement_le_compensated hab Theta hTheta hK hbound lambda hst ω


theorem integral_tilted_brownianVectorIncrement_norm_sq_le
    {s t : Icc a b} (hst : s ≤ t) :
    (∫ ω, ‖brownianVectorIncrement s t ω‖^2 ∂Q) ≤
      2*(Fintype.card ι:ℝ)*(t.val-s.val) + 2*(|lambda| * K*(t.val-s.val))^2 := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hw : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have hc : 0 ≤ |lambda| * K*(t.val-s.val) := by positivity
  have hiW := ((memLp_compensatedVectorIncrement_four hab μ Theta hTheta hK hbound lambda s t).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hiB := ((memLp_tilted_brownianVectorIncrement_four hab μ Theta hTheta hK hbound lambda hst).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hu (ω : H × VectorPath a b ι) : ‖brownianVectorIncrement s t ω‖^2 ≤
      2*(‖X ω t-X ω s‖^2 + (|lambda| * K*(t.val-s.val))^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_brownianVectorIncrement_le_compensated
      hab Theta hTheta hK hbound lambda hst ω) 2).trans
    have he := add_pow_le (norm_nonneg (X ω t-X ω s)) hc 2
    norm_num at he
    exact he
  have he := integral_mono hiB ((hiW.add (integrable_const _)).const_mul 2) hu
  rw [integral_const_mul] at he
  simp only [Pi.add_apply] at he
  rw [integral_add hiW (integrable_const _), integral_const,
    probReal_univ, one_smul] at he
  rw [integral_compensatedVectorIncrement_norm_sq hab μ Theta hTheta hK hbound lambda hst] at he
  nlinarith

theorem integral_tilted_brownianVectorIncrement_norm_four_le
    {s t : Icc a b} (hst : s ≤ t) :
    (∫ ω, ‖brownianVectorIncrement s t ω‖^4 ∂Q) ≤
      24*(Fintype.card ι:ℝ)^2*(t.val-s.val)^2 + 8*(|lambda| * K*(t.val-s.val))^4 := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hw : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have hc : 0 ≤ |lambda| * K*(t.val-s.val) := by positivity
  have hiW := (memLp_compensatedVectorIncrement_four hab μ Theta hTheta hK hbound lambda s t).integrable_norm_pow (by norm_num : (4:ℕ)≠0)
  have hiB := (memLp_tilted_brownianVectorIncrement_four hab μ Theta hTheta hK hbound lambda hst).integrable_norm_pow (by norm_num : (4:ℕ)≠0)
  have hu (ω : H × VectorPath a b ι) : ‖brownianVectorIncrement s t ω‖^4 ≤
      8*(‖X ω t-X ω s‖^4 + (|lambda| * K*(t.val-s.val))^4) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_brownianVectorIncrement_le_compensated
      hab Theta hTheta hK hbound lambda hst ω) 4).trans
    have he := add_pow_le (norm_nonneg (X ω t-X ω s)) hc 4
    norm_num at he
    exact he
  have he := integral_mono hiB ((hiW.add (integrable_const _)).const_mul 8) hu
  rw [integral_const_mul] at he
  simp only [Pi.add_apply] at he
  rw [integral_add hiW (integrable_const _), integral_const,
    probReal_univ, one_smul] at he
  have hm := integral_compensatedVectorIncrement_norm_four_le hab μ Theta hTheta hK hbound lambda hst
  nlinarith


/-- Uniform cell moment bound for the literal scaled original coordinate process. -/
theorem integral_tilted_scaledIncrement_norm_sq_le (sigma : ℝ)
    {s t : Icc a b} (hst : s ≤ t) :
    (∫ ω, ‖sigma • brownianVectorIncrement s t ω‖^2 ∂Q) ≤
      (|sigma|^2 * (2*(Fintype.card ι:ℝ)+2*(|lambda| * K)^2*(b-a))) * (t.val-s.val)^1 := by
  have hw : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have hL : 0 ≤ b-a := sub_nonneg.mpr hab
  have hwL : t.val-s.val ≤ b-a := by linarith [s.property.1,t.property.2]
  have hraw := integral_tilted_brownianVectorIncrement_norm_sq_le hab μ Theta hTheta hK hbound lambda hst
  simp_rw [norm_smul,Real.norm_eq_abs,mul_pow]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ |sigma|^2)).trans
  have hp : (t.val-s.val)^2 ≤ (b-a)*(t.val-s.val) := by nlinarith
  calc
    _ = |sigma|^2 * (2*(Fintype.card ι:ℝ)*(t.val-s.val) +
      2*(|lambda| * K)^2*(t.val-s.val)^2) := by ring
    _ ≤ |sigma|^2 * (2*(Fintype.card ι:ℝ)*(t.val-s.val) +
      2*(|lambda| * K)^2*((b-a)*(t.val-s.val))) := by gcongr
    _ = _ := by ring

/-- Uniform cell moment bound for the literal scaled original coordinate process. -/
theorem integral_tilted_scaledIncrement_norm_four_le (sigma : ℝ)
    {s t : Icc a b} (hst : s ≤ t) :
    (∫ ω, ‖sigma • brownianVectorIncrement s t ω‖^4 ∂Q) ≤
      (|sigma|^4 * (24*(Fintype.card ι:ℝ)^2+8*(|lambda| * K)^4*(b-a)^2)) * (t.val-s.val)^2 := by
  have hw : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have hL : 0 ≤ b-a := sub_nonneg.mpr hab
  have hwL : t.val-s.val ≤ b-a := by linarith [s.property.1,t.property.2]
  have hraw := integral_tilted_brownianVectorIncrement_norm_four_le hab μ Theta hTheta hK hbound lambda hst
  simp_rw [norm_smul,Real.norm_eq_abs,mul_pow]
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ |sigma|^4)).trans
  have hp : (t.val-s.val)^4 ≤ (b-a)^2*(t.val-s.val)^2 := by
    have hh := mul_le_mul_of_nonneg_right (sq_le_sq₀ hw hL |>.2 hwL) (sq_nonneg (t.val-s.val))
    nlinarith
  calc
    _ = |sigma|^4 * (24*(Fintype.card ι:ℝ)^2*(t.val-s.val)^2 +
      8*(|lambda| * K)^4*(t.val-s.val)^4) := by ring
    _ ≤ |sigma|^4 * (24*(Fintype.card ι:ℝ)^2*(t.val-s.val)^2 +
      8*(|lambda| * K)^4*((b-a)^2*(t.val-s.val)^2)) := by gcongr
    _ = _ := by ring

end SqrtDiffusion.Diffusion
