import SqrtDiffusion.Complexity.V3Mmse.KeyInequality
import SqrtDiffusion.Channel.IntrinsicEnergy
import SqrtDiffusion.Channel.PhysicalMMSE

/-! # The finite MMSE decrement (`sec:mmse`, `lem:mmse-increment`)

The minimum mean-square error at time `u` is
`𝒞₁(u) = E_{q_u} tr C_u = E |Y_u - m_u(Y_u + G)|²` (`mmse`, the existing
`Channel.averagedCovarianceTrace`), bounded by the intrinsic dimension (`mmse_le_intrinsic`,
from the intrinsic moments `Channel.integral_joint_posteriorTheta_le_intrinsic`). The finite MMSE
decrement is `Δ_h(u) = 𝒞₁(u) - e^{-2h} 𝒞₁(u+h)` (`mmseDecrement`). Statements of
`lem:mmse-increment` for every `h > 0`: `mmseDecrement_nonneg`, `integral_trace_Smat_le`,
`outputLaw_frobenius_gt_le` and the lattice sum `sum_mmseDecrement_le`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Complexity.V3Mmse

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The MMSE function `𝒞₁(u) = E_{q_u} tr C_u` (`eq:mmse`). -/
def mmse (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : ℝ := Channel.averagedCovarianceTrace μ u

lemma mmse_def (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) :
    mmse μ u = ∫ z, Channel.operatorTrace (Channel.posteriorCovariance μ u z) ∂Channel.outputLaw μ u :=
  rfl

lemma mmse_nonneg (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) : 0 ≤ mmse μ u :=
  Channel.averagedCovarianceTrace_nonneg μ u

/-- `𝒞₁(u) = E |Y_u - m_u(Y_u + G)|²` with `Y_u = e^u X_0`. -/
lemma mmse_eq_integral_norm_sq (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    mmse μ u = ∫ p : E × E, ‖Channel.posteriorFluctuation μ u p.1 p.2‖ ^ 2 ∂Channel.jointLaw μ u := by
  have hi := Channel.integrable_joint_fluctuation_moment μ u 2
  rw [← Channel.posterior_disintegration] at hi ⊢
  rw [Measure.integral_compProd hi]
  simp only [Channel.integral_posteriorFluctuation_norm_sq, mmse, Channel.averagedCovarianceTrace]

/-- The relation with the physical MMSE of the data `X_0`: `𝒞₁(u) = e^{2u} MMSE(e^{-2u})`. -/
lemma mmse_eq_exp_mul_dataNoiseMMSE (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    mmse μ u = Real.exp (2 * u) * Channel.dataNoiseMMSE μ u := by
  rw [Channel.dataNoiseMMSE_eq_rescaled, ← mul_assoc]
  have : Real.exp (2 * u) * Real.exp (-u) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    simp
  rw [this, one_mul]
  rfl

/-- `𝒞₁(u) ≤ d`, with no assumption on the prior. -/
lemma mmse_le_card (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    mmse μ u ≤ Fintype.card ι :=
  Channel.integral_trace_posteriorCovariance_le_dimension μ u

/-- `𝒞₁(u) ≲ d⋆` (`eq:mmse`): for `u ≤ -½ log δ`, `𝒞₁(u) ≤ 512 dim_δ(π)`, where
`Channel.intrinsicDimension` is the covering-based intrinsic dimension of the support. Any upper
bound `d⋆ ≥ dim_δ(π)` therefore gives `𝒞₁(u) ≤ 512 d⋆`. -/
lemma mmse_le_intrinsic (μ : Measure E) [IsProbabilityMeasure μ] {u δ : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2) :
    mmse μ u ≤ 512 * Channel.intrinsicDimension (Fintype.card ι) δ μ.support :=
  Channel.averagedCovarianceTrace_le_intrinsic μ hδ hu

lemma mmse_le_of_intrinsic_le (μ : Measure E) [IsProbabilityMeasure μ] {u δ dstar : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ μ.support ≤ dstar) :
    mmse μ u ≤ 512 * dstar :=
  (mmse_le_intrinsic μ hδ hu).trans (mul_le_mul_of_nonneg_left hd (by norm_num))

/-- The finite MMSE decrement `Δ_h(u) = 𝒞₁(u) - e^{-2h} 𝒞₁(u+h)`. -/
def mmseDecrement (μ : Measure E) [IsFiniteMeasure μ] (h u : ℝ) : ℝ :=
  mmse μ u - Real.exp (-2 * h) * mmse μ (u + h)

lemma mmseDecrement_def (μ : Measure E) [IsFiniteMeasure μ] (h u : ℝ) :
    mmseDecrement μ h u = mmse μ u - Real.exp (-2 * h) * mmse μ (u + h) := rfl

variable [DecidableEq ι]

/-- `t = e^{2h} - 1 ≥ 2h`. -/
lemma two_mul_le_exp_two_mul_sub_one (h : ℝ) : 2 * h ≤ Real.exp (2 * h) - 1 := by
  have := Real.add_one_le_exp (2 * h)
  linarith

lemma trace_Smat_eq (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {t : ℝ} (ht : 0 < t) (z : E) :
    Matrix.trace (Smat t (Posterior.channelCovMat μ u z)) =
      t⁻¹ * (Channel.operatorTrace (Channel.posteriorCovariance μ u z) -
        Matrix.trace (Posterior.channelCovMat μ u z *
          (1 + t • Posterior.channelCovMat μ u z)⁻¹)) := by
  rw [← Posterior.trace_channelCovMat,
    trace_sub_trace_mul_inv (Posterior.channelCovMat_posSemidef μ u z) ht.le,
    ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

lemma measurable_trace_Smat (μ : Measure E) [IsProbabilityMeasure μ] (u t : ℝ) :
    Measurable (fun z : E => Matrix.trace (Smat t (Posterior.channelCovMat μ u z))) := by
  have hA := measurable_channelCovMat μ u
  have h1 : Measurable (fun z : E => (1 : Matrix ι ι ℝ) + t • Posterior.channelCovMat μ u z) :=
    measurable_matrix_add measurable_const (hA.const_smul t)
  have h3 : Measurable (fun z : E => Smat t (Posterior.channelCovMat μ u z)) := by
    unfold Smat
    exact measurable_matrix_mul (measurable_matrix_mul hA hA) (measurable_matrix_inv h1)
  unfold Matrix.trace
  exact Finset.measurable_sum _ fun i _ => measurable_matrix_entry h3 i i

lemma integrable_trace_Smat (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : E => Matrix.trace (Smat t (Posterior.channelCovMat μ u z)))
      (Channel.outputLaw μ u) := by
  have h := ((Channel.integrable_trace_posteriorCovariance μ u).sub
    (integrable_trace_mul_inv μ u ht.le)).const_mul t⁻¹
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply]
  rw [trace_Smat_eq μ u ht z]

/-- `∫ tr(C - C(I+tC)⁻¹) = 𝒞₁(u) - ∫ tr C(I+tC)⁻¹`. -/
lemma integral_trace_sub_trace_mul_inv (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    t * ∫ z, Matrix.trace (Smat t (Posterior.channelCovMat μ u z)) ∂Channel.outputLaw μ u =
      mmse μ u - ∫ z, Matrix.trace (Posterior.channelCovMat μ u z *
        (1 + t • Posterior.channelCovMat μ u z)⁻¹) ∂Channel.outputLaw μ u := by
  rw [← integral_const_mul, mmse_def,
    ← integral_sub (Channel.integrable_trace_posteriorCovariance μ u) (integrable_trace_mul_inv μ u ht)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [← trace_sub_trace_mul_inv (Posterior.channelCovMat_posSemidef μ u z) ht,
    Posterior.trace_channelCovMat]

/-- The first half of `lem:mmse-increment`, with `t = e^{2h} - 1`:
`E tr[t 𝒮_t(C_u)] ≤ Δ_h(u)`. -/
theorem mul_integral_trace_Smat_le_mmseDecrement (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) {h : ℝ} (hh : 0 < h) :
    (Real.exp (2 * h) - 1) * ∫ z, Matrix.trace (Smat (Real.exp (2 * h) - 1)
        (Posterior.channelCovMat μ u z)) ∂Channel.outputLaw μ u ≤ mmseDecrement μ h u := by
  have ht : 0 ≤ Real.exp (2 * h) - 1 := by linarith [two_mul_le_exp_two_mul_sub_one h]
  rw [integral_trace_sub_trace_mul_inv μ u ht, mmseDecrement_def]
  have := exp_mul_averagedCovarianceTrace_le μ u h hh
  change Real.exp (-2 * h) * mmse μ (u + h) ≤ _ at this
  linarith

/-- `Δ_h(u) ≥ 0`. -/
theorem mmseDecrement_nonneg (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ mmseDecrement μ h u := by
  have ht : 0 ≤ Real.exp (2 * h) - 1 := by linarith [two_mul_le_exp_two_mul_sub_one h]
  refine le_trans ?_ (mul_integral_trace_Smat_le_mmseDecrement μ u hh)
  exact mul_nonneg ht (integral_nonneg fun z =>
    trace_Smat_nonneg (Posterior.channelCovMat_posSemidef μ u z) ht)

/-- The second bound of `eq:mmse-finite-increment`:
`E_{q_u} tr 𝒮_h(C_u) ≤ Δ_h(u) / h` for every `h > 0`. -/
theorem integral_trace_Smat_le (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {h : ℝ}
    (hh : 0 < h) :
    ∫ z, Matrix.trace (Smat h (Posterior.channelCovMat μ u z)) ∂Channel.outputLaw μ u ≤
      mmseDecrement μ h u / h := by
  have ht : 0 < Real.exp (2 * h) - 1 := by linarith [two_mul_le_exp_two_mul_sub_one h]
  have hht : h ≤ Real.exp (2 * h) - 1 := by linarith [two_mul_le_exp_two_mul_sub_one h]
  rw [le_div_iff₀ hh, mul_comm]
  refine le_trans ?_ (mul_integral_trace_Smat_le_mmseDecrement μ u hh)
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono (((integrable_trace_Smat μ u hh)).const_mul h)
    ((integrable_trace_Smat μ u ht).const_mul _) fun z =>
      mul_trace_Smat_le (Posterior.channelCovMat_posSemidef μ u z) hh.le hht

/-- The squared Frobenius norm of the covariance matrix is the covariance energy. -/
lemma frobeniusSq_channelCovMat_eq_covarianceEnergy (μ : Measure E) [IsProbabilityMeasure μ] (s : ℝ)
    (z : E) : Posterior.frobeniusSq (Posterior.channelCovMat μ s z) = Channel.covarianceEnergy μ s z := by
  rw [← Posterior.clmFrobeniusSq_posteriorCovariance, Posterior.clmFrobeniusSq_eq_sum,
    Channel.covarianceEnergy_eq_sum_norm_sq]
  simp only [EuclideanSpace.basisFun_apply]

/-- The third bound of `eq:mmse-finite-increment`:
`q_u{|C_u|_F > L} ≤ (1+hL)/(hL²) Δ_h(u)`. -/
theorem outputLaw_frobenius_gt_le (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {h L : ℝ}
    (hh : 0 < h) (hL : 0 < L) :
    (Channel.outputLaw μ u).real
        {z | L < Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat μ u z))} ≤
      (1 + h * L) / (h * L ^ 2) * mmseDecrement μ h u := by
  set t := Real.exp (2 * h) - 1 with htdef
  have ht : 0 < t := by linarith [two_mul_le_exp_two_mul_sub_one h]
  have hht : h ≤ t := by linarith [two_mul_le_exp_two_mul_sub_one h]
  set f : E → ℝ := fun z => Matrix.trace (Smat t (Posterior.channelCovMat μ u z)) with hf
  have hfi : Integrable f (Channel.outputLaw μ u) := integrable_trace_Smat μ u ht
  have hf0 : ∀ z, 0 ≤ f z := fun z =>
    trace_Smat_nonneg (Posterior.channelCovMat_posSemidef μ u z) ht.le
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf0) hfi
    (L ^ 2 / (1 + t * L))
  have hsub : {z | L < Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat μ u z))} ⊆
      {z | L ^ 2 / (1 + t * L) ≤ f z} := by
    intro z hz
    have hz : L < Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat μ u z)) := hz
    show L ^ 2 / (1 + t * L) ≤ f z
    set F := Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat μ u z)) with hF
    have h1 := frobeniusSq_div_le_trace_Smat (Posterior.channelCovMat_posSemidef μ u z) ht.le
    rw [← hF] at h1
    have hF2 : Posterior.frobeniusSq (Posterior.channelCovMat μ u z) = F ^ 2 :=
      (Real.sq_sqrt (Posterior.frobeniusSq_nonneg _)).symm
    rw [hF2] at h1
    refine le_trans ?_ h1
    have hF0 : 0 < F := hL.trans hz
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hL hF0, mul_pos ht hL, mul_pos ht hF0, sq_nonneg (F - L), mul_pos (mul_pos ht hL) hF0,
      mul_le_mul_of_nonneg_left hz.le (mul_nonneg (sq_nonneg L) ht.le)]
  have hmeas := measureReal_mono (μ := Channel.outputLaw μ u) hsub
  have hD := mul_integral_trace_Smat_le_mmseDecrement μ u hh
  rw [← htdef] at hD
  have hI : t * ∫ z, f z ∂Channel.outputLaw μ u ≤ mmseDecrement μ h u := hD
  have hpos : 0 < L ^ 2 / (1 + t * L) := by positivity
  -- q(set) * (L²/(1+tL)) ≤ Δ / t
  have hq : (L ^ 2 / (1 + t * L)) *
      (Channel.outputLaw μ u).real
        {z | L < Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat μ u z))} ≤
      mmseDecrement μ h u / t := by
    rw [le_div_iff₀ ht]
    calc (L ^ 2 / (1 + t * L)) * _ * t
        = t * ((L ^ 2 / (1 + t * L)) * (Channel.outputLaw μ u).real
          {z | L < Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat μ u z))}) := by ring
      _ ≤ t * ((L ^ 2 / (1 + t * L)) * (Channel.outputLaw μ u).real {z | L ^ 2 / (1 + t * L) ≤ f z}) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmeas hpos.le) ht.le
      _ ≤ t * ∫ z, f z ∂Channel.outputLaw μ u := mul_le_mul_of_nonneg_left hMarkov ht.le
      _ ≤ _ := hI
  have hΔ := mmseDecrement_nonneg μ u hh
  have hcoef : (1 + t * L) / (t * L ^ 2) ≤ (1 + h * L) / (h * L ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hL hL, mul_pos (mul_pos hL hL) hh, mul_pos (mul_pos hL hL) ht,
      mul_le_mul_of_nonneg_left hht (mul_nonneg (sq_nonneg L) hL.le)]
  have hq2 : (Channel.outputLaw μ u).real
      {z | L < Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat μ u z))} ≤
      (1 + t * L) / (t * L ^ 2) * mmseDecrement μ h u := by
    have h2 : (1 + t * L) / (t * L ^ 2) * mmseDecrement μ h u =
        (mmseDecrement μ h u / t) / (L ^ 2 / (1 + t * L)) := by
      field_simp
    rw [h2, le_div_iff₀ hpos, mul_comm]
    exact hq
  exact hq2.trans (mul_le_mul_of_nonneg_right hcoef hΔ)

/-- **`lem:mmse-increment`**, `eq:mmse-finite-increment`, for every `h > 0`:
`Δ_h(u) ≥ 0`, `E_{q_u} tr 𝒮_h(C_u) ≤ Δ_h(u)/h`, and
`q_u{|C_u|_F > L} ≤ (1+hL)/(hL²) · Δ_h(u)` for `L > 0`. -/
theorem mmse_increment (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ mmseDecrement μ h u ∧
    (∫ z, Matrix.trace (Smat h (Posterior.channelCovMat μ u z)) ∂Channel.outputLaw μ u ≤
      mmseDecrement μ h u / h) ∧
    ∀ L : ℝ, 0 < L →
      (Channel.outputLaw μ u).real
          {z | L < Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovMat μ u z))} ≤
        (1 + h * L) / (h * L ^ 2) * mmseDecrement μ h u :=
  ⟨mmseDecrement_nonneg μ u hh, integral_trace_Smat_le μ u hh,
    fun _ hL => outputLaw_frobenius_gt_le μ u hh hL⟩

omit [DecidableEq ι] in
/-- Telescoping identity for the lattice sum. -/
lemma sum_mmseDecrement_eq (μ : Measure E) [IsFiniteMeasure μ] (s₀ h : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, mmseDecrement μ h (s₀ + j * h) =
      mmse μ s₀ - mmse μ (s₀ + N * h) +
        (1 - Real.exp (-2 * h)) * ∑ j ∈ Finset.range N, mmse μ (s₀ + (j + 1 : ℕ) * h) := by
  have h1 : ∀ j : ℕ, mmseDecrement μ h (s₀ + j * h) =
      (mmse μ (s₀ + j * h) - mmse μ (s₀ + (j + 1 : ℕ) * h)) +
        (1 - Real.exp (-2 * h)) * mmse μ (s₀ + (j + 1 : ℕ) * h) := by
    intro j
    unfold mmseDecrement
    have : s₀ + (j : ℝ) * h + h = s₀ + ((j + 1 : ℕ) : ℝ) * h := by push_cast; ring
    rw [this]
    ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' (fun j : ℕ => mmse μ (s₀ + j * h))]
  simp

omit [DecidableEq ι] in
/-- The lattice sum of `eq:mmse-lattice-sum`: if `𝒞₁ ≤ D` at the lattice points `s₀ + jh`,
`0 ≤ j ≤ N`, then `∑_{j<N} Δ_h(s₀ + jh) ≤ D (1 + 2Nh)`. -/
theorem sum_mmseDecrement_le (μ : Measure E) [IsProbabilityMeasure μ] (s₀ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (N : ℕ) {D : ℝ} (hD : ∀ j : ℕ, j ≤ N → mmse μ (s₀ + j * h) ≤ D) :
    ∑ j ∈ Finset.range N, mmseDecrement μ h (s₀ + j * h) ≤ D * (1 + 2 * N * h) := by
  rw [sum_mmseDecrement_eq]
  have h0 : mmse μ s₀ ≤ D := by simpa using hD 0 (Nat.zero_le _)
  have hN := mmse_nonneg μ (s₀ + N * h)
  have hc : 0 ≤ 1 - Real.exp (-2 * h) := by
    have : Real.exp (-2 * h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hc2 : 1 - Real.exp (-2 * h) ≤ 2 * h := by
    have := Real.add_one_le_exp (-2 * h)
    linarith
  have hsum : ∑ j ∈ Finset.range N, mmse μ (s₀ + (j + 1 : ℕ) * h) ≤ N * D := by
    calc _ ≤ ∑ j ∈ Finset.range N, D :=
          Finset.sum_le_sum fun j hj => hD (j + 1) (Finset.mem_range.mp hj)
      _ = N * D := by simp
  have hDnn : 0 ≤ D := (mmse_nonneg μ _).trans (hD 0 (Nat.zero_le _) |> fun h => by simpa using h)
  calc _ ≤ D + (1 - Real.exp (-2 * h)) * (N * D) := by
        have := mul_le_mul_of_nonneg_left hsum hc
        linarith
    _ ≤ D + 2 * h * (N * D) := by
        have := mul_le_mul_of_nonneg_right hc2 (mul_nonneg (Nat.cast_nonneg N) hDnn)
        linarith
    _ = D * (1 + 2 * N * h) := by ring

omit [DecidableEq ι] in
/-- `∑_{j<N} Δ_h(s₀ + jh) ≤ 1024 d⋆ (1 + Nh)` on every `h`-lattice in the time range
`s₀ + N h ≤ -½ log δ`. -/
theorem sum_mmseDecrement_le_intrinsic (μ : Measure E) [IsProbabilityMeasure μ] (s₀ : ℝ) {h δ dstar : ℝ}
    (hh : 0 ≤ h) (hδ : 0 < δ) (N : ℕ) (hmax : s₀ + N * h ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ μ.support ≤ dstar) :
    ∑ j ∈ Finset.range N, mmseDecrement μ h (s₀ + j * h) ≤ 1024 * dstar * (1 + N * h) := by
  have hb := sum_mmseDecrement_le μ s₀ hh N (D := 512 * dstar) (fun j hj => by
    apply mmse_le_of_intrinsic_le μ hδ _ hd
    have : (j : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh
    linarith)
  have hdnn : 0 ≤ dstar := (Channel.one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans' zero_le_one |>.trans hd
  refine hb.trans ?_
  nlinarith [mul_nonneg hdnn (mul_nonneg (Nat.cast_nonneg N) hh)]

end SqrtDiffusion.Complexity.V3Mmse
