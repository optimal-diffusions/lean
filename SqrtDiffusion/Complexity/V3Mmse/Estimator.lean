import SqrtDiffusion.Complexity.V3Mmse.Spectral
import SqrtDiffusion.Tests.ExactTestHistoryMeasurability
import SqrtDiffusion.Posterior.GaussianLinearMoments

/-! # The linear estimator of the additional observation

Given a posterior (a probability measure `ρ` on signal space with mean `m` and
covariance `A`), the additional independent observation `s (y - m) + g'` of
`lem:mmse-increment` is combined with the gain `K = s A (I + s² A)⁻¹`. The mean-square
error of this estimator is `tr A (I + s² A)⁻¹`, computed in eigenbasis coordinates.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
open Matrix

namespace SqrtDiffusion.Complexity.V3Mmse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The gain `s A (I + tA)⁻¹` of the linear estimator. -/
def gain (s t : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := s • (A * (1 + t • A)⁻¹)

lemma gain_mulVec_eigenvector {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {s t : ℝ} (ht : 0 ≤ t) (i : ι) :
    gain s t A *ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp =
      (s * hA.isHermitian.eigenvalues i / (1 + t * hA.isHermitian.eigenvalues i)) •
        (hA.isHermitian.eigenvectorBasis i).ofLp := by
  unfold gain
  rw [smul_mulVec, ← mulVec_mulVec, inv_mulVec_eigenvector hA ht]
  simp only [mulVec_smul, hA.isHermitian.mulVec_eigenvectorBasis, smul_smul]
  congr 1
  field_simp

/-- A matrix diagonal in the eigenbasis acts diagonally on eigenbasis coordinates. -/
lemma inner_eigenvector_matrixCLM {A : Matrix ι ι ℝ} (hH : A.IsHermitian) (B : Matrix ι ι ℝ)
    (β : ι → ℝ)
    (h : ∀ i, B *ᵥ (hH.eigenvectorBasis i).ofLp = β i • (hH.eigenvectorBasis i).ofLp)
    (w : E) (i : ι) :
    ⟪hH.eigenvectorBasis i, Posterior.matrixCLM B w⟫ = β i * ⟪hH.eigenvectorBasis i, w⟫ := by
  set b := hH.eigenvectorBasis with hb
  have hBb : ∀ j, Posterior.matrixCLM B (b j) = β j • b j := by
    intro j
    rw [Posterior.matrixCLM_eq_mulVec]
    exact congrArg (WithLp.toLp 2) (h j)
  have hw : w = ∑ j, ⟪b j, w⟫ • b j := (b.sum_repr' w).symm
  conv_lhs => rw [hw]
  rw [map_sum, inner_sum]
  simp only [map_smul, hBb, smul_smul, inner_smul_right, b.inner_eq_ite]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm, mul_left_comm]
  · intro j _ hji
    simp [hji.symm]
  · simp

lemma inner_eigenvector_gain {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {s t : ℝ} (ht : 0 ≤ t)
    (w : E) (i : ι) :
    ⟪hA.isHermitian.eigenvectorBasis i, Posterior.matrixCLM (gain s t A) w⟫ =
      (s * hA.isHermitian.eigenvalues i / (1 + t * hA.isHermitian.eigenvalues i)) *
        ⟪hA.isHermitian.eigenvectorBasis i, w⟫ :=
  inner_eigenvector_matrixCLM hA.isHermitian _ _ (gain_mulVec_eigenvector hA ht) w i

lemma measurable_matrix_inv {α : Type*} [MeasurableSpace α] {M : α → Matrix ι ι ℝ}
    (hM : Measurable M) : Measurable (fun a => (M a)⁻¹) := by
  have h1 : Measurable (fun a => (M a).adjugate) :=
    (continuous_id.matrix_adjugate).measurable.comp hM
  have h2 : Measurable (fun a => (M a).det) := (continuous_id.matrix_det).measurable.comp hM
  have h3 : Measurable (fun a => Ring.inverse (M a).det) := by
    simp only [Ring.inverse_eq_inv']
    exact h2.inv
  simp_rw [Matrix.inv_def]
  exact h3.smul h1

omit [DecidableEq ι] in
lemma measurable_matrixCLM_apply {α : Type*} [MeasurableSpace α] {M : α → Matrix ι ι ℝ}
    {w : α → E} (hM : Measurable M) (hw : Measurable w) :
    Measurable (fun a => Posterior.matrixCLM (M a) (w a)) := by
  simp_rw [Posterior.matrixCLM_eq_mulVec]
  have hc : Continuous (fun p : Matrix ι ι ℝ × E => WithLp.toLp 2 (p.1 *ᵥ (p.2 : ι → ℝ)) : Matrix ι ι ℝ × E → E) := by
    fun_prop
  exact hc.measurable.comp (hM.prodMk hw)


/-- Mean square error of the linear estimator `y ↦ y - K (s (y-m) + g')` of a posterior with mean `m`
and covariance `A`, in the presence of an independent standard Gaussian `g'`:
it equals `tr A (I + s² A)⁻¹`. -/
lemma linear_estimator_error (ρ : Measure E) [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (m : E) (hm : ∀ v w : E,
      ∫ y, ⟪v, y - m⟫ * ⟪w, y - m⟫ ∂ρ = ⟪Posterior.matrixCLM A v, w⟫) {s : ℝ} :
    Integrable (fun p : E × E => ‖(p.1 - m) -
        Posterior.matrixCLM (gain s (s ^ 2) A) (s • (p.1 - m) + p.2)‖ ^ 2) (ρ.prod (stdGaussian E)) ∧
    ∫ p : E × E, ‖(p.1 - m) -
        Posterior.matrixCLM (gain s (s ^ 2) A) (s • (p.1 - m) + p.2)‖ ^ 2 ∂ρ.prod (stdGaussian E) =
      Matrix.trace (A * (1 + (s ^ 2) • A)⁻¹) := by
  set γ : Measure E := stdGaussian E with hγ
  set b := hA.isHermitian.eigenvectorBasis with hb
  set t : ℝ := s ^ 2 with htdef
  have ht : 0 ≤ t := sq_nonneg s
  set lam : ι → ℝ := hA.isHermitian.eigenvalues with hlam
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hA.eigenvalues_nonneg i
  have hden : ∀ i, 0 < 1 + t * lam i := fun i => add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (hlam0 i))
  -- coordinates
  set c : ι → E → ℝ := fun i y => ⟪b i, y - m⟫ with hc
  set d : ι → E → ℝ := fun i g => ⟪b i, g⟫ with hd
  set r : ι → ℝ := fun i => (1 + t * lam i)⁻¹ with hr
  set κ : ι → ℝ := fun i => s * lam i / (1 + t * lam i) with hκ
  have hpoint : ∀ p : E × E, ‖(p.1 - m) -
        Posterior.matrixCLM (gain s t A) (s • (p.1 - m) + p.2)‖ ^ 2 =
      ∑ i, (r i * c i p.1 - κ i * d i p.2) ^ 2 := by
    intro p
    rw [← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, inner_sub_right, inner_eigenvector_gain hA ht, inner_add_right,
      inner_smul_right]
    simp only [hc, hd, hr, hκ, hlam]
    have h1 : ⟪b i, p.1 - m⟫ * (1 - s * (s * lam i / (1 + t * lam i))) = (1 + t * lam i)⁻¹ * ⟪b i, p.1 - m⟫ := by
      have : (1 + t * lam i) ≠ 0 := (hden i).ne'
      rw [htdef] at this ⊢
      field_simp
      ring
    congr 1
    linear_combination h1
  -- integrability and the value of each coordinate
  have hcL2 : ∀ i, MemLp (c i) 2 ρ := fun i => (hρ.sub (memLp_const m)).const_inner (b i)
  have hdL2 : ∀ i, MemLp (d i) 2 γ := fun i =>
    (IsGaussian.memLp_two_id (μ := γ)).const_inner (b i)
  have hc1 : ∀ i, Integrable (c i) ρ := fun i => (hcL2 i).integrable one_le_two
  have hd1 : ∀ i, Integrable (d i) γ := fun i => (hdL2 i).integrable one_le_two
  have hc2 : ∀ i, Integrable (fun y => c i y ^ 2) ρ := fun i =>
    (memLp_two_iff_integrable_sq (hcL2 i).aestronglyMeasurable).mp (hcL2 i)
  have hd2 : ∀ i, Integrable (fun g => d i g ^ 2) γ := fun i =>
    (memLp_two_iff_integrable_sq (hdL2 i).aestronglyMeasurable).mp (hdL2 i)
  have hform : ∀ i, (fun p : E × E => (r i * c i p.1 - κ i * d i p.2) ^ 2) =
      fun p => (r i) ^ 2 * (c i p.1 ^ 2 * 1) - 2 * (r i) * (κ i) * (c i p.1 * d i p.2) +
        (κ i) ^ 2 * (1 * d i p.2 ^ 2) := by
    intro i
    funext p
    ring
  have hI : ∀ i, Integrable (fun p : E × E => (r i * c i p.1 - κ i * d i p.2) ^ 2) (ρ.prod γ) := by
    intro i
    rw [hform i]
    exact (((hc2 i).mul_prod (integrable_const (1 : ℝ))).const_mul _).sub
      (((hc1 i).mul_prod (hd1 i)).const_mul _) |>.add
      (((integrable_const (1 : ℝ)).mul_prod (hd2 i)).const_mul _)
  have hcc : ∀ i, ∫ y, c i y ^ 2 ∂ρ = lam i := by
    intro i
    have h := hm (b i) (b i)
    have hA' : Posterior.matrixCLM A (b i) = lam i • b i := by
      rw [Posterior.matrixCLM_eq_mulVec]
      exact congrArg (WithLp.toLp 2) (hA.isHermitian.mulVec_eigenvectorBasis i)
    rw [hA', inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one] at h
    simp only [hc, pow_two]
    simpa using h
  have hd0 : ∀ i, ∫ g, d i g ∂γ = 0 := fun i => integral_strongDual_stdGaussian (innerSL ℝ (b i))
  have hdd : ∀ i, ∫ g, d i g ^ 2 ∂γ = 1 := by
    intro i
    have h := Posterior.integral_inner_mul_inner_stdGaussian (b i) (b i)
    simp only [hd, pow_two]
    rw [h, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
    simp
  have hT1 : ∀ i, Integrable (fun p : E × E => (r i) ^ 2 * (c i p.1 ^ 2 * 1)) (ρ.prod γ) :=
    fun i => ((hc2 i).mul_prod (integrable_const (1 : ℝ))).const_mul _
  have hT2 : ∀ i, Integrable (fun p : E × E => 2 * (r i) * (κ i) * (c i p.1 * d i p.2)) (ρ.prod γ) :=
    fun i => ((hc1 i).mul_prod (hd1 i)).const_mul _
  have hT3 : ∀ i, Integrable (fun p : E × E => (κ i) ^ 2 * (1 * d i p.2 ^ 2)) (ρ.prod γ) :=
    fun i => ((integrable_const (1 : ℝ)).mul_prod (hd2 i)).const_mul _
  have hJ : ∀ i, ∫ p : E × E, (r i * c i p.1 - κ i * d i p.2) ^ 2 ∂ρ.prod γ =
      r i ^ 2 * lam i + κ i ^ 2 := by
    intro i
    have h12 : Integrable (fun p : E × E => (r i) ^ 2 * (c i p.1 ^ 2 * 1) -
        2 * (r i) * (κ i) * (c i p.1 * d i p.2)) (ρ.prod γ) := (hT1 i).sub (hT2 i)
    rw [hform i, integral_add h12 (hT3 i), integral_sub (hT1 i) (hT2 i),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have e1 : ∫ p : E × E, c i p.1 ^ 2 * 1 ∂ρ.prod γ = lam i := by
      rw [integral_prod_mul (fun y => c i y ^ 2) (fun _ => (1 : ℝ))]
      simp [hcc i]
    have e2 : ∫ p : E × E, c i p.1 * d i p.2 ∂ρ.prod γ = 0 := by
      rw [integral_prod_mul (c i) (d i), hd0 i, mul_zero]
    have e3 : ∫ p : E × E, 1 * d i p.2 ^ 2 ∂ρ.prod γ = 1 := by
      rw [integral_prod_mul (fun _ => (1 : ℝ)) (fun g => d i g ^ 2)]
      simp [hdd i]
    rw [e1, e2, e3]
    ring
  have hsumInt : Integrable (fun p : E × E => ∑ i, (r i * c i p.1 - κ i * d i p.2) ^ 2) (ρ.prod γ) :=
    integrable_finsetSum _ fun i _ => hI i
  simp_rw [hpoint]
  refine ⟨hsumInt, ?_⟩
  have htr : Matrix.trace (A * (1 + t • A)⁻¹) = ∑ i, lam i / (1 + t * lam i) := trace_mul_inv hA ht
  rw [integral_finsetSum _ fun i _ => hI i, htr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hJ i]
  have : (1 + t * lam i) ≠ 0 := (hden i).ne'
  simp only [hr, hκ]
  rw [htdef] at this ⊢
  field_simp

end SqrtDiffusion.Complexity.V3Mmse
