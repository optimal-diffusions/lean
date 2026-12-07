import SqrtDiffusion.Posterior.GaussianAnchoredLinearization
import SqrtDiffusion.Tests.GaussianQuadraticSpectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# Logarithmic determinant bounds with Frobenius-norm remainders

Elementary linear algebra behind the density bounds of the Euler map
(`lem:euler-density`, `lem:perturbed-euler-density`). All statements are about real
`Matrix ι ι ℝ`; `Posterior.frobeniusSq` is the squared Frobenius norm and
`Matrix.trace`, `Matrix.det` are the Mathlib ones.

* `log_det_one_add_ge_of_posSemidef`: `tr A - |A|_F^2/2 ≤ log det(I + A)` for `A ⪰ 0`.
* `log_det_one_add_ge`: `tr B - |B|_F^2 ≤ log det(I + B)` for an arbitrary real matrix with
  `|B|_F^2 ≤ 1/4`, together with `det(I + B) > 0`. The proof differentiates
  `t ↦ log det(I + tB)` (Jacobi's formula derived from `Matrix.det_one_add_smul`) and uses no
  spectral theory of non-symmetric matrices.
* `log_det_add_ge`: the combined bound for `I + cA + N` with `A ⪰ 0`, `c ≥ 0`.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

section Scalar

/-- Second-order lower bound for the logarithm on `[0, ∞)`. -/
theorem log_one_add_ge (x : ℝ) (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun y => Real.log (1 + y) - (y - y ^ 2 / 2)
  have hd : ∀ y : ℝ, 0 ≤ y → HasDerivAt f (y ^ 2 / (1 + y)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := (hasDerivAt_id y).const_add 1
    have h2 := (h1.log (by linarith)).sub
      (((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)))
    convert h2 using 1
    · funext z; simp [f]
    · have : (1 + y) ≠ 0 := by linarith
      simp
      field_simp
      ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 0 < y := hy
      rw [(hd y hy'.le).deriv]
      positivity
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [f] at this
  simp at this
  linarith

end Scalar

section PositiveSemidefinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of `I + A` for a Hermitian real matrix is the product of `1 + λᵢ`. -/
theorem det_one_add_eq_prod {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (1 + A).det = ∏ i, (1 + hA.eigenvalues i) := by
  have h := congrArg (Polynomial.eval (-1 : ℝ)) hA.charpoly_eq
  rw [Matrix.eval_charpoly, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  have h1 : (Matrix.scalar ι (-1 : ℝ) - A) = -(1 + A) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  rw [h1, Matrix.det_neg] at h
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  have h2 : ∏ i, ((-1 : ℝ) - hA.eigenvalues i) =
      (-1) ^ Fintype.card ι * ∏ i, (1 + hA.eigenvalues i) := by
    rw [show ∏ i, ((-1 : ℝ) - hA.eigenvalues i) = ∏ i, ((-1 : ℝ) * (1 + hA.eigenvalues i)) from
      Finset.prod_congr rfl (fun i _ => by ring), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  rw [h2] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h

/-- `log det(I + A) ≥ tr A - |A|_F²/2` for positive semidefinite `A`. -/
theorem log_det_one_add_ge_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    Matrix.trace A - frobeniusSq A / 2 ≤ Real.log (1 + A).det := by
  have hH := hA.isHermitian
  rw [det_one_add_eq_prod hH,
    Real.log_prod (fun i _ => by have := hA.eigenvalues_nonneg i; positivity)]
  have htr : Matrix.trace A = ∑ i, hH.eigenvalues i := by
    simpa using hH.trace_eq_sum_eigenvalues
  rw [htr, SqrtDiffusion.Tests.frobeniusSq_eq_sum_eigenvalues_sq A hH, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i _ => log_one_add_ge _ (hA.eigenvalues_nonneg i))

end PositiveSemidefinite

section Frobenius

variable {ι : Type*} [Fintype ι]

/-- The continuous Euclidean linear map of a real matrix, as a function of a `Matrix`. -/
def matrixCLM (B : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  gaussianMatrixLinearMap B

theorem matrixCLM_eq_mulVec (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    matrixCLM B g = WithLp.toLp 2 (Matrix.mulVec B (g : ι → ℝ)) :=
  SqrtDiffusion.Tests.gaussianMatrixLinearMap_eq_mulVec B g

theorem matrixCLM_mul (B C : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    matrixCLM (B * C) g = matrixCLM B (matrixCLM C g) := by
  rw [matrixCLM_eq_mulVec, matrixCLM_eq_mulVec, matrixCLM_eq_mulVec, Matrix.mulVec_mulVec]

theorem matrixCLM_one [DecidableEq ι] (g : EuclideanSpace ℝ ι) :
    matrixCLM (1 : Matrix ι ι ℝ) g = g := by
  rw [matrixCLM_eq_mulVec, Matrix.one_mulVec]

theorem matrixCLM_add (B C : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    matrixCLM (B + C) g = matrixCLM B g + matrixCLM C g := by
  rw [matrixCLM_eq_mulVec, matrixCLM_eq_mulVec, matrixCLM_eq_mulVec, Matrix.add_mulVec]
  rfl

theorem matrixCLM_smul (c : ℝ) (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    matrixCLM (c • B) g = c • matrixCLM B g := by
  rw [matrixCLM_eq_mulVec, matrixCLM_eq_mulVec, Matrix.smul_mulVec]
  rfl

theorem norm_matrixCLM_le (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    ‖matrixCLM B g‖ ≤ Real.sqrt (frobeniusSq B) * ‖g‖ :=
  norm_gaussianMatrixLinearMap_le_frobenius B g

theorem frobeniusSq_nonneg (B : Matrix ι ι ℝ) : 0 ≤ frobeniusSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusSq_eq_sum_norm_sq [DecidableEq ι] (B : ι → ι → ℝ) :
    frobeniusSq B = ∑ j, ‖gaussianMatrixLinearMap B (EuclideanSpace.single j 1)‖ ^ 2 := by
  unfold frobeniusSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := gaussianMatrixLinearMap_apply B (EuclideanSpace.single j 1) i
  rw [h]
  simp [PiLp.inner_apply]

theorem frobeniusSq_mul_le [DecidableEq ι] (X B : Matrix ι ι ℝ) (K : ℝ)
    (hX : ∀ g : EuclideanSpace ℝ ι, ‖matrixCLM X g‖ ≤ K * ‖g‖) :
    frobeniusSq (X * B) ≤ K ^ 2 * frobeniusSq B := by
  have h1 := frobeniusSq_eq_sum_norm_sq (X * B)
  have h2 := frobeniusSq_eq_sum_norm_sq B
  have h3 : ∑ j, ‖matrixCLM (X * B) (EuclideanSpace.single j 1)‖ ^ 2 ≤
      K ^ 2 * ∑ j, ‖matrixCLM B (EuclideanSpace.single j 1)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [matrixCLM_mul]
    have h := hX (matrixCLM B (EuclideanSpace.single j 1))
    have h0 : 0 ≤ ‖matrixCLM X (matrixCLM B (EuclideanSpace.single j 1))‖ := norm_nonneg _
    calc _ ≤ (K * ‖matrixCLM B (EuclideanSpace.single j 1)‖) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = _ := by ring
  rw [h1, h2]
  exact h3

theorem abs_trace_mul_le (P B : Matrix ι ι ℝ) :
    |Matrix.trace (P * B)| ≤ Real.sqrt (frobeniusSq P) * Real.sqrt (frobeniusSq B) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => P p.1 p.2) (fun p => B p.2 p.1)
  have htr : Matrix.trace (P * B) = ∑ p : ι × ι, P p.1 p.2 * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.mul_apply]
  have hP : ∑ p : ι × ι, (P p.1 p.2) ^ 2 = frobeniusSq P := by
    rw [Fintype.sum_prod_type]; rfl
  have hB : ∑ p : ι × ι, (B p.2 p.1) ^ 2 = frobeniusSq B := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  rw [htr, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
    Real.sq_sqrt (frobeniusSq_nonneg _), Real.sq_sqrt (frobeniusSq_nonneg _)]
  simpa only [hP, hB] using hcs

end Frobenius

section DetDerivative

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jacobi's formula along a ray, derived from `Matrix.det_one_add_smul`. -/
theorem hasDerivAt_det_one_add_smul (B : Matrix ι ι ℝ) (t₀ : ℝ) (h : (1 + t₀ • B).det ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 + t • B).det)
      ((1 + t₀ • B).det * Matrix.trace ((1 + t₀ • B)⁻¹ * B)) t₀ := by
  set M₀ : Matrix ι ι ℝ := 1 + t₀ • B with hM₀
  have hM : IsUnit M₀.det := h.isUnit
  set P : Matrix ι ι ℝ := M₀⁻¹ * B with hP
  have key : ∀ t : ℝ, (1 + t • B).det = M₀.det * (1 + (t - t₀) • P).det := by
    intro t
    rw [← Matrix.det_mul, mul_add, mul_one, Matrix.mul_smul, hP, ← mul_assoc,
      Matrix.mul_nonsing_inv _ hM, one_mul]
    congr 1
    rw [hM₀, sub_smul]
    abel
  have hder : HasDerivAt (fun δ : ℝ => (1 + δ • P).det) (Matrix.trace P) 0 := by
    set q : Polynomial ℝ :=
      (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • P.map Polynomial.C)).divX.divX
    have h1 : HasDerivAt (fun δ : ℝ => 1 + Matrix.trace P * δ + q.eval δ * δ ^ 2)
        (Matrix.trace P * 1 +
          (q.derivative.eval 0 * 0 ^ 2 + q.eval 0 * ((2 : ℕ) * 0 ^ (2 - 1)))) 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).const_mul (Matrix.trace P)).const_add 1).add ?_
      exact (q.hasDerivAt 0).mul (hasDerivAt_pow 2 0)
    have h2 : (fun δ : ℝ => (1 + δ • P).det) =
        fun δ : ℝ => 1 + Matrix.trace P * δ + q.eval δ * δ ^ 2 := by
      funext δ
      exact Matrix.det_one_add_smul δ P
    rw [h2]
    convert h1 using 1
    simp
  have hcomp : HasDerivAt (fun t : ℝ => (1 + (t - t₀) • P).det) (Matrix.trace P) t₀ :=
    HasDerivAt.comp_sub_const t₀ t₀ (by simpa using hder)
  have := hcomp.const_mul M₀.det
  rw [show (fun t : ℝ => (1 + t • B).det) = fun t => M₀.det * (1 + (t - t₀) • P).det from
    funext key]
  exact this

end DetDerivative

section Invertibility

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_one_add_smul_ge (B : Matrix ι ι ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hB : frobeniusSq B ≤ 1 / 4) (g : EuclideanSpace ℝ ι) :
    ‖g‖ / 2 ≤ ‖matrixCLM (1 + t • B) g‖ := by
  have hs : Real.sqrt (frobeniusSq B) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hB
  have h1 := norm_matrixCLM_le B g
  have h2 : matrixCLM (1 + t • B) g = g + t • matrixCLM B g := by
    rw [matrixCLM_add, matrixCLM_one, matrixCLM_smul]
  have h3 : ‖g‖ - t * ‖matrixCLM B g‖ ≤ ‖g + t • matrixCLM B g‖ := by
    have := norm_sub_norm_le g (-(t • matrixCLM B g))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg ht0] at this
    exact this
  rw [h2]
  have h4 : t * ‖matrixCLM B g‖ ≤ ‖g‖ / 2 := by
    calc t * ‖matrixCLM B g‖ ≤ 1 * (Real.sqrt (frobeniusSq B) * ‖g‖) :=
          mul_le_mul ht1 h1 (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 / 2 * ‖g‖) := by gcongr
      _ = ‖g‖ / 2 := by ring
  linarith

theorem det_one_add_smul_ne_zero (B : Matrix ι ι ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hB : frobeniusSq B ≤ 1 / 4) : (1 + t • B).det ≠ 0 := by
  have hinj : Function.Injective (1 + t • B).mulVec := by
    intro v w hvw
    have h := norm_one_add_smul_ge B t ht0 ht1 hB (WithLp.toLp 2 (v - w))
    rw [matrixCLM_eq_mulVec] at h
    have h0 : (1 + t • B).mulVec ((WithLp.toLp 2 (v - w) : EuclideanSpace ℝ ι) : ι → ℝ) = 0 := by
      simp [Matrix.mulVec_sub, hvw]
    rw [h0] at h
    have h6 : ‖(WithLp.toLp 2 (v - w : ι → ℝ) : EuclideanSpace ℝ ι)‖ ≤ 0 := by
      have h7 : ‖(WithLp.toLp 2 (0 : ι → ℝ) : EuclideanSpace ℝ ι)‖ = 0 := by simp
      linarith
    have h5 : (WithLp.toLp 2 (v - w : ι → ℝ) : EuclideanSpace ℝ ι) = 0 := norm_le_zero_iff.mp h6
    exact sub_eq_zero.mp (by simpa using congrArg WithLp.ofLp h5)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero

theorem norm_inv_one_add_smul_le (B : Matrix ι ι ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hB : frobeniusSq B ≤ 1 / 4) (w : EuclideanSpace ℝ ι) :
    ‖matrixCLM (1 + t • B)⁻¹ w‖ ≤ 2 * ‖w‖ := by
  have hM : IsUnit (1 + t • B).det := (det_one_add_smul_ne_zero B t ht0 ht1 hB).isUnit
  have h := norm_one_add_smul_ge B t ht0 ht1 hB (matrixCLM (1 + t • B)⁻¹ w)
  rw [← matrixCLM_mul, Matrix.mul_nonsing_inv _ hM, matrixCLM_one] at h
  linarith

end Invertibility

section SecondOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With `X = (I + tB)⁻¹`, one has `XB = B - t (XB) B`. -/
theorem inv_mul_eq_sub (B : Matrix ι ι ℝ) (t : ℝ) (h : (1 + t • B).det ≠ 0) :
    (1 + t • B)⁻¹ * B = B - t • (((1 + t • B)⁻¹ * B) * B) := by
  have hM : IsUnit (1 + t • B).det := h.isUnit
  set X : Matrix ι ι ℝ := (1 + t • B)⁻¹ with hXdef
  have hX : X * (1 + t • B) = 1 := Matrix.nonsing_inv_mul _ hM
  have h1 : X = 1 - t • (X * B) := by
    have : X + t • (X * B) = 1 := by
      have := hX
      rwa [Matrix.mul_add, mul_one, Matrix.mul_smul] at this
    exact eq_sub_of_add_eq this
  calc X * B = (1 - t • (X * B)) * B := by rw [← h1]
    _ = B - t • ((X * B) * B) := by rw [Matrix.sub_mul, one_mul, Matrix.smul_mul]

/-- The derivative of `log det(I + tB) - t tr B + t² |B|_F²` is non-negative. -/
theorem trace_inv_mul_ge (B : Matrix ι ι ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hB : frobeniusSq B ≤ 1 / 4) :
    Matrix.trace B - 2 * t * frobeniusSq B ≤ Matrix.trace ((1 + t • B)⁻¹ * B) := by
  have hne := det_one_add_smul_ne_zero B t ht0 ht1 hB
  set P : Matrix ι ι ℝ := (1 + t • B)⁻¹ * B with hP
  have hid := inv_mul_eq_sub B t hne
  have htr : Matrix.trace P = Matrix.trace B - t * Matrix.trace (P * B) := by
    conv_lhs => rw [hP, hid]
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hPF : frobeniusSq P ≤ 2 ^ 2 * frobeniusSq B :=
    frobeniusSq_mul_le _ B 2 (norm_inv_one_add_smul_le B t ht0 ht1 hB)
  have hroot : Real.sqrt (frobeniusSq P) ≤ 2 * Real.sqrt (frobeniusSq B) := by
    calc Real.sqrt (frobeniusSq P) ≤ Real.sqrt (2 ^ 2 * frobeniusSq B) := Real.sqrt_le_sqrt hPF
      _ = 2 * Real.sqrt (frobeniusSq B) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have habs := abs_trace_mul_le P B
  have hsq : Real.sqrt (frobeniusSq B) * Real.sqrt (frobeniusSq B) = frobeniusSq B :=
    Real.mul_self_sqrt (frobeniusSq_nonneg B)
  have h2 : Matrix.trace (P * B) ≤ 2 * frobeniusSq B := by
    have := (le_abs_self _).trans habs
    nlinarith [Real.sqrt_nonneg (frobeniusSq B)]
  rw [htr]
  nlinarith

/-- Second-order lower bound for `log det(I + B)`, for every real matrix with `|B|_F² ≤ 1/4`. -/
theorem log_det_one_add_ge (B : Matrix ι ι ℝ) (hB : frobeniusSq B ≤ 1 / 4) :
    0 < (1 + B).det ∧ Matrix.trace B - frobeniusSq B ≤ Real.log (1 + B).det := by
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + t • B).det ≠ 0 :=
    fun t ht => det_one_add_smul_ne_zero B t ht.1 ht.2 hB
  have hder := fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => hasDerivAt_det_one_add_smul B t (hne t ht)
  have hcont : ContinuousOn (fun t : ℝ => (1 + t • B).det) (Set.Icc 0 1) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hg0 : (fun t : ℝ => (1 + t • B).det) 0 = 1 := by simp
  have hg1 : (fun t : ℝ => (1 + t • B).det) 1 = (1 + B).det := by simp
  have hpos : 0 < (1 + B).det := by
    by_contra hneg
    rw [not_lt] at hneg
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont
      (show (0 : ℝ) ∈ Set.Icc ((fun t : ℝ => (1 + t • B).det) 1) ((fun t : ℝ => (1 + t • B).det) 0) from
        ⟨by rw [hg1]; exact hneg, by rw [hg0]; exact zero_le_one⟩)
    exact hne t ht ht0
  refine ⟨hpos, ?_⟩
  set φ : ℝ → ℝ := fun t => Real.log (1 + t • B).det - t * Matrix.trace B + t ^ 2 * frobeniusSq B
    with hφ
  have hφder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ
      (Matrix.trace ((1 + t • B)⁻¹ * B) - Matrix.trace B + 2 * t * frobeniusSq B) t := by
    intro t ht
    have h1 := ((hder t ht).log (hne t ht)).sub ((hasDerivAt_id t).mul_const (Matrix.trace B))
    have h2 := h1.add ((hasDerivAt_pow 2 t).mul_const (frobeniusSq B))
    convert h2 using 1
    · funext x; simp [hφ]
    · have := hne t ht
      field_simp
      simp
      ring
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t ht => (hφder t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφder t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφder t (Set.Ioo_subset_Icc_self ht)).deriv]
      have := trace_inv_mul_ge B t ht.1.le ht.2.le hB
      linarith
  have h01 := hmono (Set.mem_Icc.2 ⟨le_rfl, zero_le_one⟩) (Set.mem_Icc.2 ⟨zero_le_one, le_rfl⟩)
    zero_le_one
  simp only [hφ] at h01
  simp at h01
  linarith

end SecondOrder

section Perturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem frobeniusSq_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    frobeniusSq (c • A) = c ^ 2 * frobeniusSq A := by
  unfold frobeniusSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- `I + cA` is invertible with `‖(I + cA)⁻¹‖ ≤ 1` when `A ⪰ 0` and `c ≥ 0`. -/
theorem norm_one_add_smul_posSemidef_ge {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (c : ℝ)
    (hc : 0 ≤ c) (g : EuclideanSpace ℝ ι) : ‖g‖ ≤ ‖matrixCLM (1 + c • A) g‖ := by
  have hinner : ‖g‖ ^ 2 ≤ ⟪matrixCLM (1 + c • A) g, g⟫ := by
    have hAg : 0 ≤ ⟪matrixCLM A g, g⟫ := by
      rw [matrixCLM_eq_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
      simpa [dotProduct_comm] using hA.dotProduct_mulVec_nonneg (g : ι → ℝ)
    rw [matrixCLM_add, matrixCLM_one, matrixCLM_smul, inner_add_left, inner_smul_left,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    nlinarith
  by_contra hlt
  rw [not_le] at hlt
  have hg : 0 < ‖g‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  have h2 : ⟪matrixCLM (1 + c • A) g, g⟫ < ‖g‖ * ‖g‖ :=
    (real_inner_le_norm (matrixCLM (1 + c • A) g) g).trans_lt (mul_lt_mul_of_pos_right hlt hg)
  nlinarith

theorem det_one_add_smul_posSemidef_pos {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (c : ℝ)
    (hc : 0 ≤ c) : 0 < (1 + c • A).det := by
  have hcA := hA.smul hc
  rw [det_one_add_eq_prod hcA.isHermitian]
  exact Finset.prod_pos fun i _ => by have := hcA.eigenvalues_nonneg i; positivity

/-- Combined second-order bound for `I + cA + N`. -/
theorem log_det_add_ge {A : Matrix ι ι ℝ} (N : Matrix ι ι ℝ) (hA : A.PosSemidef) (c : ℝ)
    (hc : 0 ≤ c) (hN : frobeniusSq N ≤ 1 / 4) :
    0 < (1 + c • A + N).det ∧
      c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2 + Matrix.trace N -
        c * Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq N) - frobeniusSq N ≤
        Real.log (1 + c • A + N).det := by
  set M : Matrix ι ι ℝ := 1 + c • A with hM
  have hMpos : 0 < M.det := det_one_add_smul_posSemidef_pos hA c hc
  have hMunit : IsUnit M.det := hMpos.ne'.isUnit
  set X : Matrix ι ι ℝ := M⁻¹ with hX
  have hXM : X * M = 1 := Matrix.nonsing_inv_mul _ hMunit
  have hMX : M * X = 1 := Matrix.mul_nonsing_inv _ hMunit
  have hXnorm : ∀ g : EuclideanSpace ℝ ι, ‖matrixCLM X g‖ ≤ 1 * ‖g‖ := by
    intro g
    have h := norm_one_add_smul_posSemidef_ge hA c hc (matrixCLM X g)
    rw [← hM, ← matrixCLM_mul, hMX, matrixCLM_one] at h
    linarith
  set B : Matrix ι ι ℝ := X * N with hB
  have hBF : frobeniusSq B ≤ frobeniusSq N := by
    have := frobeniusSq_mul_le X N 1 hXnorm
    simpa using this
  have hBF' : frobeniusSq B ≤ 1 / 4 := hBF.trans hN
  obtain ⟨hdet1, hlog1⟩ := log_det_one_add_ge B hBF'
  have hfac : (M + N).det = M.det * (1 + B).det := by
    rw [← Matrix.det_mul, mul_add, mul_one, hB, ← mul_assoc, hMX, one_mul]
  have hMNpos : 0 < (M + N).det := by rw [hfac]; exact mul_pos hMpos hdet1
  refine ⟨hMNpos, ?_⟩
  have hlogsplit : Real.log (M + N).det = Real.log M.det + Real.log (1 + B).det := by
    rw [hfac, Real.log_mul hMpos.ne' hdet1.ne']
  have hlogM : c * Matrix.trace A - c ^ 2 * frobeniusSq A / 2 ≤ Real.log M.det := by
    have := log_det_one_add_ge_of_posSemidef (hA.smul hc)
    rw [Matrix.trace_smul, frobeniusSq_smul, smul_eq_mul] at this
    exact this
  -- trace of `X N`
  have hXid : X = 1 - c • (X * A) := by
    have : X + c • (X * A) = 1 := by
      have := hXM
      rwa [hM, Matrix.mul_add, mul_one, Matrix.mul_smul] at this
    exact eq_sub_of_add_eq this
  have htrB : Matrix.trace B = Matrix.trace N - c * Matrix.trace ((X * A) * N) := by
    rw [hB]
    conv_lhs => rw [hXid]
    rw [Matrix.sub_mul, one_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hXAF : frobeniusSq (X * A) ≤ frobeniusSq A := by
    have := frobeniusSq_mul_le X A 1 hXnorm
    simpa using this
  have habs := abs_trace_mul_le (X * A) N
  have hroot : Real.sqrt (frobeniusSq (X * A)) ≤ Real.sqrt (frobeniusSq A) :=
    Real.sqrt_le_sqrt hXAF
  have h2 : Matrix.trace ((X * A) * N) ≤ Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq N) :=
    (le_abs_self _).trans (habs.trans
      (mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)))
  rw [hlogsplit]
  have hc2 : c * Matrix.trace ((X * A) * N) ≤
      c * (Real.sqrt (frobeniusSq A) * Real.sqrt (frobeniusSq N)) :=
    mul_le_mul_of_nonneg_left h2 hc
  nlinarith

end Perturbation

end SqrtDiffusion.Posterior
