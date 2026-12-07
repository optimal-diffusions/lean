import SqrtDiffusion.Predictor.Lagrange
import SqrtDiffusion.Predictor.CosineOrthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# The actual Lobatto interpolant's Chebyshev coefficients

The DCT-I map uses a half-weight at each sample endpoint and a separate
half-weight at each endpoint mode. It is a finite linear map of the stored
nodal array. All bounds are in the given vector norm, with no dimension factor.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace SqrtDiffusion.Predictor

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chebyshev basis values at the ascending standard Lobatto nodes. -/
def lobattoChebyshevValue (N : ℕ) (r j : Fin (N + 1)) : ℝ :=
  (Chebyshev.T ℝ (r : ℕ)).eval (-Real.cos ((j : ℝ) * Real.pi / N))

theorem lobattoChebyshevValue_eq (r j : Fin (N + 1)) :
    lobattoChebyshevValue N r j = (-1 : ℝ) ^ (r : ℕ) * lobattoCosine N r j := by
  rw [lobattoChebyshevValue, Chebyshev.T_eval_neg, Int.cast_negOnePow,
    zpow_natCast, Chebyshev.T_real_cos]
  congr 1
  dsimp [lobattoCosine]
  congr 1
  push_cast
  ring

private theorem lobattoChebyshevValue_mul (r i j : Fin (N + 1)) :
    lobattoChebyshevValue N r i * lobattoChebyshevValue N r j =
      lobattoCosine N i r * lobattoCosine N j r := by
  rw [lobattoChebyshevValue_eq, lobattoChebyshevValue_eq]
  have hs : ((-1 : ℝ) ^ (r : ℕ)) * ((-1 : ℝ) ^ (r : ℕ)) = 1 := by
    rw [← mul_pow]
    norm_num
  have hc (p q : Fin (N + 1)) : lobattoCosine N p q = lobattoCosine N q p := by
    dsimp [lobattoCosine]
    rw [mul_comm (p : ℝ) (q : ℝ)]
  rw [hc r i, hc r j]
  calc
    _ = (((-1 : ℝ) ^ (r : ℕ)) * ((-1 : ℝ) ^ (r : ℕ))) *
        (lobattoCosine N i r * lobattoCosine N j r) := by ring
    _ = _ := by rw [hs, one_mul]

/-- The inverse DCT kernel on the ordered nodes, including the highest mode. -/
theorem lobattoChebyshev_kernel {N : ℕ} (hN : 0 < N) (i j : Fin (N + 1)) :
    (2 / N * lobattoSampleWeight N j) *
      (∑ r, lobattoModeWeight N r *
        lobattoChebyshevValue N r i * lobattoChebyshevValue N r j) =
      if i = j then 1 else 0 := by
  have h := lobattoCosine_orthogonality hN j i
  convert h using 1
  · congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_assoc, lobattoChebyshevValue_mul]
    dsimp [lobattoModeWeight, lobattoSampleWeight]
    ring
  · simp [eq_comm]

/-- The normalized panel coordinate in the manuscript's Chebyshev expansion. -/
def panelCoordinate (a b u : ℝ) : ℝ := 2 * (u - a) / (b - a) - 1

/-- A scalar polynomial representing that exact affine panel coordinate. -/
def panelCoordinatePolynomial (a b : ℝ) : Polynomial ℝ :=
  C (2 / (b - a)) * X + C (-2 * a / (b - a) - 1)

@[simp]
theorem panelCoordinatePolynomial_eval (a b u : ℝ) :
    (panelCoordinatePolynomial a b).eval u = panelCoordinate a b u := by
  simp [panelCoordinatePolynomial, panelCoordinate]
  ring

theorem panelCoordinate_lobattoNode (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (j : Fin (N + 1)) :
    panelCoordinate a b (lobattoNode (N + 1) (by omega) a b j) =
      -Real.cos ((j : ℝ) * Real.pi / N) := by
  have hn : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  simp only [panelCoordinate, lobattoNode, Nat.add_sub_cancel]
  field_simp
  ring

/-- The actual DCT-I coefficient, as a finite sum of stored nodal vectors. -/
def lobattoChebyshevCoefficient (N : ℕ) (v : Fin (N + 1) → E)
    (r : Fin (N + 1)) : E :=
  (2 / N * lobattoModeWeight N r) •
    ∑ j, (lobattoSampleWeight N j * lobattoChebyshevValue N r j) • v j

/-- Evaluation of a finite Chebyshev expansion in the manuscript coordinate. -/
def chebyshevReconstruct (a b : ℝ) (c : Fin (N + 1) → E) (u : ℝ) : E :=
  ∑ r : Fin (N + 1), (Chebyshev.T ℝ (r : ℕ)).eval (panelCoordinate a b u) • c r

/-- Scalar polynomial for one cardinal column of the inverse DCT. -/
def dctCardinalPolynomial (N : ℕ) (a b : ℝ) (j : Fin (N + 1)) : Polynomial ℝ :=
  ∑ r : Fin (N + 1),
    (2 / N * lobattoModeWeight N r * lobattoSampleWeight N j *
      lobattoChebyshevValue N r j) •
      (Chebyshev.T ℝ (r : ℕ)).comp (panelCoordinatePolynomial a b)

private theorem panelCoordinatePolynomial_natDegree_le (a b : ℝ) :
    (panelCoordinatePolynomial a b).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact Polynomial.natDegree_mul_le.trans (by simp only [natDegree_C, natDegree_X]; omega)
  · simp only [natDegree_C]
    omega

private theorem panelChebyshev_degree_lt (a b : ℝ) (r : Fin (N + 1)) :
    ((Chebyshev.T ℝ (r : ℕ)).comp (panelCoordinatePolynomial a b)).degree <
      ((N + 1 : ℕ) : WithBot ℕ) := by
  apply Polynomial.degree_le_natDegree.trans_lt
  norm_cast
  rw [natDegree_comp, Chebyshev.natDegree_T, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left r.val (panelCoordinatePolynomial_natDegree_le a b)).trans_lt
    (by simpa using r.isLt)

/-- Each DCT cardinal column has degree strictly below the number of nodes. -/
theorem dctCardinalPolynomial_degree_lt (a b : ℝ) (j : Fin (N + 1)) :
    (dctCardinalPolynomial N a b j).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
  apply (Polynomial.degree_sum_le _ _).trans_lt
  rw [Finset.sup_lt_iff]
  · intro r _
    exact (Polynomial.degree_smul_le _ _).trans_lt (panelChebyshev_degree_lt a b r)
  · exact WithBot.bot_lt_coe _

/-- Evaluation of the inverse DCT cardinal column at a concrete stored node. -/
theorem dctCardinalPolynomial_at_node (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (i j : Fin (N + 1)) :
    (dctCardinalPolynomial N a b j).eval (lobattoNode (N + 1) (by omega) a b i) =
      if i = j then 1 else 0 := by
  simp only [dctCardinalPolynomial, eval_finsetSum, eval_smul, smul_eq_mul,
    eval_comp, panelCoordinatePolynomial_eval, panelCoordinate_lobattoNode hN hab,
    ]
  rw [← lobattoChebyshev_kernel hN i j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  dsimp [lobattoChebyshevValue]
  ring


/-- The inverse DCT constructs the same cardinal polynomial as Lagrange interpolation. -/
theorem dctCardinalPolynomial_eq_basis (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (j : Fin (N + 1)) :
    dctCardinalPolynomial N a b j =
      Lagrange.basis Finset.univ (lobattoNode (N + 1) (by omega) a b) j := by
  have hinj := lobattoNode_injective (J := N + 1) (by omega) a b hab
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj.injOn
  · simpa using dctCardinalPolynomial_degree_lt a b j
  · rw [Lagrange.degree_basis hinj.injOn (Finset.mem_univ j)]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    exact_mod_cast Nat.lt_succ_self N
  · intro i _
    rw [dctCardinalPolynomial_at_node hN hab]
    change (if i = j then (1 : ℝ) else 0) =
      lagrangeWeight (lobattoNode (N + 1) (by omega) a b) j
        (lobattoNode (N + 1) (by omega) a b i)
    rw [lagrangeWeight_at_node _ hinj]
    simp [eq_comm]

private theorem chebyshevReconstruct_eq_cardinal_sum (a b u : ℝ)
    (v : Fin (N + 1) → E) :
    chebyshevReconstruct a b (lobattoChebyshevCoefficient N v) u =
      ∑ j, (dctCardinalPolynomial N a b j).eval u • v j := by
  simp only [chebyshevReconstruct, lobattoChebyshevCoefficient, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [dctCardinalPolynomial, eval_finsetSum, eval_smul, smul_eq_mul,
    eval_comp, panelCoordinatePolynomial_eval, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ring

/-- DCT-I exactly reconstructs the existing computed vector interpolant on the whole real line. -/
theorem lobattoInterpolate_eq_chebyshev (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (v : Fin (N + 1) → E) (u : ℝ) :
    lobattoInterpolate (by omega : 2 ≤ N + 1) a b v u =
      chebyshevReconstruct a b (lobattoChebyshevCoefficient N v) u := by
  rw [chebyshevReconstruct_eq_cardinal_sum]
  simp only [dctCardinalPolynomial_eq_basis hN hab, lobattoInterpolate,
    vectorInterpolate, lagrangeWeight]

/-- The computed coefficients are additive in the stored nodal array. -/
theorem lobattoChebyshevCoefficient_add (v w : Fin (N + 1) → E) :
    lobattoChebyshevCoefficient N (v + w) =
      lobattoChebyshevCoefficient N v + lobattoChebyshevCoefficient N w := by
  ext r
  simp [lobattoChebyshevCoefficient, smul_add, Finset.sum_add_distrib]

/-- The computed coefficients commute with scalar multiplication. -/
theorem lobattoChebyshevCoefficient_smul (c : ℝ) (v : Fin (N + 1) → E) :
    lobattoChebyshevCoefficient N (c • v) = c • lobattoChebyshevCoefficient N v := by
  ext r
  simp [lobattoChebyshevCoefficient, Finset.smul_sum, smul_smul, mul_comm, mul_left_comm, mul_assoc]

/-- This is the finite linear coefficient map used by the auxiliary-point construction. -/
def lobattoChebyshevCoefficientLinear (N : ℕ) :
    (Fin (N + 1) → E) →ₗ[ℝ] (Fin (N + 1) → E) where
  toFun := lobattoChebyshevCoefficient N
  map_add' := lobattoChebyshevCoefficient_add
  map_smul' := lobattoChebyshevCoefficient_smul

/-- Applying a real-linear map to the data commutes with computing its coefficients. -/
theorem map_lobattoChebyshevCoefficient {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ℓ : E →ₗ[ℝ] F) (v : Fin (N + 1) → E) (r : Fin (N + 1)) :
    ℓ (lobattoChebyshevCoefficient N v r) =
      lobattoChebyshevCoefficient N (fun j => ℓ (v j)) r := by
  simp [lobattoChebyshevCoefficient, map_sum]

theorem lobattoSampleWeight_nonneg (N : ℕ) (j : Fin (N + 1)) :
    0 ≤ lobattoSampleWeight N j := by
  unfold lobattoSampleWeight
  split_ifs <;> norm_num

theorem lobattoModeWeight_nonneg (N : ℕ) (r : Fin (N + 1)) :
    0 ≤ lobattoModeWeight N r := lobattoSampleWeight_nonneg N r

theorem lobattoModeWeight_le_one (N : ℕ) (r : Fin (N + 1)) :
    lobattoModeWeight N r ≤ 1 := by
  unfold lobattoModeWeight
  split_ifs <;> norm_num

theorem abs_lobattoChebyshevValue_le_one (r j : Fin (N + 1)) :
    |lobattoChebyshevValue N r j| ≤ 1 := by
  apply Chebyshev.abs_eval_T_real_le_one
  simpa only [abs_neg] using Real.abs_cos_le_one ((j : ℝ) * Real.pi / N)

/-- A dimension-free coefficient estimate with both endpoint modes correctly normalized. -/
theorem norm_lobattoChebyshevCoefficient_le_of_le (hN : 0 < N)
    (v : Fin (N + 1) → E) (M : ℝ) (hv : ∀ j, ‖v j‖ ≤ M)
    (r : Fin (N + 1)) :
    ‖lobattoChebyshevCoefficient N v r‖ ≤ 2 * lobattoModeWeight N r * M := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 ≤ 2 / (N : ℝ) * lobattoModeWeight N r :=
    mul_nonneg (by positivity) (lobattoModeWeight_nonneg N r)
  rw [lobattoChebyshevCoefficient, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  calc
    _ ≤ (2 / N * lobattoModeWeight N r) *
        (∑ j, lobattoSampleWeight N j * M) := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (lobattoSampleWeight_nonneg N j), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (lobattoSampleWeight_nonneg N j)
      exact (mul_le_mul (abs_lobattoChebyshevValue_le_one r j) (hv j)
        (norm_nonneg _) (by norm_num)).trans_eq (one_mul M)
    _ = 2 * lobattoModeWeight N r * M := by
      rw [← Finset.sum_mul, sum_lobattoSampleWeight hN]
      field_simp

/-- The finite Pi norm is the maximum nodal norm; no coordinate count appears. -/
theorem norm_lobattoChebyshevCoefficient_le (hN : 0 < N)
    (v : Fin (N + 1) → E) (r : Fin (N + 1)) :
    ‖lobattoChebyshevCoefficient N v r‖ ≤ 2 * lobattoModeWeight N r * ‖v‖ :=
  norm_lobattoChebyshevCoefficient_le_of_le hN v ‖v‖ (norm_le_pi_norm v) r

/-- The uniform coefficient bound used in the source's direct nodal operator estimate. -/
theorem norm_lobattoChebyshevCoefficient_le_two (hN : 0 < N)
    (v : Fin (N + 1) → E) (r : Fin (N + 1)) :
    ‖lobattoChebyshevCoefficient N v r‖ ≤ 2 * ‖v‖ := by
  apply (norm_lobattoChebyshevCoefficient_le hN v r).trans
  have := lobattoModeWeight_le_one N r
  nlinarith [norm_nonneg v]


/-- Both exceptional endpoint modes have the sharper unit nodal-norm bound. -/
theorem norm_lobattoChebyshevCoefficient_endpoint_le (hN : 0 < N)
    (v : Fin (N + 1) → E) (r : Fin (N + 1)) (hr : r = 0 ∨ r = Fin.last N) :
    ‖lobattoChebyshevCoefficient N v r‖ ≤ ‖v‖ := by
  simpa [lobattoModeWeight, hr] using norm_lobattoChebyshevCoefficient_le hN v r

/-- The constant coefficient is the endpoint-weighted nodal average. -/
theorem lobattoChebyshevCoefficient_first (v : Fin (N + 1) → E) :
    lobattoChebyshevCoefficient N v 0 =
      (1 / N : ℝ) • ∑ j, lobattoSampleWeight N j • v j := by
  simp only [lobattoChebyshevCoefficient, lobattoModeWeight, true_or, ↓reduceIte,
    lobattoChebyshevValue, Fin.val_zero, Nat.cast_zero, Chebyshev.T_zero, eval_one,
    mul_one]
  congr 1
  ring

/-- The highest coefficient has the same half-mode factor for even and odd degrees.
The sign `(-1)^(N+j)` comes from the source's ascending, rather than descending, nodes. -/
theorem lobattoChebyshevCoefficient_last (hN : 0 < N) (v : Fin (N + 1) → E) :
    lobattoChebyshevCoefficient N v (Fin.last N) =
      (1 / N : ℝ) • ∑ j, (lobattoSampleWeight N j * (-1 : ℝ) ^ (N + j.val)) • v j := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hv (j : Fin (N + 1)) : lobattoChebyshevValue N (Fin.last N) j =
      (-1 : ℝ) ^ (N + j.val) := by
    rw [lobattoChebyshevValue_eq]
    simp only [lobattoCosine, Fin.val_last]
    rw [show (N : ℝ) * j * Real.pi / N = (j : ℝ) * Real.pi by field_simp,
      Real.cos_nat_mul_pi, pow_add]
  simp only [lobattoChebyshevCoefficient, lobattoModeWeight, or_true, ↓reduceIte, hv]
  congr 1
  ring

/-- Explicit smallest-grid normalization: the constant coefficient is the average. -/
theorem lobattoChebyshevCoefficient_two_first (v : Fin 2 → E) :
    lobattoChebyshevCoefficient 1 v 0 = (1 / 2 : ℝ) • v 0 + (1 / 2 : ℝ) • v 1 := by
  rw [lobattoChebyshevCoefficient_first]
  simp [Fin.sum_univ_two, lobattoSampleWeight]

/-- Explicit smallest-grid normalization: the linear coefficient follows the ascending nodes. -/
theorem lobattoChebyshevCoefficient_two_last (v : Fin 2 → E) :
    lobattoChebyshevCoefficient 1 v 1 = (-(1 / 2) : ℝ) • v 0 + (1 / 2 : ℝ) • v 1 := by
  simpa [Fin.sum_univ_two, lobattoSampleWeight] using
    lobattoChebyshevCoefficient_last (N := 1) (by omega) v

/-- The highest coefficient for the first even degree, with the endpoint factor checked. -/
theorem lobattoChebyshevCoefficient_three_last (v : Fin 3 → E) :
    lobattoChebyshevCoefficient 2 v 2 =
      (1 / 4 : ℝ) • v 0 + (-(1 / 2) : ℝ) • v 1 + (1 / 4 : ℝ) • v 2 := by
  have h := lobattoChebyshevCoefficient_last (N := 2) (by omega) v
  norm_num [Fin.sum_univ_succ, lobattoSampleWeight, Fin.succ_zero_eq_one,
    Finset.smul_sum, smul_add, smul_smul] at h
  simpa [add_assoc] using h

/-- The highest coefficient for the next odd degree, with the same endpoint factor. -/
theorem lobattoChebyshevCoefficient_four_last (v : Fin 4 → E) :
    lobattoChebyshevCoefficient 3 v 3 =
      (-(1 / 6) : ℝ) • v 0 + (1 / 3 : ℝ) • v 1 +
        (-(1 / 3) : ℝ) • v 2 + (1 / 6 : ℝ) • v 3 := by
  have h := lobattoChebyshevCoefficient_last (N := 3) (by omega) v
  norm_num [Fin.sum_univ_succ, lobattoSampleWeight, Fin.succ_zero_eq_one,
    Finset.smul_sum, smul_add, smul_smul] at h
  simpa [add_assoc] using h

/-- A real point of the panel has standard coordinate in `[-1,1]`. -/
theorem abs_panelCoordinate_le_one {a b u : ℝ} (hab : a < b) (hu : u ∈ Set.Icc a b) :
    |panelCoordinate a b u| ≤ 1 := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hl : 0 ≤ 2 * (u - a) / (b - a) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.1)) hd.le
  have hh : 2 * (u - a) / (b - a) ≤ 2 := by
    apply (div_le_iff₀ hd).mpr
    linarith [hu.2]
  exact abs_le.mpr ⟨by dsimp [panelCoordinate]; linarith,
    by dsimp [panelCoordinate]; linarith⟩

/-- An explicit interim `2N` bound for the actual interpolant. This is not the
source's logarithmic Lebesgue estimate, which remains a separate obligation. -/
theorem norm_lobattoInterpolate_le_two_degree (hN : 0 < N) {a b u : ℝ}
    (hab : a < b) (hu : u ∈ Set.Icc a b) (v : Fin (N + 1) → E) :
    ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v u‖ ≤ 2 * N * ‖v‖ := by
  rw [lobattoInterpolate_eq_chebyshev hN hab]
  calc
    _ ≤ ∑ r : Fin (N + 1),
        ‖(Chebyshev.T ℝ (r : ℕ)).eval (panelCoordinate a b u) •
          lobattoChebyshevCoefficient N v r‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin (N + 1), 2 * lobattoModeWeight N r * ‖v‖ := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul
        (Chebyshev.abs_eval_T_real_le_one _ (abs_panelCoordinate_le_one hab hu))
        (norm_lobattoChebyshevCoefficient_le hN v r) (norm_nonneg _)
        (by norm_num)).trans_eq (one_mul _)
    _ = 2 * N * ‖v‖ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      change 2 * (∑ r : Fin (N + 1), lobattoSampleWeight N r) * ‖v‖ = _
      rw [sum_lobattoSampleWeight hN]

end SqrtDiffusion.Predictor
