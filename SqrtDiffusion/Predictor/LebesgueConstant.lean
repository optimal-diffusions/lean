import SqrtDiffusion.Predictor.ChebyshevCoefficients
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A logarithmic bound for the Chebyshev–Lobatto Lebesgue constant

For the actual ordered Chebyshev–Lobatto nodes `lobattoNode (N + 1) _ a b` we prove

`lagrangeFactor x u = ∑_j |ℓ_j(u)| ≤ 4 + 2 H_N ≤ 6 + 2 log N`

for every `u ∈ [a, b]`, where `H_N` is the harmonic number. The sharp constant is
`(2/π) log N + 1` (Ehlich–Zeller, Brutman; cited as [Chen et al., Proposition B.1] in the
manuscript); the bound proved here is weaker in the constant and has the same logarithmic
growth.

The proof is elementary. In the DCT-I representation of the cardinal functions
(`dctCardinalPolynomial_eq_basis`), with `u` having panel coordinate `-cos θ`,

`ℓ_j(u) = (w_j / N) (D_N(θ - jπ/N) + D_N(θ + jπ/N))`,
`D_N(α) = ∑_{r=0}^N w_r cos (r α)`,

where `w_r` are the endpoint half-weights. The trapezoidal Dirichlet kernel has the closed
form `2 sin(α/2) D_N(α) = sin(Nα) cos(α/2)`, hence `|D_N| ≤ min(N, 1/(2|sin(α/2)|))`.
Jordan's inequality gives `|sin(α/2)| ≥ |α|/π` for `|α| ≤ π`, and a count of the nodes
at each distance from `θ` yields a harmonic sum.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace SqrtDiffusion.Predictor

/-- The trapezoidal Dirichlet kernel `D_N(α) = ∑_{r=0}^N w_r cos (r α)` with the endpoint
half-weights of DCT-I. -/
def lobattoDirichlet (N : ℕ) (α : ℝ) : ℝ :=
  ∑ r : Fin (N + 1), lobattoModeWeight N r * Real.cos ((r : ℕ) * α)

theorem abs_lobattoDirichlet_le {N : ℕ} (hN : 0 < N) (α : ℝ) :
    |lobattoDirichlet N α| ≤ N := by
  unfold lobattoDirichlet
  calc |∑ r : Fin (N + 1), lobattoModeWeight N r * Real.cos ((r : ℕ) * α)|
      ≤ ∑ r : Fin (N + 1), |lobattoModeWeight N r * Real.cos ((r : ℕ) * α)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin (N + 1), lobattoModeWeight N r := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, abs_of_nonneg (lobattoModeWeight_nonneg N r)]
        calc _ ≤ lobattoModeWeight N r * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (lobattoModeWeight_nonneg N r)
          _ = _ := mul_one _
    _ = N := sum_lobattoSampleWeight hN

theorem lobattoDirichlet_eq_sum_range {N : ℕ} (hN : 0 < N) (α : ℝ) :
    lobattoDirichlet N α =
      (∑ r ∈ Finset.range (N + 1), Real.cos ((r : ℕ) * α)) - (1 + Real.cos (N * α)) / 2 := by
  have h := sum_lobattoSampleWeight_mul hN (fun r : Fin (N + 1) => Real.cos ((r : ℕ) * α))
  have hr : ∀ r : Fin (N + 1), lobattoModeWeight N r = lobattoSampleWeight N r := fun r => rfl
  unfold lobattoDirichlet
  simp only [hr]
  rw [h, Fin.sum_univ_eq_sum_range (fun r : ℕ => Real.cos ((r : ℕ) * α))]
  simp

private theorem sine_mul_trapezoidal_cosine (N : ℕ) (a : ℝ) :
    2 * Real.sin (a / 2) *
      ((∑ j ∈ Finset.range (N + 1), Real.cos (a * j)) -
        (1 + Real.cos (a * N)) / 2) =
      Real.sin (N * a) * Real.cos (a / 2) := by
  have hsum := Real.sin_mul_sum_cos N a 0
  simp only [add_zero] at hsum
  have htrig := Real.two_mul_sin_mul_cos (N * a / 2) ((N - 1) * a / 2)
  have harg1 : N * a / 2 - (N - 1) * a / 2 = a / 2 := by ring
  have harg2 : N * a / 2 + (N - 1) * a / 2 = N * a - a / 2 := by ring
  rw [harg1, harg2, Real.sin_sub] at htrig
  rw [Finset.sum_range_succ]
  rw [mul_comm a (N : ℝ)]
  nlinarith [htrig]

/-- Closed form of the trapezoidal Dirichlet kernel
(`2 sin(α/2) D_N(α) = sin(Nα) cos(α/2)`); the same trigonometric telescoping as in
`CosineOrthogonality`. -/
theorem two_mul_sin_half_mul_lobattoDirichlet {N : ℕ} (hN : 0 < N) (α : ℝ) :
    2 * Real.sin (α / 2) * lobattoDirichlet N α = Real.sin (N * α) * Real.cos (α / 2) := by
  rw [lobattoDirichlet_eq_sum_range hN]
  have h := sine_mul_trapezoidal_cosine N α
  have hc : ∀ j : ℕ, Real.cos ((j : ℝ) * α) = Real.cos (α * j) := fun j => by rw [mul_comm]
  simp only [hc, mul_comm (N : ℝ) α] at h ⊢
  exact h

theorem abs_lobattoDirichlet_le_inv {N : ℕ} (hN : 0 < N) {α : ℝ}
    (hs : Real.sin (α / 2) ≠ 0) : |lobattoDirichlet N α| ≤ 1 / (2 * |Real.sin (α / 2)|) := by
  have h := two_mul_sin_half_mul_lobattoDirichlet hN α
  have hpos : 0 < 2 * |Real.sin (α / 2)| := by positivity
  rw [le_div_iff₀ hpos]
  have h1 : |2 * Real.sin (α / 2) * lobattoDirichlet N α| ≤ 1 := by
    rw [h, abs_mul]
    calc |Real.sin (N * α)| * |Real.cos (α / 2)| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [abs_mul, abs_mul, abs_two] at h1
  linarith

theorem lobattoDirichlet_two_pi_sub (N : ℕ) (α : ℝ) :
    lobattoDirichlet N (2 * Real.pi - α) = lobattoDirichlet N α := by
  unfold lobattoDirichlet
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_sub, Real.cos_nat_mul_two_pi_sub]

/-- Jordan's inequality in the form `|δ|/π ≤ |sin(δ/2)|` for `|δ| ≤ π`. -/
theorem abs_div_pi_le_abs_sin_half {δ : ℝ} (h : |δ| ≤ Real.pi) :
    |δ| / Real.pi ≤ |Real.sin (δ / 2)| := by
  have hπ := Real.pi_pos
  rcases le_total 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ] at h ⊢
    have := Real.mul_le_sin (x := δ / 2) (by positivity) (by linarith)
    have h2 : |Real.sin (δ / 2)| = Real.sin (δ / 2) :=
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
    rw [h2]
    calc δ / Real.pi = 2 / Real.pi * (δ / 2) := by field_simp
      _ ≤ _ := this
  · rw [abs_of_nonpos hδ] at h ⊢
    have := Real.mul_le_sin (x := -δ / 2) (by linarith) (by linarith)
    have h2 : |Real.sin (δ / 2)| = Real.sin (-δ / 2) := by
      rw [← abs_neg, ← Real.sin_neg, show -(δ / 2) = -δ / 2 by ring]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    rw [h2]
    calc -δ / Real.pi = 2 / Real.pi * (-δ / 2) := by field_simp
      _ ≤ _ := this

/-- The harmonic-sum weights: `1` at distance `0` and `1/(2k)` at distance `k`. -/
def distanceWeight (k : ℕ) : ℝ := if k = 0 then 1 else 1 / (2 * k)

theorem distanceWeight_nonneg (k : ℕ) : 0 ≤ distanceWeight k := by
  unfold distanceWeight; split_ifs <;> positivity

/-- **Pointwise kernel bound.** If `|y| ≤ N` and `k ≤ |y|` for a natural number `k`, then
`|D_N(π y / N)| ≤ N · distanceWeight k`. -/
theorem abs_lobattoDirichlet_le_distanceWeight {N : ℕ} (hN : 0 < N) {y : ℝ} (hy : |y| ≤ N)
    {k : ℕ} (hk : (k : ℝ) ≤ |y|) :
    |lobattoDirichlet N (Real.pi * y / N)| ≤ N * distanceWeight k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hk0 : k = 0
  · simp only [distanceWeight, hk0, ↓reduceIte, mul_one]
    exact abs_lobattoDirichlet_le hN _
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    have hπ := Real.pi_pos
    have hδ : |Real.pi * y / N| ≤ Real.pi := by
      rw [abs_div, abs_mul, abs_of_pos hπ, abs_of_pos hNr, div_le_iff₀ hNr]
      nlinarith
    have habs : |Real.pi * y / N| / Real.pi = |y| / N := by
      rw [abs_div, abs_mul, abs_of_pos hπ, abs_of_pos hNr]; field_simp
    have hjordan := abs_div_pi_le_abs_sin_half hδ
    rw [habs] at hjordan
    have hs_pos : 0 < |Real.sin (Real.pi * y / N / 2)| :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < k / N) ((div_le_div_of_nonneg_right hk hNr.le).trans
        hjordan)
    have hs : Real.sin (Real.pi * y / N / 2) ≠ 0 := fun h => by
      rw [h, abs_zero] at hs_pos; exact lt_irrefl _ hs_pos
    refine (abs_lobattoDirichlet_le_inv hN hs).trans ?_
    simp only [distanceWeight, hk0, ↓reduceIte]
    have hkN : (k : ℝ) / N ≤ |Real.sin (Real.pi * y / N / 2)| :=
      (div_le_div_of_nonneg_right hk hNr.le).trans hjordan
    have hkpos : (0 : ℝ) < k := by linarith
    calc 1 / (2 * |Real.sin (Real.pi * y / N / 2)|) ≤ 1 / (2 * (k / N)) := by
          apply one_div_le_one_div_of_le (by positivity)
          linarith
      _ = N * (1 / (2 * k)) := by field_simp

/-- Kernel bound on the full period: for `0 ≤ y ≤ 2N`, `k₁ ≤ y` and `k₂ ≤ 2N - y`. -/
theorem abs_lobattoDirichlet_le_two_distanceWeight {N : ℕ} (hN : 0 < N) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 2 * N) {k₁ k₂ : ℕ} (h₁ : (k₁ : ℝ) ≤ y) (h₂ : (k₂ : ℝ) ≤ 2 * N - y) :
    |lobattoDirichlet N (Real.pi * y / N)| ≤ N * (distanceWeight k₁ + distanceWeight k₂) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have g1 := distanceWeight_nonneg k₁
  have g2 := distanceWeight_nonneg k₂
  rcases le_or_gt y N with hyN | hyN
  · have := abs_lobattoDirichlet_le_distanceWeight hN (y := y) (by rwa [abs_of_nonneg hy0])
      (k := k₁) (by rwa [abs_of_nonneg hy0])
    nlinarith
  ·
    have hy' : |2 * (N : ℝ) - y| ≤ N := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have := abs_lobattoDirichlet_le_distanceWeight hN hy' (k := k₂)
      (by rwa [abs_of_nonneg (by linarith)])
    have heq : Real.pi * y / N = 2 * Real.pi - Real.pi * (2 * N - y) / N := by
      field_simp; ring
    rw [heq, lobattoDirichlet_two_pi_sub]
    nlinarith

/-! ### The cardinal functions in terms of `D_N` -/

/-- The Lagrange cardinal weight of the Lobatto nodes at the point of panel coordinate
`-cos θ`: `ℓ_j = (w_j / N) (D_N(θ - jπ/N) + D_N(θ + jπ/N))`. -/
theorem lagrangeWeight_lobatto_eq {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    (j : Fin (N + 1)) {u θ : ℝ} (hθ : panelCoordinate a b u = -Real.cos θ) :
    lagrangeWeight (lobattoNode (N + 1) (by omega) a b) j u =
      lobattoSampleWeight N j / N *
        (lobattoDirichlet N (θ - Real.pi * j / N) +
          lobattoDirichlet N (θ + Real.pi * j / N)) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [lagrangeWeight, ← dctCardinalPolynomial_eq_basis hN hab j]
  simp only [dctCardinalPolynomial, eval_finsetSum, eval_smul, smul_eq_mul, eval_comp,
    panelCoordinatePolynomial_eval, hθ]
  unfold lobattoDirichlet
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [lobattoChebyshevValue_eq, Chebyshev.T_eval_neg, Int.cast_negOnePow, zpow_natCast]
  have hT : (Chebyshev.T ℝ ((r : ℕ) : ℤ)).eval (Real.cos θ) = Real.cos ((r : ℕ) * θ) := by
    rw [Chebyshev.T_real_cos]; simp
  rw [hT]
  have hs : ((-1 : ℝ) ^ (r : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e1 : Real.cos ((r : ℕ) * (θ - Real.pi * j / N)) =
      Real.cos ((r : ℕ) * θ) * Real.cos ((r : ℕ) * j * Real.pi / N) +
        Real.sin ((r : ℕ) * θ) * Real.sin ((r : ℕ) * j * Real.pi / N) := by
    rw [← Real.cos_sub]; congr 1; ring
  have e2 : Real.cos ((r : ℕ) * (θ + Real.pi * j / N)) =
      Real.cos ((r : ℕ) * θ) * Real.cos ((r : ℕ) * j * Real.pi / N) -
        Real.sin ((r : ℕ) * θ) * Real.sin ((r : ℕ) * j * Real.pi / N) := by
    rw [← Real.cos_add]; congr 1; ring
  rw [e1, e2]
  unfold lobattoCosine
  field_simp
  rw [hs]
  ring

/-! ### The harmonic sums -/

theorem sum_range_distanceWeight (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), distanceWeight k = 1 + (harmonic N : ℝ) / 2 := by
  rw [Finset.sum_range_succ']
  have hh : (harmonic N : ℝ) = ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ)⁻¹ := by
    simp [harmonic]
  rw [hh, Finset.sum_div]
  simp only [distanceWeight, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    ↓reduceIte]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  field_simp

theorem sum_range_distanceWeight_le {N n : ℕ} (hn : n ≤ N + 1) :
    ∑ k ∈ Finset.range n, distanceWeight k ≤ 1 + (harmonic N : ℝ) / 2 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (fun _ _ _ => distanceWeight_nonneg _)).trans_eq (sum_range_distanceWeight N)

/-- The nodes below `θ`-position `t` and those above it, counted by distance. -/
theorem sum_abs_lobattoDirichlet_sub_le {N : ℕ} (hN : 0 < N) {t : ℝ} (ht0 : 0 ≤ t)
    (htN : t ≤ N) :
    ∑ j ∈ Finset.range (N + 1), |lobattoDirichlet N (Real.pi * (t - j) / N)| ≤
      N * (2 + (harmonic N : ℝ)) := by
  set F : ℕ → ℝ := fun j => |lobattoDirichlet N (Real.pi * (t - j) / N)| with hF
  set m := ⌊t⌋₊ with hm
  have hmN : m ≤ N := Nat.floor_le_of_le htN
  have hmt : (m : ℝ) ≤ t := Nat.floor_le ht0
  have htm : t < m + 1 := Nat.lt_floor_add_one t
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Finset.sum_range_add_sum_Ico F (show m + 1 ≤ N + 1 by omega)]
  have part1 : ∑ j ∈ Finset.range (m + 1), F j ≤ N * (1 + (harmonic N : ℝ) / 2) := by
    rw [← Finset.sum_range_reflect F (m + 1)]
    calc ∑ k ∈ Finset.range (m + 1), F (m + 1 - 1 - k)
        ≤ ∑ k ∈ Finset.range (m + 1), N * distanceWeight k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkm : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
          have hc : ((m + 1 - 1 - k : ℕ) : ℝ) = (m : ℝ) - k := by
            rw [Nat.add_sub_cancel, Nat.cast_sub hkm]
          have hk' : (k : ℝ) ≤ m := by exact_mod_cast hkm
          simp only [hF, hc]
          have := abs_lobattoDirichlet_le_distanceWeight hN (y := t - ((m : ℝ) - k))
            (by rw [abs_of_nonneg (by linarith)]; linarith) (k := k)
            (by rw [abs_of_nonneg (by linarith)]; linarith)
          exact this
      _ = N * ∑ k ∈ Finset.range (m + 1), distanceWeight k := by rw [← Finset.mul_sum]
      _ ≤ N * (1 + (harmonic N : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (sum_range_distanceWeight_le (by omega)) hNr.le
  have part2 : ∑ j ∈ Finset.Ico (m + 1) (N + 1), F j ≤ N * (1 + (harmonic N : ℝ) / 2) := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ Finset.range (N + 1 - (m + 1)), F (m + 1 + k)
        ≤ ∑ k ∈ Finset.range (N + 1 - (m + 1)), N * distanceWeight k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : k < N + 1 - (m + 1) := Finset.mem_range.mp hk
          have hk3 : m + 1 + k ≤ N := by omega
          have hk3' : ((m : ℝ) + 1 + k) ≤ N := by exact_mod_cast hk3
          simp only [hF]
          have hy : t - ((m + 1 + k : ℕ) : ℝ) = -((m : ℝ) + 1 + k - t) := by push_cast; ring
          rw [hy]
          have := abs_lobattoDirichlet_le_distanceWeight hN (y := -((m : ℝ) + 1 + k - t))
            (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) (k := k)
            (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
          exact this
      _ = N * ∑ k ∈ Finset.range (N + 1 - (m + 1)), distanceWeight k := by
          rw [← Finset.mul_sum]
      _ ≤ N * (1 + (harmonic N : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (sum_range_distanceWeight_le (by omega)) hNr.le
  nlinarith

theorem sum_abs_lobattoDirichlet_add_le {N : ℕ} (hN : 0 < N) {t : ℝ} (ht0 : 0 ≤ t)
    (htN : t ≤ N) :
    ∑ j ∈ Finset.range (N + 1), |lobattoDirichlet N (Real.pi * (t + j) / N)| ≤
      N * (2 + (harmonic N : ℝ)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc ∑ j ∈ Finset.range (N + 1), |lobattoDirichlet N (Real.pi * (t + j) / N)|
      ≤ ∑ j ∈ Finset.range (N + 1), N * (distanceWeight j + distanceWeight (N - j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
        have hj' : (j : ℝ) ≤ N := by exact_mod_cast hjN
        have hc : ((N - j : ℕ) : ℝ) = (N : ℝ) - j := Nat.cast_sub hjN
        exact abs_lobattoDirichlet_le_two_distanceWeight hN (y := t + j) (by positivity)
          (by linarith) (k₁ := j) (k₂ := N - j) (by linarith) (by rw [hc]; linarith)
    _ = N * (∑ j ∈ Finset.range (N + 1), distanceWeight j +
          ∑ j ∈ Finset.range (N + 1), distanceWeight (N - j)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = N * (2 * (1 + (harmonic N : ℝ) / 2)) := by
        have hr : ∑ j ∈ Finset.range (N + 1), distanceWeight (N - j) =
            ∑ j ∈ Finset.range (N + 1), distanceWeight j := by
          rw [← Finset.sum_range_reflect (fun j => distanceWeight j) (N + 1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
        rw [hr, sum_range_distanceWeight]; ring
    _ = N * (2 + (harmonic N : ℝ)) := by ring

/-- **Logarithmic bound for the Lebesgue constant of the Chebyshev–Lobatto nodes**, with
the harmonic number: for every `u ∈ [a, b]`,
`∑_j |ℓ_j(u)| ≤ 4 + 2 H_N`. -/
theorem lagrangeFactor_lobatto_le_harmonic {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    lagrangeFactor (lobattoNode (N + 1) (by omega) a b) u ≤ 4 + 2 * (harmonic N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  have hζ := abs_panelCoordinate_le_one hab hu
  set ζ := panelCoordinate a b u with hζdef
  have hζ1 : -1 ≤ -ζ := by linarith [(abs_le.mp hζ).2]
  have hζ2 : -ζ ≤ 1 := by linarith [(abs_le.mp hζ).1]
  set θ := Real.arccos (-ζ) with hθdef
  have hcos : Real.cos θ = -ζ := Real.cos_arccos hζ1 hζ2
  have hθ : ζ = -Real.cos θ := by linarith
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  set t := N * θ / Real.pi with htdef
  have ht0 : 0 ≤ t := by positivity
  have htN : t ≤ N := by
    rw [htdef, div_le_iff₀ hπ]; nlinarith
  have hθt : θ = Real.pi * t / N := by rw [htdef]; field_simp
  have hpt : ∀ j : ℕ, θ - Real.pi * j / N = Real.pi * (t - j) / N := fun j => by
    rw [hθt]; ring
  have hpt' : ∀ j : ℕ, θ + Real.pi * j / N = Real.pi * (t + j) / N := fun j => by
    rw [hθt]; ring
  unfold lagrangeFactor
  calc ∑ j : Fin (N + 1), |lagrangeWeight (lobattoNode (N + 1) (by omega) a b) j u|
      ≤ ∑ j : Fin (N + 1), (1 / (N : ℝ)) *
          (|lobattoDirichlet N (Real.pi * (t - (j : ℕ)) / N)| +
            |lobattoDirichlet N (Real.pi * (t + (j : ℕ)) / N)|) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [lagrangeWeight_lobatto_eq hN hab j hθ, hpt, hpt', abs_mul,
          abs_of_nonneg (by have := lobattoSampleWeight_nonneg N j; positivity)]
        have hw : lobattoSampleWeight N j ≤ 1 := by
          unfold lobattoSampleWeight; split_ifs <;> norm_num
        have hw0 := lobattoSampleWeight_nonneg N j
        calc lobattoSampleWeight N j / N *
              |lobattoDirichlet N (Real.pi * (t - (j : ℕ)) / N) +
                lobattoDirichlet N (Real.pi * (t + (j : ℕ)) / N)|
            ≤ (1 / N) * (|lobattoDirichlet N (Real.pi * (t - (j : ℕ)) / N)| +
              |lobattoDirichlet N (Real.pi * (t + (j : ℕ)) / N)|) := by
              apply mul_le_mul _ (abs_add_le _ _) (abs_nonneg _) (by positivity)
              exact div_le_div_of_nonneg_right hw hNr.le
          _ = _ := by ring
    _ = (1 / (N : ℝ)) *
          (∑ j ∈ Finset.range (N + 1), |lobattoDirichlet N (Real.pi * (t - j) / N)| +
            ∑ j ∈ Finset.range (N + 1), |lobattoDirichlet N (Real.pi * (t + j) / N)|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
          Fin.sum_univ_eq_sum_range (fun j : ℕ => |lobattoDirichlet N (Real.pi * (t - j) / N)|),
          Fin.sum_univ_eq_sum_range (fun j : ℕ => |lobattoDirichlet N (Real.pi * (t + j) / N)|)]
    _ ≤ (1 / (N : ℝ)) * (N * (2 + (harmonic N : ℝ)) + N * (2 + (harmonic N : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (sum_abs_lobattoDirichlet_sub_le hN ht0 htN)
          (sum_abs_lobattoDirichlet_add_le hN ht0 htN)) (by positivity)
    _ = 4 + 2 * (harmonic N : ℝ) := by field_simp; ring

/-- **Logarithmic Lebesgue constant bound** for the Chebyshev–Lobatto nodes:
`∑_j |ℓ_j(u)| ≤ 6 + 2 log N` on `[a, b]`. -/
theorem lagrangeFactor_lobatto_le_log {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    lagrangeFactor (lobattoNode (N + 1) (by omega) a b) u ≤ 6 + 2 * Real.log N := by
  have h := lagrangeFactor_lobatto_le_harmonic hN hab hu
  have h2 := harmonic_le_one_add_log N
  linarith

/-- The Lobatto interpolant of arbitrary nodal data on a real vector space:
`‖Î v (u)‖ ≤ (4 + 2 H_N) ‖v‖` on `[a, b]` (dimension free). -/
theorem norm_lobattoInterpolate_le_harmonic {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hN : 0 < N) {a b : ℝ} (hab : a < b) {u : ℝ} (hu : u ∈ Set.Icc a b)
    (v : Fin (N + 1) → E) :
    ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v u‖ ≤ (4 + 2 * (harmonic N : ℝ)) * ‖v‖ :=
  (norm_vectorInterpolate_le _ v u).trans
    (mul_le_mul_of_nonneg_right (lagrangeFactor_lobatto_le_harmonic hN hab hu) (norm_nonneg _))

theorem norm_lobattoInterpolate_le_log {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hN : 0 < N) {a b : ℝ} (hab : a < b) {u : ℝ} (hu : u ∈ Set.Icc a b)
    (v : Fin (N + 1) → E) :
    ‖lobattoInterpolate (by omega : 2 ≤ N + 1) a b v u‖ ≤ (6 + 2 * Real.log N) * ‖v‖ :=
  (norm_vectorInterpolate_le _ v u).trans
    (mul_le_mul_of_nonneg_right (lagrangeFactor_lobatto_le_log hN hab hu) (norm_nonneg _))

end SqrtDiffusion.Predictor
