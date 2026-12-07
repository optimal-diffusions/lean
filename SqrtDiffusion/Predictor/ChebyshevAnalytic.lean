import SqrtDiffusion.Predictor.EllipseBridge
import SqrtDiffusion.Predictor.AnalyticInterpolationError
import SqrtDiffusion.Predictor.LobattoEllipse


/-!
# Chebyshev coefficients and ellipse bounds of the Lobatto interpolant of analytic data

(T4 M9; manuscript `eq:interpolation-coefficient-bounds`.) Let `f : ℂ → V` (`V` a complex Banach
space) be complex differentiable near the filled Bernstein ellipse `E_ρ([a, b])`, `ρ > 1`, and
bounded by `M` on its boundary curve (`AnalyticOnBernsteinEllipse a b ρ M f`). For the nodal data
`v_j = f(u_j)` at the `N + 1` Lobatto nodes (`lobattoNodalData`), the DCT-I coefficients
`c = lobattoChebyshevCoefficient N v` satisfy `ρ^r ‖c_r‖ ≤ 4 M / (1 - ρ^{-2N})`, and the complex
extension of the Lobatto interpolant satisfies `‖Î v z‖ ≤ (N + 1) · 4 M / (1 - ρ^{-2N})` on
`E_ρ([a, b])`.

Proof (no infinite series). For the truncation `P_K = ∑_{k ≤ K} C_k T_k` of the Chebyshev series
of `f` (contour coefficients `C_k` of `AnalyticApproximation`, `‖C_k‖ ≤ 2 M ρ^{-k}`), the aliasing
identity `T_k = T_{alias k}` at the nodes (`chebyshevT_node_alias`, `alias k` the reduction of `k`
modulo `2N` into `{0, …, N}` by `k ↦ 2N - k`) and the discrete orthogonality of
`CosineOrthogonality` give `c_r(P_K) = ∑_{k ≤ K, alias k = r} C_k`. The nodal remainder
`f - P_K` is at most `2 M / ((ρ - 1) ρ^K)`, so `‖c_r(f - P_K)‖ ≤ 2 ·` that, and `K → ∞`.
The geometric sum over the aliasing class `k ≡ ±r (mod 2N)` is `≤ 2 ρ^{-r} / (1 - ρ^{-2N})`
(`sum_lobattoAlias_geom_le`). For `ρ = ρ_J = 1 + c_ρ / J` one has `ρ^{2N} ≥ 1 + c_ρ`, hence the
`J`-independent constants `4 (1 + 1/c_ρ)`.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace SqrtDiffusion.Predictor

/-- The index in `{0, …, N}` to which the frequency `k` aliases at the Lobatto angles `jπ/N`:
reduce `k` modulo `2N`, then reflect `q ↦ 2N - q` if `q > N`. -/
def lobattoAlias (N k : ℕ) : ℕ :=
  if k % (2 * N) ≤ N then k % (2 * N) else 2 * N - k % (2 * N)

theorem lobattoAlias_le {N : ℕ} (hN : 0 < N) (k : ℕ) : lobattoAlias N k ≤ N := by
  have := Nat.mod_lt k (show 0 < 2 * N by omega)
  unfold lobattoAlias
  split_ifs <;> omega

/-- General-degree version of `lobattoChebyshevValue_eq`. -/
theorem chebyshevT_node_eq (N k : ℕ) (j : Fin (N + 1)) :
    (Chebyshev.T ℝ (k : ℤ)).eval (-Real.cos ((j : ℝ) * Real.pi / N)) =
      (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * ((j : ℝ) * Real.pi / N)) := by
  rw [Chebyshev.T_eval_neg, Int.cast_negOnePow, zpow_natCast, Chebyshev.T_real_cos]
  push_cast
  rfl

theorem neg_one_pow_eq_of_add_eq_two_mul {a b n : ℕ} (h : a + b = 2 * n) :
    (-1 : ℝ) ^ a = (-1) ^ b := by
  have h1 : ((-1 : ℝ) ^ a) * (-1) ^ b = 1 := by
    rw [← pow_add, h, pow_mul]; norm_num
  have h2 : ((-1 : ℝ) ^ b) * (-1) ^ b = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ a = (-1) ^ a * ((-1) ^ b * (-1) ^ b) := by rw [h2, mul_one]
    _ = ((-1) ^ a * (-1) ^ b) * (-1) ^ b := by ring
    _ = _ := by rw [h1, one_mul]

/-- **Aliasing at the Lobatto nodes.** At the nodes `-cos (jπ/N)`, `T_k = T_{alias k}`. -/
theorem chebyshevT_node_alias {N : ℕ} (hN : 0 < N) (k : ℕ) (j : Fin (N + 1)) :
    (Chebyshev.T ℝ (k : ℤ)).eval (-Real.cos ((j : ℝ) * Real.pi / N)) =
      (Chebyshev.T ℝ (lobattoAlias N k : ℤ)).eval (-Real.cos ((j : ℝ) * Real.pi / N)) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hq := Nat.mod_lt k (show 0 < 2 * N by omega)
  have hk := Nat.div_add_mod k (2 * N)
  set q := k % (2 * N) with hqdef
  set m := k / (2 * N) with hmdef
  have hθ : (N : ℝ) * ((j : ℝ) * Real.pi / N) = (j : ℝ) * Real.pi := by field_simp
  have hpar : (-1 : ℝ) ^ k = (-1) ^ q := by
    conv_lhs => rw [← hk]
    rw [pow_add, pow_mul, Even.neg_one_pow ⟨N, by ring⟩, one_pow, one_mul]
  have hcos : Real.cos ((k : ℝ) * ((j : ℝ) * Real.pi / N)) =
      Real.cos ((q : ℝ) * ((j : ℝ) * Real.pi / N)) := by
    have hkr : (k : ℝ) = 2 * m * N + q := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hk
      push_cast at this
      linarith
    have : (k : ℝ) * ((j : ℝ) * Real.pi / N) =
        (q : ℝ) * ((j : ℝ) * Real.pi / N) + ((j * m : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hkr]
      push_cast
      field_simp
      ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  have hred : (Chebyshev.T ℝ (k : ℤ)).eval (-Real.cos ((j : ℝ) * Real.pi / N)) =
      (-1 : ℝ) ^ q * Real.cos ((q : ℝ) * ((j : ℝ) * Real.pi / N)) := by
    rw [chebyshevT_node_eq, hpar, hcos]
  rw [hred]
  by_cases hqN : q ≤ N
  · simp only [lobattoAlias, ← hqdef, hqN, ↓reduceIte]
    rw [chebyshevT_node_eq]
  · simp only [lobattoAlias, ← hqdef, hqN, ↓reduceIte]
    rw [chebyshevT_node_eq]
    congr 1
    · exact (neg_one_pow_eq_of_add_eq_two_mul (n := N) (by omega)).symm
    · have : ((2 * N - q : ℕ) : ℝ) * ((j : ℝ) * Real.pi / N) =
          (j : ℝ) * (2 * Real.pi) - (q : ℝ) * ((j : ℝ) * Real.pi / N) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        field_simp
      rw [this, show (j : ℝ) * (2 * Real.pi) = ((j : ℕ) : ℝ) * (2 * Real.pi) from rfl,
        Real.cos_nat_mul_two_pi_sub]


/-- Either `k % (2N) = r` or `k % (2N) = 2N - r`, and in both cases `r ≤ k % (2N)`. -/
theorem lobattoAlias_eq_iff {N : ℕ} (hN : 0 < N) {k r : ℕ} (hr : r ≤ N)
    (h : lobattoAlias N k = r) :
    r ≤ k % (2 * N) ∧ (k % (2 * N) = r ∨ k % (2 * N) = 2 * N - r) := by
  have := Nat.mod_lt k (show 0 < 2 * N by omega)
  unfold lobattoAlias at h
  split_ifs at h <;> omega

theorem sum_ite_mod_le_geom_sum {N : ℕ} {x : ℝ} (hx : 0 ≤ x) (c K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (if k % (2 * N) = c then x ^ (k / (2 * N)) else 0) ≤
      ∑ m ∈ Finset.range (K + 1), x ^ m := by
  classical
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun k => k / (2 * N)) ↑((Finset.range (K + 1)).filter fun k => k % (2 * N) = c) := by
    intro k hk k' hk' h
    simp only [Finset.coe_filter, Finset.mem_range] at hk hk'
    obtain ⟨hk, hk2⟩ := hk
    obtain ⟨hk', hk2'⟩ := hk'
    have h1 := Nat.div_add_mod k (2 * N)
    have h2 := Nat.div_add_mod k' (2 * N)
    simp only at h
    rw [← h1, ← h2, h, hk2, hk2']
  rw [← Finset.sum_image (f := fun m => x ^ m) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => pow_nonneg hx i)
  intro m hm
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hm ⊢
  obtain ⟨k, ⟨hk, _⟩, rfl⟩ := hm
  exact lt_of_le_of_lt (Nat.div_le_self _ _) hk

theorem geom_sum_range_le_one_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, x ^ m ≤ 1 / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h1, mul_comm, mul_neg_geom_sum]
  have : 0 ≤ x ^ n := pow_nonneg hx0 n
  linarith

theorem sum_lobattoAlias_geom_le {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 1 < ρ) {r : ℕ} (hr : r ≤ N)
    (K : ℕ) :
    ρ ^ r * ∑ k ∈ Finset.range (K + 1), (if lobattoAlias N k = r then (ρ ^ k)⁻¹ else 0) ≤
      2 / (1 - (ρ ^ (2 * N))⁻¹) := by
  have hρ0 : 0 < ρ := by linarith
  set x : ℝ := (ρ ^ (2 * N))⁻¹ with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hρ (by omega))
  have hpt : ∀ k : ℕ, ρ ^ r * (if lobattoAlias N k = r then (ρ ^ k)⁻¹ else 0) ≤
      (if k % (2 * N) = r then x ^ (k / (2 * N)) else 0) +
        (if k % (2 * N) = 2 * N - r then x ^ (k / (2 * N)) else 0) := by
    intro k
    have hx1' : 0 ≤ x ^ (k / (2 * N)) := by positivity
    by_cases h : lobattoAlias N k = r
    · obtain ⟨hle, hcase⟩ := lobattoAlias_eq_iff hN hr h
      simp only [h, ↓reduceIte]
      have hk := Nat.div_add_mod k (2 * N)
      have hmain : ρ ^ r * (ρ ^ k)⁻¹ ≤ x ^ (k / (2 * N)) := by
        have hρk : ρ ^ k = (ρ ^ (2 * N)) ^ (k / (2 * N)) * ρ ^ (k % (2 * N)) := by
          conv_lhs => rw [← hk]
          rw [pow_add, pow_mul]
        rw [hρk, hxdef, inv_pow, mul_inv, ← mul_assoc, mul_comm (ρ ^ r), mul_assoc,
          mul_comm]
        have : ρ ^ r * (ρ ^ (k % (2 * N)))⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          exact pow_le_pow_right₀ hρ.le hle
        calc _ ≤ ((ρ ^ (2 * N)) ^ (k / (2 * N)))⁻¹ * 1 := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := mul_one _
      rcases hcase with h1 | h1 <;>
        split_ifs <;> linarith
    · simp only [h, ↓reduceIte, mul_zero]
      have h1 : 0 ≤ (if k % (2 * N) = r then x ^ (k / (2 * N)) else 0) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if k % (2 * N) = 2 * N - r then x ^ (k / (2 * N)) else 0) := by
        split_ifs <;> positivity
      linarith
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range (K + 1), ρ ^ r * (if lobattoAlias N k = r then (ρ ^ k)⁻¹ else 0)
      ≤ ∑ k ∈ Finset.range (K + 1),
        ((if k % (2 * N) = r then x ^ (k / (2 * N)) else 0) +
          (if k % (2 * N) = 2 * N - r then x ^ (k / (2 * N)) else 0)) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = ∑ k ∈ Finset.range (K + 1), (if k % (2 * N) = r then x ^ (k / (2 * N)) else 0) +
        ∑ k ∈ Finset.range (K + 1), (if k % (2 * N) = 2 * N - r then x ^ (k / (2 * N)) else 0) :=
        Finset.sum_add_distrib
    _ ≤ ∑ m ∈ Finset.range (K + 1), x ^ m + ∑ m ∈ Finset.range (K + 1), x ^ m :=
        add_le_add (sum_ite_mod_le_geom_sum (N := N) hx0.le _ _) (sum_ite_mod_le_geom_sum (N := N) hx0.le _ _)
    _ ≤ 1 / (1 - x) + 1 / (1 - x) := add_le_add (geom_sum_range_le_one_div_one_sub hx0.le hx1 _)
        (geom_sum_range_le_one_div_one_sub hx0.le hx1 _)
    _ = 2 / (1 - x) := by ring

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- DCT-I applied to the nodal samples of a single Chebyshev polynomial `T_s` times a fixed vector
returns that vector in mode `s` and zero in the other modes. -/
theorem lobattoChebyshevCoefficient_value_smul (hN : 0 < N) (C : E) (s r : Fin (N + 1)) :
    lobattoChebyshevCoefficient N (fun j => lobattoChebyshevValue N s j • C) r =
      (if r = s then (1 : ℝ) else 0) • C := by
  have horth := lobattoCosine_orthogonality hN r s
  have hsum : ∑ j, lobattoSampleWeight N j * lobattoChebyshevValue N r j *
      lobattoChebyshevValue N s j =
      (-1 : ℝ) ^ ((r : ℕ) + s) * ∑ j, lobattoSampleWeight N j * lobattoCosine N r j *
        lobattoCosine N s j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lobattoChebyshevValue_eq, lobattoChebyshevValue_eq, pow_add]
    ring
  unfold lobattoChebyshevCoefficient
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  calc (2 / N * lobattoModeWeight N r) * ∑ j, lobattoSampleWeight N j * lobattoChebyshevValue N r j *
        lobattoChebyshevValue N s j
      = (-1 : ℝ) ^ ((r : ℕ) + s) * ((2 / N * lobattoModeWeight N r) *
          ∑ j, lobattoSampleWeight N j * lobattoCosine N r j * lobattoCosine N s j) := by
        rw [hsum]; ring
    _ = _ := by
        rw [horth]
        by_cases h : r = s
        · subst h
          simp only [↓reduceIte, mul_one]
          rw [← two_mul, pow_mul]; norm_num
        · simp [h]


/-! ### Analytic data -/

section Analytic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The nodal data `v_j = f(u_j)` of `f : ℂ → V` at the `N + 1` Lobatto nodes of `[a, b]`. -/
def lobattoNodalData {N : ℕ} (hN : 0 < N) (a b : ℝ) (f : ℂ → V) : Fin (N + 1) → V :=
  fun j => f ((lobattoNode (N + 1) (by omega) a b j : ℝ) : ℂ)

/-- **Aliasing identity (finite form).** The DCT-I coefficients of the nodal values of a finite
Chebyshev expansion `∑_{k ≤ K} T_k C_k` collect the coefficients `C_k` with `lobattoAlias N k = r`. -/
theorem lobattoChebyshevCoefficient_chebyshevReconstruct {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (hab : a < b) (K : ℕ) (C : Fin (K + 1) → V) (r : Fin (N + 1)) :
    lobattoChebyshevCoefficient N
        (fun j => chebyshevReconstruct a b C (lobattoNode (N + 1) (by omega) a b j)) r =
      ∑ k : Fin (K + 1), (if lobattoAlias N k = r then (1 : ℝ) else 0) • C k := by
  have harr : (fun j => chebyshevReconstruct a b C (lobattoNode (N + 1) (by omega) a b j)) =
      ∑ k : Fin (K + 1), fun j => lobattoChebyshevValue N
        ⟨lobattoAlias N k, Nat.lt_succ_of_le (lobattoAlias_le hN k)⟩ j • C k := by
    funext j
    simp only [Finset.sum_apply, chebyshevReconstruct, panelCoordinate_lobattoNode hN hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chebyshevT_node_alias hN]
    rfl
  rw [harr]
  have hlin := map_sum (lobattoChebyshevCoefficientLinear (N := N) (E := V))
    (fun k : Fin (K + 1) => fun j => lobattoChebyshevValue N
        ⟨lobattoAlias N k, Nat.lt_succ_of_le (lobattoAlias_le hN k)⟩ j • C k) Finset.univ
  change lobattoChebyshevCoefficient N _ = _ at hlin
  rw [hlin, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change lobattoChebyshevCoefficient N _ r = _
  rw [lobattoChebyshevCoefficient_value_smul hN]
  congr 2
  apply propext
  rw [Fin.ext_iff]
  simp [eq_comm]


/-- **Scaled Chebyshev coefficients of the interpolant of analytic data** (the first bound of
`eq:interpolation-coefficient-bounds`, with explicit constant). If `f` is complex differentiable
near the filled ellipse `E_ρ([a, b])`, `ρ > 1`, and bounded by `M` on its boundary curve, then every
DCT-I coefficient of the nodal values `v_j = f(u_j)` satisfies
`ρ^r ‖c_r‖ ≤ 4 M / (1 - ρ^{-2N})`. -/
theorem rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic [CompleteSpace V]
    {N : ℕ} (hN : 0 < N) {a b ρ M : ℝ} {f : ℂ → V} (hab : a < b) (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse a b ρ M f) (r : Fin (N + 1)) :
    ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖ ≤
      4 * M / (1 - (ρ ^ (2 * N))⁻¹) := by
  obtain ⟨U, hU, hfU, hsub, hM⟩ := hf
  have hρ0 : 0 < ρ := by linarith
  have hr : (r : ℕ) ≤ N := Nat.lt_succ_iff.mp r.isLt
  set C : ℕ → V := fun k => chebyshevEllipseCoeff a b ρ f k with hCdef
  have hC : ∀ k, ‖C k‖ ≤ 2 * M / ρ ^ k := fun k => norm_chebyshevEllipseCoeff_le hρ hM k
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg (C 0)).trans (hC 0)
    simp only [pow_zero, div_one] at this
    linarith
  set x : ℝ := (ρ ^ (2 * N))⁻¹ with hxdef
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hρ (by omega))
  have h1x : 0 < 1 - x := by linarith
  -- bound for every truncation level `K`
  have hK : ∀ K : ℕ, ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖ ≤
      4 * M / (1 - x) + (4 * M * ρ ^ (r : ℕ) / (ρ - 1)) * (ρ⁻¹) ^ K := by
    intro K
    set P : Fin (N + 1) → V := fun j =>
      chebyshevReconstruct a b (fun k : Fin (K + 1) => C k)
        (lobattoNode (N + 1) (by omega) a b j) with hPdef
    set R : Fin (N + 1) → V := lobattoNodalData hN a b f - P with hRdef
    have hdecomp : lobattoNodalData hN a b f = P + R := by
      rw [hRdef]; abel
    have hε : ‖R‖ ≤ 2 * M / ((ρ - 1) * ρ ^ K) := by
      have hε0 : 0 ≤ 2 * M / ((ρ - 1) * ρ ^ K) := by
        have : 0 < ρ - 1 := by linarith
        positivity
      refine (pi_norm_le_iff_of_nonneg hε0).mpr fun j => ?_
      have := norm_sub_chebyshevReconstruct_le (N := K) hab hρ hU hfU hsub hM
        (lobattoNode_mem (by omega : 2 ≤ N + 1) a b hab.le j)
      simpa [hRdef, hPdef, lobattoNodalData, hCdef] using this
    have hcR : ‖lobattoChebyshevCoefficient N R r‖ ≤ 2 * (2 * M / ((ρ - 1) * ρ ^ K)) :=
      (norm_lobattoChebyshevCoefficient_le_two hN R r).trans
        (mul_le_mul_of_nonneg_left hε (by norm_num))
    have hcP : ‖lobattoChebyshevCoefficient N P r‖ ≤
        ∑ k ∈ Finset.range (K + 1),
          2 * M * (if lobattoAlias N k = (r : ℕ) then (ρ ^ k)⁻¹ else 0) := by
      rw [hPdef, lobattoChebyshevCoefficient_chebyshevReconstruct hN hab K
        (fun k : Fin (K + 1) => C k) r]
      refine (norm_sum_le _ _).trans ?_
      rw [← Fin.sum_univ_eq_sum_range (fun k => 2 * M *
        (if lobattoAlias N k = (r : ℕ) then (ρ ^ k)⁻¹ else 0)) (K + 1)]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases h : lobattoAlias N k = (r : ℕ)
      · simp only [h, ↓reduceIte, one_smul]
        calc ‖C k‖ ≤ 2 * M / ρ ^ (k : ℕ) := hC k
          _ = 2 * M * (ρ ^ (k : ℕ))⁻¹ := div_eq_mul_inv _ _
      · simp [h]
    have hgeom := sum_lobattoAlias_geom_le hN hρ hr K
    have hsplit : ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖ ≤
        ‖lobattoChebyshevCoefficient N P r‖ + ‖lobattoChebyshevCoefficient N R r‖ := by
      rw [hdecomp, lobattoChebyshevCoefficient_add]
      exact norm_add_le _ _
    have hsum : ρ ^ (r : ℕ) * ∑ k ∈ Finset.range (K + 1),
          2 * M * (if lobattoAlias N k = (r : ℕ) then (ρ ^ k)⁻¹ else 0) ≤ 4 * M / (1 - x) := by
      calc _ = 2 * M * (ρ ^ (r : ℕ) * ∑ k ∈ Finset.range (K + 1),
            (if lobattoAlias N k = (r : ℕ) then (ρ ^ k)⁻¹ else 0)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ 2 * M * (2 / (1 - x)) := mul_le_mul_of_nonneg_left hgeom (by linarith)
        _ = _ := by ring
    have hrem : ρ ^ (r : ℕ) * (2 * (2 * M / ((ρ - 1) * ρ ^ K))) =
        (4 * M * ρ ^ (r : ℕ) / (ρ - 1)) * (ρ⁻¹) ^ K := by
      have : ρ - 1 ≠ 0 := by linarith
      rw [inv_pow]
      field_simp
      ring
    calc _ ≤ ρ ^ (r : ℕ) * (‖lobattoChebyshevCoefficient N P r‖ +
            ‖lobattoChebyshevCoefficient N R r‖) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ ≤ ρ ^ (r : ℕ) * (∑ k ∈ Finset.range (K + 1),
          2 * M * (if lobattoAlias N k = (r : ℕ) then (ρ ^ k)⁻¹ else 0) +
            2 * (2 * M / ((ρ - 1) * ρ ^ K))) :=
          mul_le_mul_of_nonneg_left (add_le_add hcP hcR) (by positivity)
      _ = ρ ^ (r : ℕ) * ∑ k ∈ Finset.range (K + 1),
          2 * M * (if lobattoAlias N k = (r : ℕ) then (ρ ^ k)⁻¹ else 0) +
            ρ ^ (r : ℕ) * (2 * (2 * M / ((ρ - 1) * ρ ^ K))) := by ring
      _ ≤ _ := by rw [hrem]; exact add_le_add hsum le_rfl
  -- let `K → ∞`
  have hlim : Filter.Tendsto (fun K : ℕ => 4 * M / (1 - x) +
      (4 * M * ρ ^ (r : ℕ) / (ρ - 1)) * (ρ⁻¹) ^ K) Filter.atTop
      (nhds (4 * M / (1 - x) + (4 * M * ρ ^ (r : ℕ) / (ρ - 1)) * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hρ0.le)
      (inv_lt_one_of_one_lt₀ hρ)).const_mul _)
  have := ge_of_tendsto' hlim hK
  simpa using this


/-- Bernoulli: `1 / (1 - ρ^{-2N}) ≤ 1 + 1 / (2 N (ρ - 1))` for `ρ > 1`, `N > 0`. -/
theorem one_div_one_sub_inv_pow_le {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ : 1 < ρ) :
    1 / (1 - (ρ ^ (2 * N))⁻¹) ≤ 1 + 1 / (2 * N * (ρ - 1)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ1 : 0 < ρ - 1 := by linarith
  have hd : 0 < 2 * (N : ℝ) * (ρ - 1) := by positivity
  have hB : 1 + ((2 * N : ℕ) : ℝ) * (ρ - 1) ≤ ρ ^ (2 * N) := by
    have := one_add_mul_le_pow (a := ρ - 1) (by linarith) (2 * N)
    simpa using this
  push_cast at hB
  set P : ℝ := ρ ^ (2 * N) with hP
  have hP1 : 1 + 2 * N * (ρ - 1) ≤ P := hB
  have hP0 : 1 < P := by linarith
  have hPpos : 0 < P := by linarith
  have e : 1 / (1 - P⁻¹) = 1 + 1 / (P - 1) := by
    have : P - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  have : 1 / (P - 1) ≤ 1 / (2 * N * (ρ - 1)) :=
    one_div_le_one_div_of_le hd (by linarith)
  linarith

/-- **Scaled coefficients, uniform form.** For `ρ > 1`,
`ρ^r ‖c_r‖ ≤ 4 (1 + 1 / (2 N (ρ - 1))) M`. -/
theorem rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic' [CompleteSpace V]
    {N : ℕ} (hN : 0 < N) {a b ρ M : ℝ} {f : ℂ → V} (hab : a < b) (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse a b ρ M f) (r : Fin (N + 1)) :
    ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖ ≤
      4 * (1 + 1 / (2 * N * (ρ - 1))) * M := by
  refine (rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic hN hab hρ hf r).trans ?_
  obtain ⟨_, _, _, _, hM⟩ := hf
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (norm_chebyshevEllipseCoeff_le hρ hM 0)
    simpa using this
  have := one_div_one_sub_inv_pow_le hN hρ
  calc 4 * M / (1 - (ρ ^ (2 * N))⁻¹) = 4 * M * (1 / (1 - (ρ ^ (2 * N))⁻¹)) := by ring
    _ ≤ 4 * M * (1 + 1 / (2 * N * (ρ - 1))) := mul_le_mul_of_nonneg_left this (by linarith)
    _ = _ := by ring

/-- **Narrow ellipse `ρ_J = 1 + c_ρ/J`, `J = N + 1`** (`eq:interpolation-coefficient-bounds`, first
part): `ρ_J^r ‖c_r‖ ≤ 4 (1 + 1/c_ρ) M`, with no factor depending on `J`. -/
theorem rhoJ_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic [CompleteSpace V]
    {N : ℕ} (hN : 0 < N) {a b M cρ : ℝ} {f : ℂ → V} (hab : a < b) (hc : 0 < cρ)
    (hf : AnalyticOnBernsteinEllipse a b (rhoJ cρ (N + 1)) M f) (r : Fin (N + 1)) :
    rhoJ cρ (N + 1) ^ (r : ℕ) *
        ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖ ≤
      4 * (1 + 1 / cρ) * M := by
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hρ : 1 < rhoJ cρ (N + 1) := by
    unfold rhoJ; push_cast
    have : 0 < cρ / ((N : ℝ) + 1) := by positivity
    linarith
  refine (rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic' hN hab hρ hf r).trans ?_
  obtain ⟨_, _, _, _, hM⟩ := hf
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (norm_chebyshevEllipseCoeff_le hρ hM 0)
    simpa using this
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : cρ ≤ 2 * N * (rhoJ cρ (N + 1) - 1) := by
    unfold rhoJ; push_cast
    have : 2 * (N : ℝ) * (1 + cρ / ((N : ℝ) + 1) - 1) = 2 * N * cρ / (N + 1) := by
      field_simp; ring
    rw [this, le_div_iff₀ hN1]
    nlinarith
  have h3 : 1 / (2 * (N : ℝ) * (rhoJ cρ (N + 1) - 1)) ≤ 1 / cρ :=
    one_div_le_one_div_of_le hc h2
  have : 4 * (1 + 1 / (2 * (N : ℝ) * (rhoJ cρ (N + 1) - 1))) ≤ 4 * (1 + 1 / cρ) := by linarith
  exact mul_le_mul_of_nonneg_right this hM0

/-- **Fixed ellipse `ρ ≥ 1.04`** (the manuscript's `ρ_* = 1.04`): `ρ^r ‖c_r‖ ≤ 54 M`. -/
theorem rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge [CompleteSpace V]
    {N : ℕ} (hN : 0 < N) {a b ρ M : ℝ} {f : ℂ → V} (hab : a < b) (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse a b ρ M f) (r : Fin (N + 1)) :
    ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖ ≤ 54 * M := by
  have hρ1 : 1 < ρ := by linarith
  refine (rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic' hN hab hρ1 hf r).trans ?_
  obtain ⟨_, _, _, _, hM⟩ := hf
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (norm_chebyshevEllipseCoeff_le hρ1 hM 0)
    simpa using this
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (2 : ℝ) * 0.04 ≤ 2 * N * (ρ - 1) := by nlinarith
  have h3 : 1 / (2 * (N : ℝ) * (ρ - 1)) ≤ 1 / (2 * 0.04) :=
    one_div_le_one_div_of_le (by norm_num) h2
  have : 4 * (1 + 1 / (2 * (N : ℝ) * (ρ - 1))) ≤ 54 := by
    have : (1 : ℝ) / (2 * 0.04) = 12.5 := by norm_num
    linarith
  exact mul_le_mul_of_nonneg_right this hM0

/-- **The interpolant on the ellipse** (second bound of `eq:interpolation-coefficient-bounds`):
`sup_{E_ρ([a,b])} ‖Î v‖ ≤ J · 4 M / (1 - ρ^{-2N})`, `J = N + 1`. -/
theorem norm_lobattoInterpolateC_le_of_analytic [CompleteSpace V]
    {N : ℕ} (hN : 0 < N) {a b ρ M : ℝ} {f : ℂ → V} (hab : a < b) (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse a b ρ M f) {z : ℂ} (hz : z ∈ joukowskiFilledEllipse a b ρ) :
    ‖lobattoInterpolateC N a b (lobattoNodalData hN a b f) z‖ ≤
      (N + 1) * (4 * M / (1 - (ρ ^ (2 * N))⁻¹)) := by
  rw [joukowskiFilledEllipse_eq_panelEllipse] at hz
  refine (norm_chebyshevReconstructC_le_sum hab _ hz).trans ?_
  calc ∑ r : Fin (N + 1), ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖
      ≤ ∑ _r : Fin (N + 1), 4 * M / (1 - (ρ ^ (2 * N))⁻¹) :=
        Finset.sum_le_sum fun r _ =>
          rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic hN hab hρ hf r
    _ = _ := by simp

/-- Uniform form: `sup_{E_ρ} ‖Î v‖ ≤ 4 J (1 + 1/(2N(ρ-1))) M`. -/
theorem norm_lobattoInterpolateC_le_of_analytic' [CompleteSpace V]
    {N : ℕ} (hN : 0 < N) {a b ρ M : ℝ} {f : ℂ → V} (hab : a < b) (hρ : 1 < ρ)
    (hf : AnalyticOnBernsteinEllipse a b ρ M f) {z : ℂ} (hz : z ∈ joukowskiFilledEllipse a b ρ) :
    ‖lobattoInterpolateC N a b (lobattoNodalData hN a b f) z‖ ≤
      (N + 1) * (4 * (1 + 1 / (2 * N * (ρ - 1))) * M) := by
  rw [joukowskiFilledEllipse_eq_panelEllipse] at hz
  refine (norm_chebyshevReconstructC_le_sum hab _ hz).trans ?_
  calc ∑ r : Fin (N + 1), ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖
      ≤ ∑ _r : Fin (N + 1), 4 * (1 + 1 / (2 * N * (ρ - 1))) * M :=
        Finset.sum_le_sum fun r _ =>
          rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic' hN hab hρ hf r
    _ = _ := by simp

/-- Narrow ellipse: `sup_{E_{ρ_J}} ‖Î v‖ ≤ 4 J (1 + 1/c_ρ) M`, `J = N + 1`. -/
theorem norm_lobattoInterpolateC_rhoJ_le_of_analytic [CompleteSpace V]
    {N : ℕ} (hN : 0 < N) {a b M cρ : ℝ} {f : ℂ → V} (hab : a < b) (hc : 0 < cρ)
    (hf : AnalyticOnBernsteinEllipse a b (rhoJ cρ (N + 1)) M f) {z : ℂ}
    (hz : z ∈ joukowskiFilledEllipse a b (rhoJ cρ (N + 1))) :
    ‖lobattoInterpolateC N a b (lobattoNodalData hN a b f) z‖ ≤
      (N + 1) * (4 * (1 + 1 / cρ) * M) := by
  rw [joukowskiFilledEllipse_eq_panelEllipse] at hz
  refine (norm_chebyshevReconstructC_le_sum hab _ hz).trans ?_
  calc ∑ r : Fin (N + 1), rhoJ cρ (N + 1) ^ (r : ℕ) *
        ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖
      ≤ ∑ _r : Fin (N + 1), 4 * (1 + 1 / cρ) * M :=
        Finset.sum_le_sum fun r _ =>
          rhoJ_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic hN hab hc hf r
    _ = _ := by simp

/-- Fixed ellipse `ρ ≥ 1.04` (the manuscript's `ρ_* = 1.04`): `sup_{E_ρ} ‖Î v‖ ≤ 54 J M`, `J = N + 1`. -/
theorem norm_lobattoInterpolateC_le_of_analytic_ge [CompleteSpace V]
    {N : ℕ} (hN : 0 < N) {a b ρ M : ℝ} {f : ℂ → V} (hab : a < b) (hρ : 1.04 ≤ ρ)
    (hf : AnalyticOnBernsteinEllipse a b ρ M f) {z : ℂ} (hz : z ∈ joukowskiFilledEllipse a b ρ) :
    ‖lobattoInterpolateC N a b (lobattoNodalData hN a b f) z‖ ≤ (N + 1) * (54 * M) := by
  rw [joukowskiFilledEllipse_eq_panelEllipse] at hz
  refine (norm_chebyshevReconstructC_le_sum hab _ hz).trans ?_
  calc ∑ r : Fin (N + 1), ρ ^ (r : ℕ) * ‖lobattoChebyshevCoefficient N (lobattoNodalData hN a b f) r‖
      ≤ ∑ _r : Fin (N + 1), 54 * M :=
        Finset.sum_le_sum fun r _ =>
          rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge hN hab hρ hf r
    _ = _ := by simp

end Analytic

end SqrtDiffusion.Predictor
