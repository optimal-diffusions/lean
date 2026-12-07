import SqrtDiffusion.Posterior.EulerTiltExponent

/-!
# The Euler-offset tilt exponent along a hull representation

Algebra behind `lem:natural-parameter-representation` and
`lem:integrated-picard-hull` of the v2 manuscript (`eq:spectral-hull`,
`eq:integrated-natural-parameter-coefficients`, `eq:euler-offset`).

Notation (all scalars complex; `v = exp τ` is the scale factor at the evaluation
time `u`, `v₁ = exp τ₁` the scale factor of the Euler look-ahead time `u₊`):

* `ς` is the total weight and `c` the Euler-offset coefficient. They satisfy
  `ς (v₁² - 1) = v² - 1` and `ς (v₁ - 1) + c = v - 1`; the manuscript's
  `ς = (v² - 1)/(v₁² - 1)` and `c = (v - 1)(v₁ - v)/(v₁ + 1)` satisfy both
  (`hullTotalWeight_quadratic_relation`, `hullEulerOffset_linear_relation` below,
  stated for arbitrary complex `v`, `v₁` with `v₁² ≠ 1`).
* The index type `κ` is the set of coefficient pairs `(j, r)` (`J²` many in the manuscript),
  `K k` is the integrated basis value `K_{j,r}(u)` and `A k = h C_* ρ^r`.
  The auxiliary displacements from the Euler look-ahead point are
  `± (card κ) A k • d k` (the manuscript's `± C_* h J² ρ^r c_{j,r}`).
* The weight of the pair `(k, ±)` is `ς/(2N) (1 ± v K_k / (ς v₁ A_k))` with `N = card κ`.

The main results: the weights sum to `ς`; the exponent at the candidate displacement
`Δ = ∑ K_k d_k` (i.e. `Z^{[k+1]}_u - Z^E(u)`) is the weighted sum of the exponents at the
auxiliary displacements plus the Euler-offset term `c ⟨r, U⟩`; the same identity at the level of
natural parameters `ϑ(u, x) = (v x, v²)`; and the segment (convex combination) form.
No analytic information on the weights is used here.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-! ### Scalar relations for the total weight and the Euler offset -/

/-- The manuscript's total weight `ς(u) = (v_u² - 1)/(v₁² - 1)`, as a function of the scale factors. -/
def hullTotalWeight (v v₁ : ℂ) : ℂ := (v ^ 2 - 1) / (v₁ ^ 2 - 1)

/-- The manuscript's Euler-offset coefficient `c_u = (v_u - 1)(v₁ - v_u)/(v₁ + 1)`. -/
def hullEulerOffset (v v₁ : ℂ) : ℂ := (v - 1) * (v₁ - v) / (v₁ + 1)

/-- `ς (v₁² - 1) = v² - 1`. -/
theorem hullTotalWeight_quadratic_relation {v v₁ : ℂ} (h : v₁ ^ 2 - 1 ≠ 0) :
    hullTotalWeight v v₁ * (v₁ ^ 2 - 1) = v ^ 2 - 1 := by
  unfold hullTotalWeight
  field_simp

/-- `ς (v₁ - 1) + c = v - 1`. -/
theorem hullEulerOffset_linear_relation {v v₁ : ℂ} (h : v₁ ^ 2 - 1 ≠ 0) :
    hullTotalWeight v v₁ * (v₁ - 1) + hullEulerOffset v v₁ = v - 1 := by
  have h1 : v₁ + 1 ≠ 0 := fun h0 => h (by
    have : v₁ ^ 2 - 1 = (v₁ + 1) * (v₁ - 1) := by ring
    rw [this, h0, zero_mul])
  have h2 : v₁ - 1 ≠ 0 := fun h0 => h (by
    have : v₁ ^ 2 - 1 = (v₁ + 1) * (v₁ - 1) := by ring
    rw [this, h0, mul_zero])
  unfold hullTotalWeight hullEulerOffset
  field_simp
  ring

/-- Conversely, the two relations determine `c` (needed for the vector identity). -/
theorem hull_offset_formula {ς c v v₁ : ℂ} (hquad : ς * (v₁ ^ 2 - 1) = v ^ 2 - 1)
    (hlin : ς * (v₁ - 1) + c = v - 1) :
    c * (v₁ + 1) = (v - 1) * (v₁ - v) := by
  linear_combination (v₁ + 1) * hlin - hquad

/-! ### The weights -/

/-- The sign `±1` attached to `Bool`: `true ↦ +1`, `false ↦ -1`. -/
def hullSign (b : Bool) : ℂ := if b then 1 else -1

/-- The weight `ς/(2N) (1 ± v K/(ς v₁ A))` of `eq:integrated-natural-parameter-coefficients`,
with `N = J²` the number of coefficient pairs. -/
def hullWeight (N : ℕ) (ς v v₁ K A : ℂ) (b : Bool) : ℂ :=
  ς / (2 * N) * (1 + hullSign b * (v * K / (ς * v₁ * A)))

theorem hullSign_true : hullSign true = 1 := rfl
theorem hullSign_false : hullSign false = -1 := rfl

/-- The two signs of a pair give weights summing to `ς/N`. -/
theorem sum_bool_hullWeight {N : ℕ} (hN : (N : ℂ) ≠ 0) (ς v v₁ K A : ℂ) :
    ∑ b : Bool, hullWeight N ς v v₁ K A b = ς / N := by
  rw [Fintype.sum_bool]
  simp only [hullWeight, hullSign_true, hullSign_false]
  field_simp
  ring

/-- **The weights sum to `ς(u)`.** -/
theorem sum_hullWeight {κ : Type*} [Fintype κ] [Nonempty κ] (ς v v₁ : ℂ) (K A : κ → ℂ) :
    ∑ k, ∑ b : Bool, hullWeight (Fintype.card κ) ς v v₁ (K k) (A k) b = ς := by
  have hN : ((Fintype.card κ : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := κ)).ne'
  simp only [sum_bool_hullWeight hN, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The paired linear contribution: `∑_± w_± (± N A d) = (v K/(N v₁)) ... ` in scalar form,
`∑_± w_± v₁ (± N A) = v K`. -/
theorem sum_bool_hullWeight_mul_sign {N : ℕ} (hN : (N : ℂ) ≠ 0) {ς v v₁ K A : ℂ}
    (hς : ς ≠ 0) (hA : A ≠ 0) (hv₁ : v₁ ≠ 0) :
    ∑ b : Bool, hullWeight N ς v v₁ K A b * (v₁ * (hullSign b * (N * A))) = v * K := by
  rw [Fintype.sum_bool]
  simp only [hullWeight, hullSign_true, hullSign_false]
  field_simp
  ring

/-! ### The exponent identity -/

/-- Linearity of the bilinear pairing over a finite sum. -/
theorem complexBilinearRealDot_sum {κ : Type*} [Fintype κ] (a : κ → ℂ)
    (d : κ → EuclideanSpace ℂ ι) (U : EuclideanSpace ℝ ι) :
    complexBilinearRealDot (∑ k, a k • d k) U = ∑ k, a k * complexBilinearRealDot (d k) U := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [complexBilinearRealDot]
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, complexBilinearRealDot_add,
      complexBilinearRealDot_smul, ih]

/-- The exponent is affine in the displacement: its linear part is the pairing. -/
theorem eulerTiltExponent_affine (τ θ : ℂ) (Δ Δ' : EuclideanSpace ℂ ι) (r U : EuclideanSpace ℝ ι) :
    eulerTiltExponent τ (θ • Δ + (1 - θ) • Δ') r U =
      θ * eulerTiltExponent τ Δ r U + (1 - θ) * eulerTiltExponent τ Δ' r U := by
  unfold eulerTiltExponent
  rw [complexBilinearRealDot_add, complexBilinearRealDot_smul, complexBilinearRealDot_smul]
  ring

/-- Exponent with the pairing of a scaled displacement pulled out. -/
theorem eulerTiltExponent_smul_disp (τ a : ℂ) (d : EuclideanSpace ℂ ι) (r U : EuclideanSpace ℝ ι) :
    eulerTiltExponent τ (a • d) r U =
      (Complex.exp τ - 1) * (⟪r, U⟫ : ℂ) + Complex.exp τ * (a * complexBilinearRealDot d U) -
        ((Complex.exp τ) ^ 2 - 1) / 2 * (‖U‖ ^ 2 : ℝ) := by
  unfold eulerTiltExponent
  rw [complexBilinearRealDot_smul]

/-- **Exponent identity of `lem:natural-parameter-representation` /
`lem:integrated-picard-hull`.** If `ς (v₁² - 1) = v² - 1` and `ς (v₁ - 1) + c = v - 1` with
`v = exp τ`, `v₁ = exp τ₁`, then the exponent at the candidate displacement `Δ = ∑ K_k d_k`
at time scale `τ` is the weighted sum of the exponents at the auxiliary displacements
`± N A_k d_k` at time scale `τ₁`, plus the Euler-offset term `c ⟨r, U⟩`. -/
theorem eulerTiltExponent_hull {κ : Type*} [Fintype κ] [Nonempty κ] (τ τ₁ ς c : ℂ)
    (K A : κ → ℂ) (d : κ → EuclideanSpace ℂ ι) (r U : EuclideanSpace ℝ ι)
    (hς : ς ≠ 0) (hA : ∀ k, A k ≠ 0)
    (hquad : ς * (Complex.exp τ₁ ^ 2 - 1) = Complex.exp τ ^ 2 - 1)
    (hlin : ς * (Complex.exp τ₁ - 1) + c = Complex.exp τ - 1) :
    eulerTiltExponent τ (∑ k, K k • d k) r U =
      ∑ k, ∑ b : Bool,
        hullWeight (Fintype.card κ) ς (Complex.exp τ) (Complex.exp τ₁) (K k) (A k) b *
          eulerTiltExponent τ₁ (hullSign b • ((Fintype.card κ : ℂ) * A k) • d k) r U +
      c * (⟪r, U⟫ : ℂ) := by
  have hN : ((Fintype.card κ : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := κ)).ne'
  have hv₁ : Complex.exp τ₁ ≠ 0 := Complex.exp_ne_zero _
  set v := Complex.exp τ with hv
  set v₁ := Complex.exp τ₁ with hv₁def
  set N := Fintype.card κ with hNdef
  -- the per-pair contribution
  have hpair : ∀ k, ∑ b : Bool, hullWeight N ς v v₁ (K k) (A k) b *
      eulerTiltExponent τ₁ (hullSign b • ((N : ℂ) * A k) • d k) r U =
      ς / N * ((v₁ - 1) * (⟪r, U⟫ : ℂ) - (v₁ ^ 2 - 1) / 2 * (‖U‖ ^ 2 : ℝ)) +
        v * K k * complexBilinearRealDot (d k) U := by
    intro k
    have hsm : ∀ b : Bool, eulerTiltExponent τ₁ (hullSign b • ((N : ℂ) * A k) • d k) r U =
        (v₁ - 1) * (⟪r, U⟫ : ℂ) - (v₁ ^ 2 - 1) / 2 * (‖U‖ ^ 2 : ℝ) +
          v₁ * (hullSign b * (N * A k)) * complexBilinearRealDot (d k) U := by
      intro b
      rw [eulerTiltExponent_smul_disp, complexBilinearRealDot_smul]
      ring
    simp only [hsm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_bool_hullWeight hN]
    have := sum_bool_hullWeight_mul_sign hN hς (hA k) hv₁ (v := v) (K := K k)
    have e2 : ∑ b : Bool, hullWeight N ς v v₁ (K k) (A k) b *
        (v₁ * (hullSign b * (N * A k)) * complexBilinearRealDot (d k) U) =
        (∑ b : Bool, hullWeight N ς v v₁ (K k) (A k) b *
          (v₁ * (hullSign b * (N * A k)))) * complexBilinearRealDot (d k) U := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e2, this]
  simp only [hpair]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNdef]
  have hsum : ∑ x, v * K x * complexBilinearRealDot (d x) U =
      v * ∑ k, K k * complexBilinearRealDot (d k) U := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsum]
  have hN' : (N : ℂ) * (ς / N) = ς := by field_simp
  unfold eulerTiltExponent
  rw [complexBilinearRealDot_sum, ← mul_assoc, hN']
  linear_combination (-(⟪r, U⟫ : ℂ)) * hlin + ((‖U‖ ^ 2 : ℝ) / 2 : ℂ) * hquad

/-- **The Euler iterate.** With every correction coefficient `d k` zero the identity holds with all
auxiliary displacements zero (`Z^{[0]} = Z^E`). -/
theorem eulerTiltExponent_hull_euler {κ : Type*} [Fintype κ] [Nonempty κ] (τ τ₁ ς c : ℂ)
    (K A : κ → ℂ) (r U : EuclideanSpace ℝ ι)
    (hς : ς ≠ 0) (hA : ∀ k, A k ≠ 0)
    (hquad : ς * (Complex.exp τ₁ ^ 2 - 1) = Complex.exp τ ^ 2 - 1)
    (hlin : ς * (Complex.exp τ₁ - 1) + c = Complex.exp τ - 1) :
    eulerTiltExponent τ (0 : EuclideanSpace ℂ ι) r U =
      ∑ k, ∑ b : Bool,
        hullWeight (Fintype.card κ) ς (Complex.exp τ) (Complex.exp τ₁) (K k) (A k) b *
          eulerTiltExponent τ₁ (0 : EuclideanSpace ℂ ι) r U + c * (⟪r, U⟫ : ℂ) := by
  have := eulerTiltExponent_hull (ι := ι) τ τ₁ ς c K A (fun _ => 0) r U hς hA hquad hlin
  simpa using this

/-- **Natural-parameter form** (`eq:spectral-hull` before the exponent is extracted). With the
Euler trajectory `Z^E(u) = v z - (v - 1) r` (`r = r_s = z - m_s`) and natural parameter
`ϑ(u, x) = (v x, v²)`, the starting parameter `(z, 1)`, the auxiliary parameters
`ϑ(u₊, Z^E(u₊) ± N A_k d_k)` and the Euler offset `(c r, 0)` combine with the weights to
`ϑ(u, Z^E(u) + ∑ K_k d_k)`. -/
theorem hull_natural_parameter {V : Type*} [AddCommGroup V] [Module ℂ V]
    {κ : Type*} [Fintype κ] [Nonempty κ] (τ τ₁ ς c : ℂ)
    (K A : κ → ℂ) (d : κ → V) (z r : V)
    (hς : ς ≠ 0) (hA : ∀ k, A k ≠ 0)
    (hquad : ς * (Complex.exp τ₁ ^ 2 - 1) = Complex.exp τ ^ 2 - 1)
    (hlin : ς * (Complex.exp τ₁ - 1) + c = Complex.exp τ - 1) :
    (1 - ς) • ((z, 1) : V × ℂ) +
      ∑ k, ∑ b : Bool,
        hullWeight (Fintype.card κ) ς (Complex.exp τ) (Complex.exp τ₁) (K k) (A k) b •
          ((Complex.exp τ₁ • ((Complex.exp τ₁ • z - (Complex.exp τ₁ - 1) • r) +
              hullSign b • ((Fintype.card κ : ℂ) * A k) • d k), Complex.exp τ₁ ^ 2) : V × ℂ) +
      ((c • r, 0) : V × ℂ) =
    (Complex.exp τ • ((Complex.exp τ • z - (Complex.exp τ - 1) • r) + ∑ k, K k • d k),
      Complex.exp τ ^ 2) := by
  have hN : ((Fintype.card κ : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := κ)).ne'
  have hv₁ : Complex.exp τ₁ ≠ 0 := Complex.exp_ne_zero _
  set v := Complex.exp τ with hv
  set v₁ := Complex.exp τ₁ with hv₁def
  set N := Fintype.card κ with hNdef
  have hsumw := sum_hullWeight (κ := κ) ς v v₁ K A
  have hpair : ∀ k, ∑ b : Bool, hullWeight N ς v v₁ (K k) (A k) b •
      (v₁ • ((v₁ • z - (v₁ - 1) • r) + hullSign b • ((N : ℂ) * A k) • d k)) =
      (ς / N * v₁) • (v₁ • z - (v₁ - 1) • r) + (v * K k) • d k := by
    intro k
    have hAk := hA k
    rw [Fintype.sum_bool]
    simp only [hullWeight, hullSign_true, hullSign_false]
    match_scalars <;> field_simp <;> ring
  have hsum : ∑ k, ∑ b : Bool, hullWeight N ς v v₁ (K k) (A k) b •
      (v₁ • ((v₁ • z - (v₁ - 1) • r) + hullSign b • ((N : ℂ) * A k) • d k)) =
      (ς * v₁) • (v₁ • z - (v₁ - 1) • r) + v • ∑ k, K k • d k := by
    rw [Finset.sum_congr rfl (fun k _ => hpair k), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ← hNdef, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Finset.smul_sum]
    have e1 : (N : ℂ) * (ς / N * v₁) = ς * v₁ := by field_simp
    rw [e1]
    simp only [smul_smul]
  have hsnd : ∑ k, ∑ b : Bool, hullWeight N ς v v₁ (K k) (A k) b • (v₁ ^ 2) = ς * v₁ ^ 2 := by
    simp only [smul_eq_mul, ← Finset.sum_mul]
    rw [hsumw]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
    rw [hsum]
    match_scalars
    · linear_combination hquad
    · linear_combination hlin - hquad
    · rfl
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
    rw [hsnd]
    simp only [smul_eq_mul]
    linear_combination hquad

/-! ### Segments -/

/-- **Segment form, abstract.** If the exponents at two displacements `Δ`, `Δ'` have hull
representations with the same time scales and Euler-offset coefficient `c`, then the exponent at
`θ Δ + (1 - θ) Δ'` has the representation with weights `θ w_i` and `(1 - θ) w'_i` (for `0 ≤ θ ≤ 1`
a convex combination) and the same Euler-offset term. -/
theorem eulerTiltExponent_segment {κ κ' : Type*} [Fintype κ] [Fintype κ'] (τ τ₁ c θ : ℂ)
    (w : κ → ℂ) (D : κ → EuclideanSpace ℂ ι) (w' : κ' → ℂ) (D' : κ' → EuclideanSpace ℂ ι)
    (Δ Δ' : EuclideanSpace ℂ ι) (r U : EuclideanSpace ℝ ι)
    (h : eulerTiltExponent τ Δ r U =
      ∑ i, w i * eulerTiltExponent τ₁ (D i) r U + c * (⟪r, U⟫ : ℂ))
    (h' : eulerTiltExponent τ Δ' r U =
      ∑ i, w' i * eulerTiltExponent τ₁ (D' i) r U + c * (⟪r, U⟫ : ℂ)) :
    eulerTiltExponent τ (θ • Δ + (1 - θ) • Δ') r U =
      ∑ i, (θ * w i) * eulerTiltExponent τ₁ (D i) r U +
        ∑ i, ((1 - θ) * w' i) * eulerTiltExponent τ₁ (D' i) r U + c * (⟪r, U⟫ : ℂ) := by
  rw [eulerTiltExponent_affine, h, h', mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_assoc]
  ring

/-- The total weight of the segment representation is the same convex combination. -/
theorem sum_segment_weights {κ κ' : Type*} [Fintype κ] [Fintype κ'] (θ ς ς' : ℂ)
    (w : κ → ℂ) (w' : κ' → ℂ) (hw : ∑ i, w i = ς) (hw' : ∑ i, w' i = ς') :
    ∑ i, θ * w i + ∑ i, (1 - θ) * w' i = θ * ς + (1 - θ) * ς' := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, hw, hw']

/-- **Segment between two iterates from the same starting point**, with the explicit hull weights:
`Δ = ∑ K_k d_k` and `Δ' = ∑ K_k d'_k` share the weights (the weights do not depend on the update). -/
theorem eulerTiltExponent_hull_segment {κ : Type*} [Fintype κ] [Nonempty κ] (τ τ₁ ς c θ : ℂ)
    (K A : κ → ℂ) (d d' : κ → EuclideanSpace ℂ ι) (r U : EuclideanSpace ℝ ι)
    (hς : ς ≠ 0) (hA : ∀ k, A k ≠ 0)
    (hquad : ς * (Complex.exp τ₁ ^ 2 - 1) = Complex.exp τ ^ 2 - 1)
    (hlin : ς * (Complex.exp τ₁ - 1) + c = Complex.exp τ - 1) :
    eulerTiltExponent τ (θ • ∑ k, K k • d k + (1 - θ) • ∑ k, K k • d' k) r U =
      ∑ k, ∑ b : Bool,
        (θ * hullWeight (Fintype.card κ) ς (Complex.exp τ) (Complex.exp τ₁) (K k) (A k) b) *
          eulerTiltExponent τ₁ (hullSign b • ((Fintype.card κ : ℂ) * A k) • d k) r U +
      ∑ k, ∑ b : Bool,
        ((1 - θ) * hullWeight (Fintype.card κ) ς (Complex.exp τ) (Complex.exp τ₁) (K k) (A k) b) *
          eulerTiltExponent τ₁ (hullSign b • ((Fintype.card κ : ℂ) * A k) • d' k) r U +
      c * (⟪r, U⟫ : ℂ) := by
  have h1 := eulerTiltExponent_hull τ τ₁ ς c K A d r U hς hA hquad hlin
  have h2 := eulerTiltExponent_hull τ τ₁ ς c K A d' r U hς hA hquad hlin
  rw [eulerTiltExponent_affine, h1, h2]
  simp only [Finset.mul_sum, mul_add, mul_assoc]
  ring

end SqrtDiffusion.Posterior
