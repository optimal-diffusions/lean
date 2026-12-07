import SqrtDiffusion.Posterior.DyadicKLExponent

/-!
# The dyadic comparison inequality (manuscript `lem:dyadic-kl-certificate`, abstract part)

Under a uniform bound `|k_θ| ≤ K` on `[0,1]` for `k_θ = E_θH - E_0H` (here `H̃ = r̂·W`), the quadrature
`S = ∑_{j=1}^{J+1} w_j g_j` with `g_j = E_{ν_j}Φ̃ - E_{ν_0}Φ̃` and `w_j = θ_j - θ_{j-1}` satisfies
`KL(ν_0‖ν_{J+1}) - K(v_+-1)²/2 ≤ S ≤ 2KL(ν_0‖ν_{J+1}) + (3/2)K(v_+-1)² + 2^{-J} g_{J+1}`,
and `g_{J+1} ≤ (v_+-1)K + (v_+²-1)/2 · E_0|W|²`.
The bound on `K` and the bound on `E_0|W|²` come from the forward posterior moments
(`DyadicKLCertificate`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {vp : ℝ}

/-- The quadrature `S*_KL = ∑_{j=1}^{J+1} w_j g_j` of `eq:kl-quadrature-scalars`, with
`g_j = E_{ν_j}Φ̃ - E_{ν_0}Φ̃`. -/
def klQuadratureSum (s : ℝ) (z mhat : EuclideanSpace ℝ ι) (vp : ℝ) (J : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (J + 1), klWidth J i * klG prior s z mhat vp (klNode J (i + 1))

theorem klEntropy_node_zero (J : ℕ) :
    klPhiEntropy prior s z mhat vp (klNode J 0) = 0 := by
  rw [klNode_zero]
  unfold klPhiEntropy
  rw [klPosterior_zero]
  simp

/-- `g_{J+1}` is at most `(v_+-1)K + (v_+²-1)/2 · E_0|W|²`. -/
theorem klG_one_le (hvp : 1 ≤ vp) {K : ℝ} (hK : |klK prior s z mhat vp 1| ≤ K) :
    klG prior s z mhat vp 1 ≤
      (vp - 1) * K + (vp ^ 2 - 1) / 2 *
        ∫ y, ‖Tests.cachedSignal s mhat y‖ ^ 2 ∂Channel.posterior prior s z := by
  have hphi : ∀ y, klPhi s z mhat vp y =
      (vp - 1) * klH s z mhat y - (vp ^ 2 - 1) / 2 * ‖Tests.cachedSignal s mhat y‖ ^ 2 := by
    intro y; rfl
  have hint (ν : Measure (EuclideanSpace ℝ ι)) (t : ℝ) (w : EuclideanSpace ℝ ι)
      (hν : ν = Channel.posterior prior t w) :
      ∫ y, klPhi s z mhat vp y ∂ν = (vp - 1) * ∫ y, klH s z mhat y ∂ν -
        (vp ^ 2 - 1) / 2 * ∫ y, ‖Tests.cachedSignal s mhat y‖ ^ 2 ∂ν := by
    subst hν
    simp_rw [hphi]
    rw [integral_sub ((integrable_klH prior t w).const_mul _)
      ((integrable_klWsq prior t w).const_mul _), integral_const_mul, integral_const_mul]
  have h1 := hint (klPosterior prior s z mhat vp 1) _ _ rfl
  have h0 := hint (Channel.posterior prior s z) s z rfl
  have hnn : 0 ≤ ∫ y, ‖Tests.cachedSignal s mhat y‖ ^ 2 ∂klPosterior prior s z mhat vp 1 :=
    integral_nonneg fun y => by positivity
  have hvp1 : 0 ≤ vp - 1 := by linarith
  have hvp2 : 0 ≤ (vp ^ 2 - 1) / 2 := by nlinarith
  have hk : klK prior s z mhat vp 1 ≤ K := (le_abs_self _).trans hK
  unfold klG klK at *
  rw [h1, h0]
  nlinarith [mul_nonneg hvp2 hnn, mul_le_mul_of_nonneg_left hk hvp1]

/-- **Dyadic comparison** (both inequalities of `eq:dyadic-kl-comparison`, with explicit error
terms), under a uniform bound on `k_θ`. -/
theorem dyadicKL_comparison (hvp : 1 ≤ vp) (J : ℕ) (hJ : 1 ≤ J) {K : ℝ}
    (hK : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → |klK prior s z mhat vp θ| ≤ K) :
    klPhiEntropy prior s z mhat vp 1 - K * ((vp - 1) ^ 2 / 2) ≤
        klQuadratureSum prior s z mhat vp J ∧
      klQuadratureSum prior s z mhat vp J ≤
        2 * klPhiEntropy prior s z mhat vp 1 + 3 / 2 * (K * (vp - 1) ^ 2) +
          (1 / 2 : ℝ) ^ J * klG prior s z mhat vp 1 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 le_rfl zero_le_one)
  set φ : ℕ → ℝ := fun i => klPhiEntropy prior s z mhat vp (klNode J i) with hφ
  set g : ℕ → ℝ := fun i => klG prior s z mhat vp (klNode J i) with hg
  set ε : ℕ → ℝ := fun i => K * |klGamma vp (klNode J (i + 1)) - klGamma vp (klNode J i)| with hε
  have hε0 : ∀ i, 0 ≤ ε i := fun i => mul_nonneg hK0 (abs_nonneg _)
  have hεsum : ∑ i ∈ Finset.range (J + 1), ε i ≤ K * ((vp - 1) ^ 2 / 2) := by
    rw [hε]
    simp only
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_klGamma_diff_le hvp J) hK0
  have hnode0 : ∀ i, 0 ≤ klNode J i := fun i => (klNode_mem_Icc J i).1
  have hnode1 : ∀ i, klNode J i ≤ 1 := fun i => (klNode_mem_Icc J i).2
  have hU : ∀ i, i ≤ J → φ (i + 1) - φ i ≤ klWidth J i * g (i + 1) + ε i := by
    intro i _
    have h := klEntropy_sub_le prior (s := s) (z := z) (mhat := mhat) hvp (hnode0 i) (hnode0 (i + 1))
    have hk := hK _ (hnode0 (i + 1)) (hnode1 (i + 1))
    have hprod : (klGamma vp (klNode J (i + 1)) - klGamma vp (klNode J i)) *
        klK prior s z mhat vp (klNode J (i + 1)) ≤ ε i := by
      calc _ ≤ |(klGamma vp (klNode J (i + 1)) - klGamma vp (klNode J i)) *
            klK prior s z mhat vp (klNode J (i + 1))| := le_abs_self _
        _ = |klGamma vp (klNode J (i + 1)) - klGamma vp (klNode J i)| *
            |klK prior s z mhat vp (klNode J (i + 1))| := abs_mul _ _
        _ ≤ |klGamma vp (klNode J (i + 1)) - klGamma vp (klNode J i)| * K :=
            mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ = ε i := by rw [hε]; ring
    have hw : klNode J (i + 1) - klNode J i = klWidth J i := rfl
    simp only [hφ, hg]
    rw [hw] at h
    linarith
  have hL : ∀ j, 1 ≤ j → j ≤ J → klWidth J j * g j ≤ φ (j + 1) - φ j + ε j := by
    intro j _ _
    have h := klEntropy_sub_ge prior (s := s) (z := z) (mhat := mhat) hvp (hnode0 j) (hnode0 (j + 1))
    have hk := hK _ (hnode0 j) (hnode1 j)
    have hprod : -ε j ≤ (klGamma vp (klNode J (j + 1)) - klGamma vp (klNode J j)) *
        klK prior s z mhat vp (klNode J j) := by
      have : |(klGamma vp (klNode J (j + 1)) - klGamma vp (klNode J j)) *
            klK prior s z mhat vp (klNode J j)| ≤ ε j := by
        calc _ = |klGamma vp (klNode J (j + 1)) - klGamma vp (klNode J j)| *
            |klK prior s z mhat vp (klNode J j)| := abs_mul _ _
          _ ≤ |klGamma vp (klNode J (j + 1)) - klGamma vp (klNode J j)| * K :=
            mul_le_mul_of_nonneg_left hk (abs_nonneg _)
          _ = ε j := by rw [hε]; ring
      exact (abs_le.mp this).1
    have hw : klNode J (j + 1) - klNode J j = klWidth J j := rfl
    simp only [hφ, hg]
    rw [hw] at h
    linarith
  have hφ0 : φ 0 = 0 := klEntropy_node_zero prior (s := s) (z := z) (mhat := mhat) (vp := vp) J
  have hφJ1 : φ (J + 1) = klPhiEntropy prior s z mhat vp 1 := by
    simp only [hφ, klNode_succ_self]
  have hgJ1 : g (J + 1) = klG prior s z mhat vp 1 := by
    simp only [hg, klNode_succ_self]
  have hS : klQuadratureSum prior s z mhat vp J =
      ∑ i ∈ Finset.range (J + 1), klWidth J i * g (i + 1) := rfl
  constructor
  · have h := dyadic_sum_ge (J := J) φ g ε hU
    rw [hφ0, hφJ1, ← hS] at h
    linarith
  · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    have h := dyadic_sum_le (J' := J') φ g ε hε0 hL
    -- interior term for φ_J
    have hint := klEntropy_le_interior prior (s := s) (z := z) (mhat := mhat) hvp (hnode0 (J' + 1)) (hnode1 (J' + 1))
    have hkJ := hK _ (hnode0 (J' + 1)) (hnode1 (J' + 1))
    have hγ0 := klGamma_nonneg hvp (hnode0 (J' + 1)) (hnode1 (J' + 1))
    have hγ1 := klGamma_le hvp (hnode0 (J' + 1)) (hnode1 (J' + 1))
    have hφ1 : 0 ≤ φ 1 := klEntropy_nonneg prior _
    have hφJ : 0 ≤ klPhiEntropy prior s z mhat vp 1 := klEntropy_nonneg prior _
    have hθφ : klNode (J' + 1) (J' + 1) * klPhiEntropy prior s z mhat vp 1 ≤
        klPhiEntropy prior s z mhat vp 1 :=
      mul_le_of_le_one_left hφJ (hnode1 _)
    have hγk : klGamma vp (klNode (J' + 1) (J' + 1)) *
        klK prior s z mhat vp (klNode (J' + 1) (J' + 1)) ≤ ((vp - 1) ^ 2 / 2) * K := by
      calc _ ≤ klGamma vp (klNode (J' + 1) (J' + 1)) * K :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hkJ) hγ0
        _ ≤ ((vp - 1) ^ 2 / 2) * K := mul_le_mul_of_nonneg_right hγ1 hK0
    have hφJ' : φ (J' + 1) ≤ klPhiEntropy prior s z mhat vp 1 + ((vp - 1) ^ 2 / 2) * K := by
      simp only [hφ]
      linarith
    have hφJ2 : φ (J' + 2) = klPhiEntropy prior s z mhat vp 1 := by
      simpa using hφJ1
    have hgJ2 : g (J' + 2) = klG prior s z mhat vp 1 := by
      simpa using hgJ1
    have hεsum' : ∑ i ∈ Finset.range (J' + 2), ε i ≤ K * ((vp - 1) ^ 2 / 2) := hεsum
    rw [hφJ2, hgJ2, klWidth_self] at h
    rw [hS]
    nlinarith [h, hφJ', hφ1, hεsum']

end SqrtDiffusion.Posterior
