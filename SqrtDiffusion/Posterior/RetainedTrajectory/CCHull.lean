import SqrtDiffusion.Posterior.RetainedHull.Coefficients

/-!
# The retained hull with a computed cache (N3c', part 1)

`lem:computed-neighborhood`, algebraic part.  The cached posterior mean estimate `m̂ = m̂_s^cache` is an
arbitrary vector (its error `δ = m̂ - m_s(z)` is bounded only later).  The computed construction has

* the computed Euler trajectory `Z^E_{m̂}(u) = z + (e^{u-s} - 1) m̂` (`Predictor.directEulerCurve s z m̂`),
* the computed auxiliary points `x^{aux}_{r,±} = Z^E_{m̂}(u₊) ± ω_{u₊} C_* J ρ^r g_r`
  (`retainedTrajCCAuxPoint`; for `g = g_{ι,·}(f)` the Chebyshev coefficients of the update with the
  estimated nodal data `f`, these are the `retainedAuxPoint`s of `eq:reference-auxiliary-points`),
* the displacement of the computed iterate from the *exact-score* Euler trajectory
  `Z_u - Z^E(u) = ω_u ∑_r g_r T_r(x_ι(u)) + (e^{u-s} - 1)(m̂ - m_s)`
  (`retainedTrajCCDisplacement`).

**Hull identity with the computed offset** (`retainedTrajCC_exponent_representation`).  The exponent
of the posterior at `(u, Z_u)` relative to `ν_{s,z}` equals the hull combination of the tested
exponents at the *computed* auxiliary points plus `c_u ⟨r̂_s, U⟩` with the *computed* denoising
residual `r̂_s = z - m̂`.  The displacement `(v-1)(m̂ - m_s)` of the base point cancels exactly: the
extra terms `(v² - 1)⟨δ, U⟩` on the two sides agree because `ς (v₁² - 1) = v² - 1`
(`eulerTiltExponent_baseShift` and `sum_retainedHullWeight`).
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-! ### The computed auxiliary points -/

/-- The computed auxiliary points `x^{aux}_{r,±} = Z^E_{m̂}(u₊) ± ω_{u₊} C_* J ρ^r g_r` with the
computed Euler look-ahead point `Z^E_{m̂}(u₊) = z + (e^{3h} - 1) m̂`. -/
def retainedTrajCCAuxPoint {N : ℕ} (h Cstar ρ : ℝ) (z mhat : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) (k : Fin (N + 1) × Bool) : EuclideanSpace ℝ ι :=
  z + (Real.exp (3 * h) - 1) • mhat + retainedHullAuxDisplacement h Cstar ρ g k

/-- With the exact cache the computed auxiliary points are `retainedHullAuxPoint`. -/
theorem retainedTrajCCAuxPoint_exact (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {N : ℕ} (s h Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) :
    retainedTrajCCAuxPoint h Cstar ρ z (Channel.posteriorMean prior s z) g =
      retainedHullAuxPoint prior s h Cstar ρ z g := rfl

/-- The computed auxiliary points are the `retainedAuxPoint`s of `eq:reference-auxiliary-points`
(`Z^E_{m̂}(u₊) ± ω_{u₊} 𝒱_{ι,r}^{(ρ)} f`, `ω_{u₊} = sinh(3h)`) built from the nodal data `v = f` of the
update, with the computed Euler look-ahead point `Z^E_{m̂}(u₊)`. -/
theorem retainedTrajCCAuxPoint_eq_retainedAuxPoint {N M : ℕ} (hN : 0 < N) (s h Cstar ρ : ℝ)
    (x : Fin (M + 1) → ℝ) (v : Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)
    (z mhat : EuclideanSpace ℝ ι) (i : Fin M) (r : Fin (N + 1)) (σ : Bool) :
    retainedTrajCCAuxPoint h Cstar ρ z mhat
        (fun r => Predictor.retainedCoefficient hN s x v i r) (r, σ) =
      Predictor.retainedAuxPoint hN s x v Cstar ρ (Real.sinh (3 * h)) (hullAuxSign σ)
        (Predictor.directEulerCurve s z mhat (s + 3 * h)) i r := by
  unfold retainedTrajCCAuxPoint retainedHullAuxDisplacement Predictor.retainedAuxPoint
    Predictor.retainedScaledCoefficient Predictor.directEulerCurve
  have e : s + 3 * h - s = 3 * h := by ring
  rw [e, smul_smul]
  congr 2
  ring

/-- The displacement of a computed auxiliary point from the *exact-score* Euler look-ahead point:
the auxiliary displacement plus `(e^{3h} - 1)(m̂ - m_s)`. -/
theorem retainedTrajCCAuxPoint_displacement (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {N : ℕ} (s h Cstar ρ : ℝ) (z mhat : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) (k : Fin (N + 1) × Bool) :
    channelPosteriorPairDisplacement prior s (s + 3 * h) z
        (retainedTrajCCAuxPoint h Cstar ρ z mhat g k) =
      retainedHullAuxDisplacement h Cstar ρ g k +
        (Real.exp (3 * h) - 1) • (mhat - Channel.posteriorMean prior s z) := by
  unfold channelPosteriorPairDisplacement retainedTrajCCAuxPoint
  have e : s + 3 * h - s = 3 * h := by ring
  rw [e]
  module

/-! ### The displacement of the computed iterate -/

/-- The displacement `(e^{u-s} - 1) δ` of the base point of the computed Euler trajectory from the
exact-score one, `δ = m̂ - m_s(z)`, complexified. -/
def retainedTrajCCBaseShift (s : ℝ) (δ : EuclideanSpace ℝ ι) (u : ℂ) : EuclideanSpace ℂ ι :=
  (Complex.exp (u - (s : ℂ)) - 1) • realEuclideanComplexification δ

/-- The displacement of the computed iterate `Z_u = Z^E_{m̂}(u) + ω_u ∑_r g_r T_r(x_ι(u))` from the
exact-score Euler trajectory `Z^E(u)`: `ω_u ∑_r g_r T_r(x_ι(u)) + (e^{u-s} - 1) δ`. -/
def retainedTrajCCDisplacement {N : ℕ} (s a b : ℝ) (g : Fin (N + 1) → EuclideanSpace ℝ ι)
    (δ : EuclideanSpace ℝ ι) (u : ℂ) : EuclideanSpace ℂ ι :=
  retainedHullDisplacement s a b g u + retainedTrajCCBaseShift s δ u

/-- At `δ = 0` (exact cache) the displacement is `retainedHullDisplacement`. -/
theorem retainedTrajCCDisplacement_zero {N : ℕ} (s a b : ℝ)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) (u : ℂ) :
    retainedTrajCCDisplacement s a b g (0 : EuclideanSpace ℝ ι) u =
      retainedHullDisplacement s a b g u := by
  simp [retainedTrajCCDisplacement, retainedTrajCCBaseShift]

/-! ### The algebra of the base shift -/

/-- **Shifting the base point.**  Moving the residual from `r` to `r + δ` and the displacement by
`(e^τ - 1) δ` changes the exponent by `(e^{2τ} - 1) ⟨δ, U⟩`. -/
theorem eulerTiltExponent_baseShift (τ : ℂ) (D : EuclideanSpace ℂ ι) (r δ U : EuclideanSpace ℝ ι) :
    eulerTiltExponent τ (D + (Complex.exp τ - 1) • realEuclideanComplexification δ) (r + δ) U =
      eulerTiltExponent τ D r U + (Complex.exp τ ^ 2 - 1) * (⟪δ, U⟫ : ℂ) := by
  unfold eulerTiltExponent
  rw [complexBilinearRealDot_add, complexBilinearRealDot_smul,
    complexBilinearRealDot_complexification, inner_add_left]
  push_cast
  ring

/-- The complex displacement of a computed auxiliary point from the exact-score Euler point is the
complexified auxiliary displacement plus the base shift `(e^{3h} - 1) δ`. -/
theorem retainedTrajCC_aux_shift {N : ℕ} (h Cstar ρ : ℝ) (g : Fin (N + 1) → EuclideanSpace ℝ ι)
    (δ : EuclideanSpace ℝ ι) (k : Fin (N + 1) × Bool) :
    realEuclideanComplexification (retainedHullAuxDisplacement h Cstar ρ g k +
        (Real.exp (3 * h) - 1) • δ) =
      realEuclideanComplexification (retainedHullAuxDisplacement h Cstar ρ g k) +
        (Complex.exp (((3 * h : ℝ)) : ℂ) - 1) • realEuclideanComplexification δ := by
  rw [map_add, map_smul, ← Complex.ofReal_exp, ← Complex.coe_smul]
  congr 2
  push_cast
  rfl

/-- The tested exponent at a computed auxiliary point, as a complex Euler exponent with the
*computed* residual `r̂ = z - m̂` and the auxiliary displacement from the computed Euler look-ahead
point, plus `(e^{6h} - 1) ⟨δ, U⟩`. -/
theorem retainedTrajCC_aux_exponent (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {N : ℕ} (s h Cstar ρ : ℝ) (z mhat : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) (k : Fin (N + 1) × Bool) (y : EuclideanSpace ℝ ι) :
    ((trajTestedExponent prior s z (hullTestedTime s h)
        (retainedTrajCCAuxPoint h Cstar ρ z mhat g) k y : ℝ) : ℂ) =
      eulerTiltExponent (((3 * h : ℝ)) : ℂ)
          (realEuclideanComplexification (retainedHullAuxDisplacement h Cstar ρ g k))
          (z - mhat) (Channel.posteriorFluctuation prior s z y) +
        (Complex.exp (((3 * h : ℝ)) : ℂ) ^ 2 - 1) *
          ((⟪mhat - Channel.posteriorMean prior s z,
            Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ) := by
  unfold trajTestedExponent channelTestedExponent
  rw [← channelComplexTiltExponent_real]
  unfold channelComplexTiltExponent channelComplexRealParameter
  simp only [hullTestedTime]
  rw [retainedTrajCCAuxPoint_displacement prior s h Cstar ρ z mhat g k,
    retainedTrajCC_aux_shift]
  have hτ : (((s + 3 * h) - s : ℝ) : ℂ) = (((3 * h : ℝ)) : ℂ) := by
    congr 1; ring
  rw [hτ]
  have hr : z - Channel.posteriorMean prior s z = (z - mhat) + (mhat - Channel.posteriorMean prior s z) :=
    by abel
  rw [hr]
  exact eulerTiltExponent_baseShift _ _ _ _ _

/-- **Hull identity with the computed offset** (`lem:computed-neighborhood`, display after
`eq:euler-offset`).  For every complex `u` with `ς(u) ≠ 0`, every cache `m̂`, every coefficient array
`g` and every `y`: the exponent of the complex tilt of `ν_{s,z}` at `(u - s, Z_u - Z^E(u))`, where
`Z_u = Z^E_{m̂}(u) + ω_u ∑_r g_r T_r(x_ι(u))` is the computed iterate, is the hull combination (retained
weights `ς_{r,±}(u)`) of the real tested exponents at the *computed* auxiliary points plus the
Euler-offset term `c_u ⟨r̂_s, U⟩` with `r̂_s = z - m̂`.  The displacement `(v_u - 1)(m̂ - m_s)` of the
base point is absorbed exactly. -/
theorem retainedTrajCC_exponent_representation (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] {N : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h) {Cstar ρ : ℝ}
    (hC : 0 < Cstar) (hρ : 0 < ρ) (a b : ℝ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (z mhat : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z
        (u - (s : ℂ), retainedTrajCCDisplacement s a b g (mhat - Channel.posteriorMean prior s z) u)
        y =
      ∑ k : Fin (N + 1) × Bool, retainedHullWeightsAt N s h Cstar ρ a b u k *
          ((trajTestedExponent prior s z (hullTestedTime s h)
            (retainedTrajCCAuxPoint h Cstar ρ z mhat g) k y : ℝ) : ℂ) +
        Predictor.hullEulerOffset s h u *
          ((⟪z - mhat, Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ) := by
  set δ : EuclideanSpace ℝ ι := mhat - Channel.posteriorMean prior s z with hδ
  set U := Channel.posteriorFluctuation prior s z y with hU
  have hr : z - Channel.posteriorMean prior s z = (z - mhat) + δ := by
    rw [hδ]; abel
  have hlhs : channelComplexTiltExponent prior s z
      (u - (s : ℂ), retainedTrajCCDisplacement s a b g δ u) y =
      eulerTiltExponent (u - (s : ℂ)) (retainedHullDisplacement s a b g u) (z - mhat) U +
        (Complex.exp (u - (s : ℂ)) ^ 2 - 1) * (⟪δ, U⟫ : ℂ) := by
    unfold channelComplexTiltExponent retainedTrajCCDisplacement retainedTrajCCBaseShift
    simp only
    rw [hr]
    exact eulerTiltExponent_baseShift _ _ _ _ _
  rw [hlhs, retainedHull_eulerTiltExponent_representation s hh hC hρ a b u hς g (z - mhat) U]
  simp only [retainedTrajCC_aux_exponent prior s h Cstar ρ z mhat g _ y, ← hδ, ← hU, mul_add,
    Finset.sum_add_distrib]
  have hsumw : ∑ k : Fin (N + 1) × Bool, retainedHullWeightsAt N s h Cstar ρ a b u k =
      Predictor.hullTotalWeight s h u := by
    rw [Fintype.sum_prod_type]
    exact Predictor.sum_retainedHullWeight N s h Cstar ρ a b u
  have hq := Predictor.hullTotalWeight_mul_sub_one (s := s) hh u
  have hq' : Predictor.hullTotalWeight s h u * (Complex.exp (((3 * h : ℝ)) : ℂ) ^ 2 - 1) =
      Complex.exp (u - (s : ℂ)) ^ 2 - 1 := hq
  have hcomb : ∑ k : Fin (N + 1) × Bool, retainedHullWeightsAt N s h Cstar ρ a b u k *
      ((Complex.exp (((3 * h : ℝ)) : ℂ) ^ 2 - 1) * (⟪δ, U⟫ : ℂ)) =
      (Complex.exp (u - (s : ℂ)) ^ 2 - 1) * (⟪δ, U⟫ : ℂ) := by
    rw [← Finset.sum_mul, hsumw, ← mul_assoc, hq']
  rw [hcomb]
  simp only [retainedHullWeightsAt]
  ring


/-! ### The likelihood with a general tilt direction -/

section Likelihood

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]

/-- The centred statistics of the hull exponent with tilt direction `r`: `none ↦ ⟨r, U⟩`
(the Euler-offset tilt, `r = r̂_s = z - m̂` in the computed construction), `some i ↦ f_i - E_s f_i`
(the centred tested exponents, as in `trajStat`). -/
def retainedTrajCCStat (s : ℝ) (z r : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) : Option κ → EuclideanSpace ℝ ι → ℝ
  | none => fun y => ⟪r, Channel.posteriorFluctuation prior s z y⟫
  | some i => trajStat prior s z u x (some i)

/-- With the exact residual `r_s = z - m_s(z)` the statistics are `trajStat`. -/
theorem retainedTrajCCStat_exact (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) :
    retainedTrajCCStat prior s z (z - Channel.posteriorMean prior s z) u x =
      trajStat prior s z u x := by
  funext i
  cases i <;> rfl

/-- **The likelihood `H_u` with tilt direction `r`**: the normalized exponential of
`Φ_u = ∑_i σ_i (f_i - E_s f_i) + c ⟨r, U⟩` relative to `ν_{s,z}`. -/
def retainedTrajCCLikelihood (s : ℝ) (z r : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ) : EuclideanSpace ℝ ι → ℂ :=
  normalizedDensity (Channel.posterior prior s z)
    (fun y => Complex.exp (hullExponent (trajCoeff σ c) (retainedTrajCCStat prior s z r u x) y))

/-- With the exact residual the likelihood is `hullLikelihood`. -/
theorem retainedTrajCCLikelihood_exact (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ) :
    retainedTrajCCLikelihood prior s z (z - Channel.posteriorMean prior s z) u x σ c =
      hullLikelihood prior s z u x σ c := by
  unfold retainedTrajCCLikelihood hullLikelihood
  rw [retainedTrajCCStat_exact]

theorem hullExponent_retainedTrajCCStat (s : ℝ) (z r : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ) (y : EuclideanSpace ℝ ι) :
    hullExponent (trajCoeff σ c) (retainedTrajCCStat prior s z r u x) y =
      c * ((⟪r, Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ) +
      ∑ i, σ i * (((trajTestedExponent prior s z u x i y -
        ∫ y', trajTestedExponent prior s z u x i y' ∂Channel.posterior prior s z : ℝ)) : ℂ) := by
  unfold hullExponent
  rw [Fintype.sum_option]
  rfl

/-- **The computed likelihood is the actual complex tilt density.**  If the exponent of the actual
complex tilt at `p` is the hull combination `∑ σ_i f_i + c ⟨r, U⟩` of the tested exponents, then the
likelihood with tilt direction `r` is the normalized density of the actual tilt at `p`. -/
theorem retainedTrajCCLikelihood_eq_channelComplexTiltDensity (s : ℝ) (z r : EuclideanSpace ℝ ι)
    (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ) (p : EulerTiltParameter ι)
    (hrep : ∀ y, channelComplexTiltExponent prior s z p y =
      ∑ i, σ i * ((trajTestedExponent prior s z u x i y : ℝ) : ℂ) +
        c * ((⟪r, Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ)) :
    retainedTrajCCLikelihood prior s z r u x σ c = channelComplexTiltDensity prior s z p := by
  set μ := Channel.posterior prior s z with hμ
  set E0 : ℂ := ∑ i, σ i * ((∫ y', trajTestedExponent prior s z u x i y' ∂μ : ℝ) : ℂ) with hE0
  have hexp : ∀ y, Complex.exp (channelComplexTiltExponent prior s z p y) =
      Complex.exp E0 * Complex.exp (hullExponent (trajCoeff σ c)
        (retainedTrajCCStat prior s z r u x) y) := by
    intro y
    rw [← Complex.exp_add, hrep y, hullExponent_retainedTrajCCStat]
    congr 1
    simp only [hE0, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  unfold retainedTrajCCLikelihood channelComplexTiltDensity
  simp only [hexp]
  exact (normalizedDensity_const_mul μ (Complex.exp_ne_zero E0) _).symm

/-- **The computed hull likelihood is the density of the posterior at the computed iterate**
(`lem:computed-neighborhood`): with the retained weights `ς_{r,±}(u)`, the Euler offset `c_u`, the
computed residual `r̂_s = z - m̂` and the tested family at the computed auxiliary points, the
likelihood is the density of the complex tilt of `ν_{s,z}` at `(u - s, Z_u - Z^E(u))`,
`Z_u = Z^E_{m̂}(u) + ω_u ∑_r g_r T_r(x_ι(u))`. -/
theorem retainedTrajCCLikelihood_eq {N : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h) {Cstar ρ : ℝ}
    (hC : 0 < Cstar) (hρ : 0 < ρ) (a b : ℝ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (z mhat : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) :
    retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
        (retainedTrajCCAuxPoint h Cstar ρ z mhat g)
        (retainedHullWeightsAt N s h Cstar ρ a b u) (Predictor.hullEulerOffset s h u) =
      channelComplexTiltDensity prior s z
        (u - (s : ℂ), retainedTrajCCDisplacement s a b g (mhat - Channel.posteriorMean prior s z) u) :=
  retainedTrajCCLikelihood_eq_channelComplexTiltDensity prior s z _ _ _ _ _ _
    (fun y => retainedTrajCC_exponent_representation prior s hh hC hρ a b u hς z mhat g y)

end Likelihood

end SqrtDiffusion.Posterior
