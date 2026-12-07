import SqrtDiffusion.Posterior.RetainedHull.Scalar
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Representation
import SqrtDiffusion.Predictor.Retained.Picard

/-!
# Natural-parameter (hull) representation of the retained iterates

`lem:natural-parameter-representation` of the manuscript for the retained nested construction at a
generic ellipse parameter `ρ` (`ρ_J` and `ρ_*`).  For `u` in the ellipse `E_ρ(I_ι)` of the
subinterval `I_ι = [a, b]` the iterate satisfies
`Z^{[k+1]}_u - Z^E(u) = ω_u ∑_r g_{ι,r} T_r(x_ι(u))` with `ω_u = sinh(u - s)`
(`retainedCorrection_expansion`), and the auxiliary points are
`x^{aux}_{ι,r,±} = Z^E(u₊) ± C_* ω_{u₊} J ρ^r g_{ι,r}` (`eq:reference-auxiliary-points`,
`eq:scaled-chebyshev-coefficient`; `J = N + 1`, `ω_{u₊} = sinh(3h)`).  The weights are
`ς_{r,±}(u) = ς(u)/(2J)(1 ± T_r(x_ι(u))/(C_* ρ^r))` (`retainedHullWeight`).

This is the generic identity `eulerTiltExponent_hull` of `Posterior/HullExponent.lean` with
`K_r = ω_u T_r(x_ι(u))` and `A_r = ω_{u₊} C_* ρ^r`: the hypothesis `v K/(ς v₁ A) = T_r/(C_* ρ^r)`
is the `ω`-normalization `ς v₁ ω_{u₊} = v_u ω_u` (`Predictor.retainedHull_totalWeight_mul_omega`).

* `retainedHull_eulerTiltExponent_representation`: the algebraic identity for arbitrary `r, U`
  (so also for the computed denoising residual `r̂_s = z - m̂_s^cache`);
* `retainedHull_exponent_representation`, `retainedHullLikelihood_eq`: the exact-score form
  (`r = r_s = z - m_s(z)`) for `channelComplexTiltExponent` / the likelihood `H_u`;
* `retainedHull_natural_parameter`: `eq:spectral-hull` in natural-parameter form;
* the real-time identification with the retained Picard iterate and with `retainedAuxPoint`.
-/

noncomputable section

open MeasureTheory Set Polynomial
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-! ### The objects -/

/-- The complexified normalized correction on the subinterval `[a, b]`:
`ω_u ∑_r g_r T_r(x_ι(u))` with `ω_u = sinh(u - s)` and `x_ι(u) = Predictor.panelCoordinateC a b u`.
For real `u ∈ [a, b]` and `g_r = g_{ι,r}` this is `Z^{[k+1]}_u - Z^E(u)`
(`retainedHullDisplacement_ofReal`, `retainedPicard_succ_sub_euler_eq_hull`). -/
def retainedHullDisplacement {N : ℕ} (s a b : ℝ) (g : Fin (N + 1) → EuclideanSpace ℝ ι) (u : ℂ) :
    EuclideanSpace ℂ ι :=
  Complex.sinh (u - (s : ℂ)) •
    Predictor.chebyshevReconstructC a b (fun r => realEuclideanComplexification (g r)) u

/-- The auxiliary displacements from the Euler look-ahead point:
`± ω_{u₊} C_* J ρ^r g_r` with `J = N + 1`, `ω_{u₊} = sinh(3h)`
(`eq:scaled-chebyshev-coefficient`). -/
def retainedHullAuxDisplacement {N : ℕ} (h Cstar ρ : ℝ) (g : Fin (N + 1) → EuclideanSpace ℝ ι)
    (k : Fin (N + 1) × Bool) : EuclideanSpace ℝ ι :=
  (hullAuxSign k.2 * (Real.sinh (3 * h) * (Cstar * ((N + 1 : ℕ) : ℝ) * ρ ^ (k.1 : ℕ)))) • g k.1

section Prior

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The auxiliary points `x^{aux}_{r,±} = Z^E(u₊) ± ω_{u₊} C_* J ρ^r g_r`
(`eq:reference-auxiliary-points`), with `Z^E(u₊) = z + (e^{3h} - 1) m_s(z)`. -/
def retainedHullAuxPoint {N : ℕ} (s h Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) (k : Fin (N + 1) × Bool) : EuclideanSpace ℝ ι :=
  z + (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z +
    retainedHullAuxDisplacement h Cstar ρ g k

theorem retainedHullAuxPoint_displacement {N : ℕ} (s h Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) (k : Fin (N + 1) × Bool) :
    channelPosteriorPairDisplacement prior s (s + 3 * h) z
        (retainedHullAuxPoint prior s h Cstar ρ z g k) =
      retainedHullAuxDisplacement h Cstar ρ g k := by
  unfold channelPosteriorPairDisplacement retainedHullAuxPoint
  have e : s + 3 * h - s = 3 * h := by ring
  rw [e]
  module

end Prior

/-- The weights at `u`, indexed by the pairs `(r, ±)`. -/
def retainedHullWeightsAt (N : ℕ) (s h Cstar ρ a b : ℝ) (u : ℂ) : Fin (N + 1) × Bool → ℂ :=
  fun k => Predictor.retainedHullWeight N s h Cstar ρ a b k.1 k.2 u

/-! ### Unfolding the displacement -/

theorem retainedHullDisplacement_eq_sum {N : ℕ} (s a b : ℝ) (g : Fin (N + 1) → EuclideanSpace ℝ ι)
    (u : ℂ) :
    retainedHullDisplacement s a b g u =
      ∑ r : Fin (N + 1), (Complex.sinh (u - (s : ℂ)) *
        (Chebyshev.T ℂ ((r : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u)) •
          realEuclideanComplexification (g r) := by
  unfold retainedHullDisplacement Predictor.chebyshevReconstructC
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul]

theorem retainedHullDisplacement_zero {N : ℕ} (s a b : ℝ) (u : ℂ) :
    retainedHullDisplacement (N := N) s a b (fun _ => (0 : EuclideanSpace ℝ ι)) u = 0 := by
  rw [retainedHullDisplacement_eq_sum]
  simp

/-- At real times the complexified displacement is the complexification of the real
normalized expansion `ω_u ∑_r g_r T_r(x_ι(u))` of `retainedCorrection_expansion`. -/
theorem retainedHullDisplacement_ofReal {N : ℕ} (s a b : ℝ) (g : Fin (N + 1) → EuclideanSpace ℝ ι)
    (u : ℝ) :
    retainedHullDisplacement s a b g (u : ℂ) =
      realEuclideanComplexification
        (Real.sinh (u - s) • Predictor.chebyshevReconstruct a b g u) := by
  unfold retainedHullDisplacement
  rw [Predictor.chebyshevReconstructC_ofReal]
  have e1 : Complex.sinh ((u : ℂ) - (s : ℂ)) = ((Real.sinh (u - s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, Complex.ofReal_sinh]
  rw [e1, Complex.coe_smul, map_smul]
  congr 1
  unfold Predictor.chebyshevReconstruct
  simp only [map_sum, map_smul]

/-! ### The scalar bridge to the generic hull weights -/

/-- The retained weights are the generic weights `hullWeight` with
`K_r = ω_u T_r(x_ι(u))` and `A_r = ω_{u₊} C_* ρ^r`. -/
theorem retainedHullWeight_eq_hullWeight {N : ℕ} {s h Cstar ρ a b : ℝ} {u : ℂ} (hh : 0 < h)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (r : Fin (N + 1)) (σ : Bool) :
    hullWeight (N + 1) (Predictor.hullTotalWeight s h u) (Complex.exp (u - (s : ℂ)))
        (Complex.exp (((3 * h : ℝ)) : ℂ))
        (Complex.sinh (u - (s : ℂ)) *
          (Chebyshev.T ℂ ((r : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u))
        (((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (r : ℕ) : ℝ)) : ℂ)) σ =
      Predictor.retainedHullWeight N s h Cstar ρ a b r σ u := by
  have key : Predictor.hullTotalWeight s h u * Complex.exp (((3 * h : ℝ)) : ℂ) *
      ((Real.sinh (3 * h) : ℝ) : ℂ) =
      Complex.exp (u - (s : ℂ)) * Complex.sinh (u - (s : ℂ)) :=
    Predictor.retainedHull_totalWeight_mul_omega hh u
  have hv : Complex.exp (u - (s : ℂ)) * Complex.sinh (u - (s : ℂ)) ≠ 0 := by
    rw [← key]
    exact mul_ne_zero (mul_ne_zero hς (Complex.exp_ne_zero _))
      (by exact_mod_cast Predictor.retainedHull_sinh_three_ne_zero hh)
  have e2 : Predictor.hullTotalWeight s h u * Complex.exp (((3 * h : ℝ)) : ℂ) *
      (((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (r : ℕ) : ℝ)) : ℂ)) =
      (Complex.exp (u - (s : ℂ)) * Complex.sinh (u - (s : ℂ))) *
        (((Cstar * ρ ^ (r : ℕ) : ℝ)) : ℂ) := by
    rw [← key]; ring
  have e1 : Complex.exp (u - (s : ℂ)) * (Complex.sinh (u - (s : ℂ)) *
      (Chebyshev.T ℂ ((r : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u)) =
      (Complex.exp (u - (s : ℂ)) * Complex.sinh (u - (s : ℂ))) *
        (Chebyshev.T ℂ ((r : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u) := by ring
  unfold hullWeight Predictor.retainedHullWeight
  rw [e1, e2, mul_div_mul_left _ _ hv]
  rfl

/-! ### The generic algebraic identity -/

/-- The complex auxiliary displacement of the generic identity is the complexification of the real
displacement `± ω_{u₊} C_* J ρ^r g_r`. -/
theorem retainedHull_aux_smul {N : ℕ} (h Cstar ρ : ℝ) (g : Fin (N + 1) → EuclideanSpace ℝ ι)
    (k : Fin (N + 1) × Bool) :
    hullSign k.2 • (((Fintype.card (Fin (N + 1)) : ℕ) : ℂ) *
        (((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k.1 : ℕ) : ℝ)) : ℂ))) •
      realEuclideanComplexification (g k.1) =
      realEuclideanComplexification (retainedHullAuxDisplacement h Cstar ρ g k) := by
  unfold retainedHullAuxDisplacement
  rw [map_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  rcases k with ⟨r, b⟩
  cases b <;> simp [hullSign, hullAuxSign, Fintype.card_fin] <;> ring

/-- **`lem:natural-parameter-representation` (algebraic form, `eq:spectral-hull`).**  For every
complex `u` with `ς(u) ≠ 0`, every coefficient vector `g = (g_{ι,r})` and every `r, U`: the
exponent at the displacement `Z_u - Z^E(u) = ω_u ∑_r g_r T_r(x_ι(u))` is the weighted sum of the
exponents at the auxiliary displacements `± ω_{u₊} C_* J ρ^r g_r` with the weights
`ς_{r,±}(u)` (`retainedHullWeight`), plus the Euler-offset term `c_u ⟪r, U⟫`.  No property of
`r` is used, so this holds for the computed residual `r̂_s = z - m̂_s^cache`. -/
theorem retainedHull_eulerTiltExponent_representation {N : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) (a b : ℝ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (g : Fin (N + 1) → EuclideanSpace ℝ ι)
    (r U : EuclideanSpace ℝ ι) :
    eulerTiltExponent (u - (s : ℂ)) (retainedHullDisplacement s a b g u) r U =
      ∑ k : Fin (N + 1) × Bool, Predictor.retainedHullWeight N s h Cstar ρ a b k.1 k.2 u *
          eulerTiltExponent (((3 * h : ℝ)) : ℂ)
            (realEuclideanComplexification (retainedHullAuxDisplacement h Cstar ρ g k)) r U +
        Predictor.hullEulerOffset s h u * (⟪r, U⟫ : ℂ) := by
  have hsinh : ((Real.sinh (3 * h) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Predictor.retainedHull_sinh_three_ne_zero hh
  have hA : ∀ k : Fin (N + 1), ((Real.sinh (3 * h) : ℝ) : ℂ) *
      (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ) ≠ 0 := fun k => by
    refine mul_ne_zero hsinh ?_
    exact_mod_cast (by positivity : Cstar * ρ ^ (k : ℕ) ≠ 0)
  have key := eulerTiltExponent_hull (ι := ι) (κ := Fin (N + 1)) (u - (s : ℂ))
    (((3 * h : ℝ)) : ℂ) (Predictor.hullTotalWeight s h u) (Predictor.hullEulerOffset s h u)
    (fun k => Complex.sinh (u - (s : ℂ)) *
      (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u))
    (fun k => ((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ))
    (fun k => realEuclideanComplexification (g k)) r U hς hA
    (Predictor.hullTotalWeight_mul_sub_one hh u) (Predictor.hullTotalWeight_add_offset hh u)
  rw [retainedHullDisplacement_eq_sum, key]
  conv_rhs => rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have hw : ∀ σ : Bool, hullWeight (Fintype.card (Fin (N + 1)))
      (Predictor.hullTotalWeight s h u) (Complex.exp (u - (s : ℂ)))
      (Complex.exp (((3 * h : ℝ)) : ℂ))
      (Complex.sinh (u - (s : ℂ)) *
        (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u))
      (((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ)) σ =
      Predictor.retainedHullWeight N s h Cstar ρ a b k σ u := fun σ => by
    rw [Fintype.card_fin]
    exact retainedHullWeight_eq_hullWeight hh hς k σ
  rw [hw true, hw false, retainedHull_aux_smul h Cstar ρ g (k, true),
    retainedHull_aux_smul h Cstar ρ g (k, false)]

/-! ### Exact-score form: exponent and likelihood -/

section Channel

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The generic exponent at an auxiliary displacement is the real tested exponent `f_{r,±}` of the
tested posterior `ν_{u₊, x^{aux}_{r,±}}` relative to `ν_{s,z}`. -/
theorem retainedHull_aux_exponent {N : ℕ} (s h Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) (k : Fin (N + 1) × Bool)
    (y : EuclideanSpace ℝ ι) :
    eulerTiltExponent (((3 * h : ℝ)) : ℂ)
        (realEuclideanComplexification (retainedHullAuxDisplacement h Cstar ρ g k))
        (z - Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z y) =
      ((trajTestedExponent prior s z (hullTestedTime s h)
        (retainedHullAuxPoint prior s h Cstar ρ z g) k y : ℝ) : ℂ) := by
  unfold trajTestedExponent channelTestedExponent
  rw [← channelComplexTiltExponent_real]
  unfold channelComplexTiltExponent channelComplexRealParameter
  simp only [hullTestedTime]
  rw [retainedHullAuxPoint_displacement prior s h Cstar ρ z g k]
  have hτ : (((s + 3 * h) - s : ℝ) : ℂ) = (((3 * h : ℝ)) : ℂ) := by
    congr 1; ring
  rw [hτ]

/-- **`eq:spectral-hull` in exponent form (exact scores).**  For every complex `u` with
`ς(u) ≠ 0` (in particular `u ∈ E_ρ(I_ι)` for `1 ≤ ρ ≤ 1.05`, `3h ≤ log 2`,
`retainedHull_coefficients_on_ellipse`) and every `y`: the exponent of the complex tilt at
`(u - s, Z_u - Z^E(u))` is the hull combination, with the weights `ς_{r,±}(u)`, of the real tested
exponents at the auxiliary points `x^{aux}_{ι,r,±} = Z^E(u₊) ± ω_{u₊} C_* J ρ^r g_{ι,r}`, plus the
Euler-offset term `c_u ⟪r_s, U⟫`. -/
theorem retainedHull_exponent_representation {N : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) (a b : ℝ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (z : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z (u - (s : ℂ), retainedHullDisplacement s a b g u) y =
      ∑ k : Fin (N + 1) × Bool, retainedHullWeightsAt N s h Cstar ρ a b u k *
          ((trajTestedExponent prior s z (hullTestedTime s h)
            (retainedHullAuxPoint prior s h Cstar ρ z g) k y : ℝ) : ℂ) +
        Predictor.hullEulerOffset s h u *
          ((⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫ :
            ℝ) : ℂ) := by
  unfold channelComplexTiltExponent
  rw [retainedHull_eulerTiltExponent_representation s hh hC hρ a b u hς g]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [retainedHull_aux_exponent prior s h Cstar ρ z g k y]
  rfl

/-- **The likelihood `H_u` of the retained iterate.**  The hull likelihood with the retained
weights `ς_{r,±}(u)` and the Euler-offset coefficient `c_u` is the density of the complex tilt of
`ν_{s,z}` at `(u - s, Z_u - Z^E(u))`. -/
theorem retainedHullLikelihood_eq {N : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) (a b : ℝ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (z : EuclideanSpace ℝ ι)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) :
    hullLikelihood prior s z (hullTestedTime s h) (retainedHullAuxPoint prior s h Cstar ρ z g)
        (retainedHullWeightsAt N s h Cstar ρ a b u) (Predictor.hullEulerOffset s h u) =
      channelComplexTiltDensity prior s z (u - (s : ℂ), retainedHullDisplacement s a b g u) :=
  hullLikelihood_eq_channelComplexTiltDensity prior s z _ _ _ _ _
    (fun y => retainedHull_exponent_representation prior s hh hC hρ a b u hς z g y)

end Channel

end SqrtDiffusion.Posterior
