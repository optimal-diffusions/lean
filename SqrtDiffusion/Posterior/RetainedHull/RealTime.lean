import SqrtDiffusion.Posterior.RetainedHull.Exponent

/-!
# The retained Picard iterate at real times, and the natural-parameter form

* `retainedPicard_succ_eq_euler_add_hull`: for real `u ∈ I_ι` the stored retained iterate is
  `Z^{[k+1]}_u = Z^E(u) + ω_u ∑_r g_{ι,r} T_r(x_ι(u))` with `g_{ι,r} = retainedCoefficient` of the
  nodal data of `Z^{[k]}` (`eq:picard-correction-expansion`), and its complexified difference from
  `Z^E(u)` is `retainedHullDisplacement`.
* `retainedHullAuxPoint_eq_retainedAuxPoint`: the auxiliary points of the hull identity are the
  `retainedAuxPoint`s (`eq:reference-auxiliary-points`) built from `retainedScaledCoefficient`
  (`eq:scaled-chebyshev-coefficient`).
* `retainedPicard_hullLikelihood_eq`, `posterior_retainedPicard_eq`: for exact scores the
  likelihood of the posterior at `(u, Z^{[k+1]}_u)` relative to `ν_{s,z}` is the hull likelihood with
  the retained weights, and `ν_{u, Z^{[k+1]}_u}` is the positive part of its real part.
* `retainedHull_natural_parameter`: `eq:spectral-hull` for the natural parameter
  `ϑ(u, x) = (v_u x, v_u²)` (abstract module version), and the Euler iterate.
-/

noncomputable section

open MeasureTheory Set Polynomial
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-! ### Real-time identification with the retained iterate -/

section Iterate

variable {N M : ℕ} (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)

/-- The Chebyshev coefficients `g_{ι,r}^{[k]}` of the normalized correction of the update
`Z^{[k+1]}` on `I_ι`. -/
def retainedHullCoefficients (s : ℝ) (x : Fin (M + 1) → ℝ) (m : EuclideanSpace ℝ ι)
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) (k : ℕ)
    (i : Fin M) : Fin (N + 1) → EuclideanSpace ℝ ι := fun r =>
  Predictor.retainedCoefficient hN s x
    (Predictor.retainedNodalData hN s x m F (Predictor.retainedPicard hN s x z m F k)) i r

include hm in
/-- **Real-time expansion of the retained iterate.**  For real `u ∈ I_ι`,
`Z^{[k+1]}_u = Z^E(u) + ω_u ∑_r g_{ι,r}^{[k]} T_r(x_ι(u))`, and the complexification of
`Z^{[k+1]}_u - Z^E(u)` is `retainedHullDisplacement`. -/
theorem retainedPicard_succ_eq_euler_add_hull (z m : EuclideanSpace ℝ ι)
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    Predictor.retainedPicard hN s x z m F (k + 1) u =
        Predictor.directEulerCurve s z m u +
          Real.sinh (u - s) • Predictor.chebyshevReconstruct (x i.castSucc) (x i.succ)
            (retainedHullCoefficients hN s x m F z k i) u ∧
      realEuclideanComplexification
          (Predictor.retainedPicard hN s x z m F (k + 1) u - Predictor.directEulerCurve s z m u) =
        retainedHullDisplacement s (x i.castSucc) (x i.succ)
          (retainedHullCoefficients hN s x m F z k i) (u : ℂ) := by
  have h1 : Predictor.retainedPicard hN s x z m F (k + 1) u =
      Predictor.directEulerCurve s z m u +
        Real.sinh (u - s) • Predictor.chebyshevReconstruct (x i.castSucc) (x i.succ)
          (retainedHullCoefficients hN s x m F z k i) u := by
    rw [Predictor.retainedPicard_succ, Predictor.retainedCorrection_expansion hm _ i hu]
    rfl
  refine ⟨h1, ?_⟩
  rw [h1, add_sub_cancel_left, retainedHullDisplacement_ofReal]

end Iterate

/-- The auxiliary points of the hull identity are the `retainedAuxPoint`s of
`eq:reference-auxiliary-points`: `Z^E(u₊) ± ω_{u₊} 𝒱_{ι,r}^{(ρ)} f` with
`𝒱 = retainedScaledCoefficient = C_* J ρ^r g_{ι,r}` and `ω_{u₊} = sinh(3h)`. -/
theorem retainedHullAuxPoint_eq_retainedAuxPoint {N M : ℕ} (hN : 0 < N)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s h Cstar ρ : ℝ)
    (x : Fin (M + 1) → ℝ) (v : Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ ι) (i : Fin M) (r : Fin (N + 1)) (σ : Bool) :
    retainedHullAuxPoint prior s h Cstar ρ z
        (fun r => Predictor.retainedCoefficient hN s x v i r) (r, σ) =
      Predictor.retainedAuxPoint hN s x v Cstar ρ (Real.sinh (3 * h)) (hullAuxSign σ)
        (Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) (s + 3 * h)) i r := by
  unfold retainedHullAuxPoint retainedHullAuxDisplacement Predictor.retainedAuxPoint
    Predictor.retainedScaledCoefficient Predictor.directEulerCurve
  have e : s + 3 * h - s = 3 * h := by ring
  rw [e, smul_smul]
  congr 2
  ring

/-! ### Exact scores: likelihood and posterior of the retained iterate -/

section ExactScore

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ} (hN : 0 < N) {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)

include hm in
/-- **`eq:spectral-hull` for the retained exact-score iterate at real times.**  Let
`Z^{[k+1]}` be the stored retained iterate with exact cache `m_s(z)` and an arbitrary field `F`
(for the exact-score construction `F = m_u(x)`).  For real `u ∈ I_ι` the hull likelihood with the
retained weights `ς_{r,±}(u)` (auxiliary points built from the Chebyshev coefficients
`g_{ι,r}^{[k]}`) is the density of the complex tilt of `ν_{s,z}` at
`(u - s, Z^{[k+1]}_u - Z^E(u))`.  (`ς(u) ≠ 0` holds because `u ≥ x_ι > s`.) -/
theorem retainedPicard_hullLikelihood_eq (hh : 0 < h) {Cstar ρ : ℝ} (hC : 0 < Cstar)
    (hρ : 0 < ρ) (z : EuclideanSpace ℝ ι)
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    hullLikelihood prior s z (hullTestedTime s h)
        (retainedHullAuxPoint prior s h Cstar ρ z
          (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i))
        (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ))
        (Predictor.hullEulerOffset s h (u : ℂ)) =
      channelComplexTiltDensity prior s z
        (channelComplexRealParameter (u - s)
          (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F (k + 1) u -
            Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u)) := by
  obtain ⟨-, h2⟩ := retainedPicard_succ_eq_euler_add_hull hN hm z (Channel.posteriorMean prior s z)
    F k i hu
  have hς : Predictor.hullTotalWeight s h (u : ℂ) ≠ 0 :=
    Predictor.retainedHull_totalWeight_ne_zero_of_real hh
      ((Predictor.s_lt_retainedMesh hm i.castSucc).trans_le hu.1)
  have := retainedHullLikelihood_eq prior s hh hC hρ (x i.castSucc) (x i.succ) (u : ℂ) hς z
    (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i)
  rw [this, ← h2]
  unfold channelComplexRealParameter
  congr 2
  push_cast
  rfl

include hm in
/-- **The posterior at the retained iterate** (exact scores, real time): the actual posterior
`ν_{u, Z^{[k+1]}_u}` is the positive part of the real part of the hull likelihood with the retained
weights, relative to `ν_{s,z}`. -/
theorem posterior_retainedPicard_eq (hh : 0 < h) {Cstar ρ : ℝ} (hC : 0 < Cstar)
    (hρ : 0 < ρ) (z : EuclideanSpace ℝ ι)
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) (i : Fin M) {u : ℝ}
    (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    Channel.posterior prior u
        (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F (k + 1) u) =
      positiveWeightMeasure (Channel.posterior prior s z)
        (fun y => (hullLikelihood prior s z (hullTestedTime s h)
          (retainedHullAuxPoint prior s h Cstar ρ z
            (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i))
          (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ))
          (Predictor.hullEulerOffset s h (u : ℂ)) y).re) := by
  have hL := retainedPicard_hullLikelihood_eq prior hN hm hh hC hρ z F k i hu
  have hpost := posterior_channelComplexTiltDensity_real prior s (u - s) z
    (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F (k + 1) u -
      Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u)
  have hpt : channelEulerPoint prior s (u - s) z
      (Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F (k + 1) u -
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u) =
      Predictor.retainedPicard hN s x z (Channel.posteriorMean prior s z) F (k + 1) u := by
    unfold channelEulerPoint Predictor.directEulerCurve
    abel
  rw [hpt, show s + (u - s) = u by ring] at hpost
  rw [hpost, hL]

end ExactScore

/-! ### Natural-parameter form and the Euler iterate -/

/-- **`eq:spectral-hull` in natural-parameter form.**  With `ϑ(u, x) = (v_u x, v_u²)`,
`Z^E(u) = v_u z - (v_u - 1) r` (`r = r_s`), the starting parameter `ϑ(s, z) = (z, 1)`, the auxiliary
parameters `ϑ(u₊, Z^E(u₊) ± ω_{u₊} C_* J ρ^r d_r)` with the retained weights `ς_{r,±}(u)`, and the
Euler offset `(c_u r, 0)` combine to `ϑ(u, Z^E(u) + ω_u ∑_r T_r(x_ι(u)) d_r)`.  Here `d_r` ranges
over an arbitrary complex module (for the iterate, `d_r = g_{ι,r}`), and `(1 - ς(u))` is the weight
of the starting parameter. -/
theorem retainedHull_natural_parameter {V : Type*} [AddCommGroup V] [Module ℂ V] {N : ℕ}
    (s : ℝ) {h : ℝ} (hh : 0 < h) {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) (a b : ℝ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (d : Fin (N + 1) → V) (z r : V) :
    (1 - Predictor.hullTotalWeight s h u) • ((z, 1) : V × ℂ) +
      ∑ k : Fin (N + 1), ∑ σ : Bool,
        Predictor.retainedHullWeight N s h Cstar ρ a b k σ u •
          ((Predictor.hullLookAhead h •
              ((Predictor.hullLookAhead h • z - (Predictor.hullLookAhead h - 1) • r) +
                hullSign σ • (((N + 1 : ℕ) : ℂ) * (((Real.sinh (3 * h) : ℝ) : ℂ) *
                  (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ))) • d k),
            Predictor.hullLookAhead h ^ 2) : V × ℂ) +
      ((Predictor.hullEulerOffset s h u • r, 0) : V × ℂ) =
    (Predictor.hullScale s u •
        ((Predictor.hullScale s u • z - (Predictor.hullScale s u - 1) • r) +
          ∑ k : Fin (N + 1), (Complex.sinh (u - (s : ℂ)) *
            (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u)) • d k),
      Predictor.hullScale s u ^ 2) := by
  have hsinh : ((Real.sinh (3 * h) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Predictor.retainedHull_sinh_three_ne_zero hh
  have hA : ∀ k : Fin (N + 1), ((Real.sinh (3 * h) : ℝ) : ℂ) *
      (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ) ≠ 0 := by
    intro k
    refine mul_ne_zero hsinh ?_
    exact_mod_cast (by positivity : Cstar * ρ ^ (k : ℕ) ≠ 0)
  have key := hull_natural_parameter (V := V) (κ := Fin (N + 1)) (u - (s : ℂ))
    (((3 * h : ℝ)) : ℂ) (Predictor.hullTotalWeight s h u) (Predictor.hullEulerOffset s h u)
    (fun k => Complex.sinh (u - (s : ℂ)) *
      (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u))
    (fun k => ((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ))
    d z r hς hA
    (Predictor.hullTotalWeight_mul_sub_one hh u) (Predictor.hullTotalWeight_add_offset hh u)
  have hw : ∀ (k : Fin (N + 1)) (σ : Bool), hullWeight (N + 1)
      (Predictor.hullTotalWeight s h u) (Complex.exp (u - (s : ℂ)))
      (Complex.exp (((3 * h : ℝ)) : ℂ))
      (Complex.sinh (u - (s : ℂ)) *
        (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u))
      (((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ)) σ =
      Predictor.retainedHullWeight N s h Cstar ρ a b k σ u := fun k σ => by
    exact retainedHullWeight_eq_hullWeight hh hς k σ
  simp only [Fintype.card_fin] at key
  simp only [hw] at key
  exact key

/-- **The Euler iterate.**  For `g = 0` (`Z^{[0]} = Z^E`, every auxiliary point equal to
`Z^E(u₊)`) the identity holds with zero displacements and the same weights. -/
theorem retainedHull_euler_eulerTiltExponent {N : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) (a b : ℝ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (r U : EuclideanSpace ℝ ι) :
    eulerTiltExponent (u - (s : ℂ)) (0 : EuclideanSpace ℂ ι) r U =
      ∑ k : Fin (N + 1) × Bool, Predictor.retainedHullWeight N s h Cstar ρ a b k.1 k.2 u *
          eulerTiltExponent (((3 * h : ℝ)) : ℂ) (0 : EuclideanSpace ℂ ι) r U +
        Predictor.hullEulerOffset s h u * (⟪r, U⟫ : ℂ) := by
  have := retainedHull_eulerTiltExponent_representation (N := N) s hh hC hρ a b u hς
    (fun _ => (0 : EuclideanSpace ℝ ι)) r U
  simpa [retainedHullDisplacement_zero, retainedHullAuxDisplacement] using this

/-- **The linear component of `eq:spectral-hull`** (the displayed computation in the proof of
`lem:natural-parameter-representation`): the weighted sum of the auxiliary displacements from the
Euler look-ahead point, scaled by `v₁`, is `v_u` times the displacement of the iterate,
`∑_{r,±} ς_{r,±}(u) v₁ (± ω_{u₊} C_* J ρ^r d_r) = v_u ω_u ∑_r T_r(x_ι(u)) d_r`.  This uses
`ς(u) v₁ ω_{u₊} = v_u ω_u` (`retainedHull_totalWeight_mul_omega`). -/
theorem retainedHull_linear_component {V : Type*} [AddCommGroup V] [Module ℂ V] {N : ℕ}
    (s : ℝ) {h : ℝ} (hh : 0 < h) {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) (a b : ℝ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (d : Fin (N + 1) → V) :
    ∑ k : Fin (N + 1), ∑ σ : Bool,
        (Predictor.retainedHullWeight N s h Cstar ρ a b k σ u * Predictor.hullLookAhead h) •
          (hullSign σ • (((N + 1 : ℕ) : ℂ) * (((Real.sinh (3 * h) : ℝ) : ℂ) *
            (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ))) • d k) =
      Predictor.hullScale s u • ∑ k : Fin (N + 1), (Complex.sinh (u - (s : ℂ)) *
        (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u)) • d k := by
  have hsinh : ((Real.sinh (3 * h) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Predictor.retainedHull_sinh_three_ne_zero hh
  have hv₁ : Predictor.hullLookAhead h ≠ 0 := Complex.exp_ne_zero _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hA : ((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ) ≠ 0 := by
    refine mul_ne_zero hsinh ?_
    exact_mod_cast (by positivity : Cstar * ρ ^ (k : ℕ) ≠ 0)
  have hw : ∀ σ : Bool, Predictor.retainedHullWeight N s h Cstar ρ a b k σ u =
      hullWeight (N + 1) (Predictor.hullTotalWeight s h u) (Complex.exp (u - (s : ℂ)))
        (Complex.exp (((3 * h : ℝ)) : ℂ))
        (Complex.sinh (u - (s : ℂ)) *
          (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u))
        (((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ)) σ := fun σ =>
    (retainedHullWeight_eq_hullWeight hh hς k σ).symm
  have hN : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hsum := sum_bool_hullWeight_mul_sign hN hς hA hv₁
    (v := Complex.exp (u - (s : ℂ)))
    (K := Complex.sinh (u - (s : ℂ)) *
      (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u))
  simp only [smul_smul, ← Finset.sum_smul, hw]
  have e : ∀ σ : Bool, hullWeight (N + 1) (Predictor.hullTotalWeight s h u)
      (Complex.exp (u - (s : ℂ))) (Complex.exp (((3 * h : ℝ)) : ℂ))
      (Complex.sinh (u - (s : ℂ)) *
        (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u))
      (((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ)) σ *
        Predictor.hullLookAhead h * (hullSign σ * (((N + 1 : ℕ) : ℂ) * (((Real.sinh (3 * h) : ℝ) : ℂ) *
            (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ)))) =
      hullWeight (N + 1) (Predictor.hullTotalWeight s h u)
        (Complex.exp (u - (s : ℂ))) (Complex.exp (((3 * h : ℝ)) : ℂ))
        (Complex.sinh (u - (s : ℂ)) *
          (Chebyshev.T ℂ ((k : ℕ) : ℤ)).eval (Predictor.panelCoordinateC a b u))
        (((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ)) σ *
        (Complex.exp (((3 * h : ℝ)) : ℂ) * (hullSign σ * (((N + 1 : ℕ) : ℂ) *
          (((Real.sinh (3 * h) : ℝ) : ℂ) * (((Cstar * ρ ^ (k : ℕ) : ℝ)) : ℂ))))) := fun σ => by
    unfold Predictor.hullLookAhead; ring
  simp only [e]
  exact congrArg (fun c => c • d k) hsum

end SqrtDiffusion.Posterior
