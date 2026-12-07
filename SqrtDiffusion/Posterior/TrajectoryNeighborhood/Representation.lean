import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Single
import SqrtDiffusion.Predictor.HullGeometry
import SqrtDiffusion.Predictor.DirectUpdate

/-!
# Natural-parameter representation of the direct-integration iterates
(`lem:natural-parameter-representation`, `lem:integrated-picard-hull`, `eq:auxiliary-points`)

The direct-integration update `Z^{[k+1]}_u = Z^E(u) + ∑_{j,r} K_{j,r}(u) c_{j,r}` has auxiliary
points `x^{aux}_{j,r,±} = Z^E(u₊) ± C_* h J² ρ^r c_{j,r}` (`hullAuxPoint`).  The posterior at
`(u, Z^{[k+1]}_u)` is the tilt of `ν_{s,z}` whose exponent is the hull combination of the tested
exponents at the auxiliary points plus the Euler offset `c_u ⟪r_s, U⟫`
(`hull_exponent_representation`); equivalently `H_u = hullLikelihood` with the hull weights
`ς_{j,r,±}(u)` (`hullLikelihood_hull_eq`).
-/

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The tested index set `{(j,r,±)}` of the `2J²` auxiliary points. -/
abbrev HullIndex (J : ℕ) := (Fin J × Fin J) × Bool

/-- The sign `±1` of an auxiliary pair, as a real number. -/
def hullAuxSign (b : Bool) : ℝ := if b then 1 else -1

/-- The auxiliary points `x^{aux}_{j,r,±} = Z^E(u₊) ± C_* h J² ρ^r c_{j,r}` (`eq:auxiliary-points`),
with `Z^E(u₊) = z + (e^{3h} - 1) m_s(z)` and `d j r = c_{j,r}` the stored Chebyshev coefficients. -/
def hullAuxPoint (J : ℕ) (s h Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (k : HullIndex J) : EuclideanSpace ℝ ι :=
  z + (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s z +
    (hullAuxSign k.2 * (((J * J : ℕ) : ℝ) * (h * Cstar * ρ ^ (k.1.2 : ℕ)))) • d k.1.1 k.1.2

/-- The hull weights `ς_{j,r,±}(u)` on the ellipse of the panel `q`
(`eq:integrated-natural-parameter-coefficients`). -/
def hullWeightsAt (J : ℕ) (s h Cstar ρ : ℝ) (q : Fin J) (u : ℂ) : HullIndex J → ℂ :=
  fun k => Predictor.directHullWeight J s h Cstar ρ q k.1.1 k.1.2 k.2 u

/-- The complex displacement `Z^{[k+1]}_u - Z^E(u) = ∑_{j,r} K_{j,r}(u) c_{j,r}` on the ellipse of
the panel `q`. -/
def hullDisplacement (J : ℕ) (s h : ℝ) (q : Fin J) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (u : ℂ) : EuclideanSpace ℂ ι :=
  ∑ j : Fin J, ∑ r : Fin J,
    Predictor.integratedChebyshevBasis J s h q j r u • realEuclideanComplexification (d j r)

/-- The tested times: all auxiliary points sit at the Euler look-ahead time `u₊ = s + 3h`. -/
def hullTestedTime {κ : Type*} (s h : ℝ) : κ → ℝ := fun _ => s + 3 * h

theorem hullAuxPoint_displacement (J : ℕ) (s h Cstar ρ : ℝ) (z : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (k : HullIndex J) :
    channelPosteriorPairDisplacement prior s (s + 3 * h) z (hullAuxPoint prior J s h Cstar ρ z d k) =
      (hullAuxSign k.2 * (((J * J : ℕ) : ℝ) * (h * Cstar * ρ ^ (k.1.2 : ℕ)))) • d k.1.1 k.1.2 := by
  unfold channelPosteriorPairDisplacement hullAuxPoint
  have e : s + 3 * h - s = 3 * h := by ring
  rw [e]
  module

/-- **Exponent representation** (`eq:spectral-hull` in exponent form, for all complex `u` where
`ς(u) ≠ 0`, in particular on every ellipse `E_ρ(I_q)`, `ρ ≤ 1.05`).  For every observation `y`,
the exponent of the actual complex tilt at `(u - s, Z_u - Z^E(u))` equals the hull combination of
the real tested exponents at the auxiliary points (weights `ς_{j,r,±}(u)`) plus the Euler-offset
term `c_u ⟪r_s, U⟫`. -/
theorem hull_exponent_representation {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) (q : Fin J) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (z : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s z (u - (s : ℂ), hullDisplacement J s h q d u) y =
      ∑ k : HullIndex J, hullWeightsAt J s h Cstar ρ q u k *
          ((trajTestedExponent prior s z (hullTestedTime s h)
            (hullAuxPoint prior J s h Cstar ρ z d) k y : ℝ) : ℂ) +
        Predictor.hullEulerOffset s h u *
          ((⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ) := by
  have : NeZero J := ⟨hJ⟩
  have hA : ∀ k : Fin J × Fin J, (((h * Cstar * ρ ^ (k.2 : ℕ) : ℝ)) : ℂ) ≠ 0 := fun k => by
    exact_mod_cast (by positivity : (h * Cstar * ρ ^ (k.2 : ℕ)) ≠ 0)
  have key := eulerTiltExponent_hull (ι := ι) (κ := Fin J × Fin J) (u - (s : ℂ))
    (((3 * h : ℝ)) : ℂ) (Predictor.hullTotalWeight s h u) (Predictor.hullEulerOffset s h u)
    (fun k => Predictor.integratedChebyshevBasis J s h q k.1 k.2 u)
    (fun k => (((h * Cstar * ρ ^ (k.2 : ℕ) : ℝ)) : ℂ))
    (fun k => realEuclideanComplexification (d k.1 k.2))
    (z - Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z y) hς hA
    (Predictor.hullTotalWeight_mul_sub_one hh u) (Predictor.hullTotalWeight_add_offset hh u)
  unfold channelComplexTiltExponent
  have hdisp : hullDisplacement J s h q d u =
      ∑ k : Fin J × Fin J, Predictor.integratedChebyshevBasis J s h q k.1 k.2 u •
        realEuclideanComplexification (d k.1 k.2) := by
    unfold hullDisplacement
    rw [Fintype.sum_prod_type]
  simp only [hdisp]
  rw [key]
  conv_rhs => rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have hterm : ∀ b : Bool, eulerTiltExponent (((3 * h : ℝ)) : ℂ)
      (hullSign b • ((Fintype.card (Fin J × Fin J) : ℂ) * (((h * Cstar * ρ ^ (k.2 : ℕ) : ℝ)) : ℂ)) •
        realEuclideanComplexification (d k.1 k.2))
      (z - Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z y) =
      ((trajTestedExponent prior s z (hullTestedTime s h)
        (hullAuxPoint prior J s h Cstar ρ z d) (k, b) y : ℝ) : ℂ) := by
    intro b
    unfold trajTestedExponent channelTestedExponent
    rw [← channelComplexTiltExponent_real]
    unfold channelComplexTiltExponent channelComplexRealParameter
    simp only [hullTestedTime]
    rw [hullAuxPoint_displacement prior J s h Cstar ρ z d (k, b)]
    have hτ : (((s + 3 * h) - s : ℝ) : ℂ) = (((3 * h : ℝ)) : ℂ) := by
      congr 1; ring
    rw [hτ]
    congr 1
    ext i
    cases b <;> simp [hullSign, hullAuxSign, realEuclideanComplexification, Fintype.card_prod,
      mul_assoc]
  have hw : ∀ b : Bool, hullWeight (Fintype.card (Fin J × Fin J))
      (Predictor.hullTotalWeight s h u) (Complex.exp (u - (s : ℂ))) (Complex.exp (((3 * h : ℝ)) : ℂ))
      (Predictor.integratedChebyshevBasis J s h q k.1 k.2 u) (((h * Cstar * ρ ^ (k.2 : ℕ) : ℝ)) : ℂ) b =
      hullWeightsAt J s h Cstar ρ q u (k, b) := by
    intro b
    simp only [hullWeight, hullWeightsAt, Predictor.directHullWeight, Fintype.card_prod,
      Fintype.card_fin, Predictor.hullScale, Predictor.hullLookAhead]
    have : hullSign b = Predictor.hullSign b := rfl
    rw [this]
  rw [hterm true, hterm false, hw true, hw false]

theorem hullLikelihood_hull_eq {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {Cstar ρ : ℝ} (hC : 0 < Cstar) (hρ : 0 < ρ) (q : Fin J) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) (z : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) :
    hullLikelihood prior s z (hullTestedTime s h) (hullAuxPoint prior J s h Cstar ρ z d)
        (hullWeightsAt J s h Cstar ρ q u) (Predictor.hullEulerOffset s h u) =
      channelComplexTiltDensity prior s z (u - (s : ℂ), hullDisplacement J s h q d u) :=
  hullLikelihood_eq_channelComplexTiltDensity prior s z _ _ _ _ _
    (fun y => hull_exponent_representation prior hJ s hh hC hρ q u hς z d y)

theorem directCoarseUpdate_eq_euler_add_hull {N : ℕ} (hN : 0 < N) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m : EuclideanSpace ℝ ι) (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (previous : ℝ → EuclideanSpace ℝ ι) (i : Fin (N + 1)) {u : ℝ}
    (hu : u ∈ Predictor.directCoarsePanel (N + 1) s h i) :
    Predictor.directCoarseUpdate (by omega : 2 ≤ N + 1) s h z m F previous u =
      Predictor.directEulerCurve s z m u +
        ∑ j : Fin (N + 1), ∑ r : Fin (N + 1),
          Predictor.integratedChebyshevBasisReal (N + 1) s h i j r u •
            Predictor.lobattoChebyshevCoefficient N
              (Predictor.directCoarseSamples (by omega : 2 ≤ N + 1) s h m F previous j) r := by
  unfold Predictor.directCoarseUpdate
  rw [Predictor.directCoarseNodalIntegral_eq_sum_basis hN s hh _ i hu]

end SqrtDiffusion.Posterior
