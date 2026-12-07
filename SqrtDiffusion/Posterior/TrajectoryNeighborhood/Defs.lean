import SqrtDiffusion.Posterior.HullInterpolation
import SqrtDiffusion.Posterior.TiltedHullControl
import SqrtDiffusion.Posterior.HullAnalytic
import SqrtDiffusion.Posterior.HullExponent
import SqrtDiffusion.Posterior.ChannelComplexTilt

/-!
# Trajectory neighbourhood: definitions (gap-map M7a)

Objects of `lem:trajectory-neighborhood`: the likelihood `H_u` relative to `ν_{s,z}` built from
tested posteriors `ν_i = ν_{u_i,x_i}` (indexed by a finite type `κ`), complex coefficients `σ_i`
and the Euler-offset coefficient `c`.

* `trajTestedExponent`, `trajStat`, `trajCoeff`: the exponent of `H_u` in the hull-API form of
  `Posterior/HullAnalytic.lean` over the index type `Option κ` (`none` is the Euler-offset tilt
  `⟪r_s, U⟫`, `some i` the centred tested exponent).  This is the manuscript's centred exponent
  `Φ_u = (ϑ(u,Z_u) - ϑ(s,z))·(S(Y_s) - E_s S(Y_s))`.
* `hullLikelihood`: `H_u = e^{Φ_u}/E_s e^{Φ_u}`.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]

/-- The (uncentred) Euler exponent `f_i` of the tested posterior `ν_{u_i,x_i}` relative to
`ν_{s,z}`. -/
def trajTestedExponent (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (i : κ) : EuclideanSpace ℝ ι → ℝ :=
  channelTestedExponent prior s z (u i) (x i)

/-- The centred statistics of the hull exponent: `none ↦ ⟪r_s, U⟫` (Euler-offset tilt, already
centred), `some i ↦ f_i - E_s f_i`. -/
def trajStat (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι) :
    Option κ → EuclideanSpace ℝ ι → ℝ
  | none => fun y => ⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫
  | some i => fun y => trajTestedExponent prior s z u x i y -
      ∫ y', trajTestedExponent prior s z u x i y' ∂Channel.posterior prior s z

/-- Coefficients of the hull exponent: `c` on the tilt and `σ_i` on the tested exponents. -/
def trajCoeff (σ : κ → ℂ) (c : ℂ) : Option κ → ℂ
  | none => c
  | some i => σ i

/-- **The likelihood `H_u`** of `ν_{u,Z_u}` relative to `ν_{s,z}`: the normalized exponential of
`Φ_u = ∑_i σ_i (f_i - E_s f_i) + c ⟪r_s, U⟫`. -/
def hullLikelihood (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)
    (σ : κ → ℂ) (c : ℂ) : EuclideanSpace ℝ ι → ℂ :=
  normalizedDensity (Channel.posterior prior s z)
    (fun y => Complex.exp (hullExponent (trajCoeff σ c) (trajStat prior s z u x) y))

theorem hullExponent_traj (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ) (y : EuclideanSpace ℝ ι) :
    hullExponent (trajCoeff σ c) (trajStat prior s z u x) y =
      c * ((⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ) +
      ∑ i, σ i * (((trajTestedExponent prior s z u x i y -
        ∫ y', trajTestedExponent prior s z u x i y' ∂Channel.posterior prior s z : ℝ)) : ℂ) := by
  unfold hullExponent
  rw [Fintype.sum_option]
  rfl

end SqrtDiffusion.Posterior
