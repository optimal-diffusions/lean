import SqrtDiffusion.Algorithm.RetainedComparison.ChangeOfVariables
import SqrtDiffusion.Algorithm.RetainedComparison.AuxInjectivity

/-!
# Domination at the retained auxiliary points: assembly of A1 and B2

The retained auxiliary map `z ↦ Z^E(u₊)(z) + a β_g(z)` (`retainedCmpAuxMap`; `a = σ ω_{u₊}`, or
`a = θ σ ω_{u₊}` on the θ-segment) is a perturbed Euler map with the perturbation
`Δ = retainedCmpAuxPerturbation` and derivative `retainedCmpAuxPerturbationDeriv`, both proved
(`AuxPerturbation.lean`).  The change of variables for perturbed Euler maps
(`retainedCmp_perturbedEulerMap_pushforward_le`, A1) therefore applies, once injectivity on the
measurable set `S` of starting points (A2), the Frobenius smallness `|DΔ|_F² ≤ 1/4` (B2) and the bound
of the distortion `eq:query-density` (A3 and B3 reduce its signed trace term) are supplied.

`retainedCmp_auxMap_pushforward_le` only packages these hypotheses: it makes no claim about their
validity and is not an assumption of the conclusion.
-/

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.RetainedComparison

open SqrtDiffusion.Predictor SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)

/-- **Domination at the retained auxiliary points (and, for `a = θσω_{u₊}`, on the θ-segment).**  For
the measurable set `S` of starting points and a restricted measure `μ ≤ q_s`, the image of
`μ.restrict S` under the auxiliary map is at most `e^B q_u`, `u = s + τ`. -/
theorem retainedCmp_auxMap_pushforward_le (hp : MemLp id 2 prior) (τ a Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (r : Fin (N + 1)) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S) {μ : Measure (EuclideanSpace ℝ ι)}
    (hμs : μ ≤ Channel.outputLaw prior s)
    (hD : ∀ z ∈ S, clmFrobeniusSq (retainedCmpAuxPerturbationDeriv prior hN s x a Cstar ρ k i r z) ≤
      1 / 4)
    (hinj : Set.InjOn (retainedCmpAuxMap prior hN s x τ a Cstar ρ k i r) S) {B : ℝ}
    (hB : ∀ z ∈ S, ⟪z - Channel.posteriorMean prior s z,
        retainedCmpAuxPerturbation prior hN s x a Cstar ρ k i r z⟫ -
        Channel.operatorTrace (retainedCmpAuxPerturbationDeriv prior hN s x a Cstar ρ k i r z) +
      4 * (τ ^ 2 * Matrix.trace (channelCovMat prior s z) +
        τ ^ 2 * frobeniusSq (channelCovMat prior s z) +
        ‖retainedCmpAuxPerturbation prior hN s x a Cstar ρ k i r z‖ ^ 2 +
        clmFrobeniusSq (retainedCmpAuxPerturbationDeriv prior hN s x a Cstar ρ k i r z)) ≤ B) :
    (μ.restrict S).map (retainedCmpAuxMap prior hN s x τ a Cstar ρ k i r) ≤
      ENNReal.ofReal (Real.exp B) • Channel.outputLaw prior (s + τ) :=
  retainedCmp_perturbedEulerMap_pushforward_le prior hp s τ hτ0 hτ1 hS hμs
    (Δ := retainedCmpAuxPerturbation prior hN s x a Cstar ρ k i r)
    (Δ' := retainedCmpAuxPerturbationDeriv prior hN s x a Cstar ρ k i r)
    ((measurable_retainedCmpAuxPerturbation prior hN s x hp a Cstar ρ k i r).comp
      measurable_subtype_coe)
    (fun z _ => (hasFDerivAt_retainedCmpAuxPerturbation prior hN s x hp a Cstar ρ k i r z).hasFDerivWithinAt)
    hD hinj hB

end SqrtDiffusion.RetainedComparison
