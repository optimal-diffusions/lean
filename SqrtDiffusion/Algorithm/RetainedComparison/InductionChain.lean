import SqrtDiffusion.Algorithm.RetainedComparison.InductionStep
import SqrtDiffusion.Algorithm.RetainedComparison.NextUpdateDomination

/-!
# The retained exact-score comparison: the assembled induction (Track E1, part 3)

Source: the proof of `prop:approximate-exact-counterpart` (snapshot 4398-4480), "Suppose the posterior
certificates through `Z^{[k],⋆}` have been obtained ... closes the induction".

* `RetainedCmpGoodPrefix … n`: the predicate on the starting point `z` (modelled on
  `CoarseTrajectoryGoodPrefix`, but **with no execution record**): the Euler certificates
  (`RetainedCmpEulerCert`) and the certificates `RetainedCmpPointCert` at the `2J` auxiliary points of
  every subinterval of every round `j < n`.  The points are the retained construction's own points
  (`retainedTrajAux … Channel.posteriorMean j`), a deterministic function of `z`; no covariance of an
  iterate, no coefficient bound and no tested family is assumed.
* `retainedFamily_all` **(c)**: by induction on `n`, `RetainedCmpGoodPrefix … n` implies
  `RetainedCmpPrefix … n` (the Euler family and the families `j < n` are tested), from the base
  `retainedFamily_zero` and the step `retainedFamily_succ_of_certs`.
* `retainedFamily_certified`: `RetainedCmpGoodPrefix … (k+1)` gives `RetainedCmpCertified … k`, the input
  of the next-update package (rows `≤ k+1`).
* `retainedCmpGoodPrefixSet_subset_good`: the set of `z` with `RetainedCmpGoodPrefix … (k+1)` is a subset of
  `retainedCmpGood … k`, hence the domination statements of the next-update package apply to
  measurable subsets of it.
* `retainedCmp_scaledCoefficient_bounds_of_goodPrefix`: the four scaled coefficient bounds of
  `eq:scaled-coefficient-bounds` for the update `k + 1` directly from the certificates at the new points
  of rounds `≤ k` and at the Euler look-ahead point.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section GoodPrefix

variable (hN : 0 < N) (s h Cs cρ : ℝ) (x : Fin (M + 1) → ℝ) (z : EuclideanSpace ℝ ι) (n : ℕ)
  (b d1 L ℓ : ℝ)

/-- **The good prefix of the retained chain at the starting point `z`**: the Euler certificates, and the
covariance, exponential moment and equal-time Jeffreys certificates at every auxiliary point of every
subinterval in the rounds `j < n` (nodal data `ζ^{[j]}` of the exact-score retained iterates).  It
contains no certificate of an iterate or of a coefficient: those are derived by the induction
(`retainedFamily_all`). -/
structure RetainedCmpGoodPrefix : Prop where
  euler : RetainedCmpEulerCert prior s h b d1 L ℓ z
  points : ∀ j < n, ∀ (i : Fin M) (q : Fin (N + 1) × Bool),
    RetainedCmpPointCert prior s h b d1 L ℓ z
      (retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z (Channel.posteriorMean prior) j q)

variable {hN s h Cs cρ x z n b d1 L ℓ}

theorem RetainedCmpGoodPrefix.mono {m : ℕ} (hmn : m ≤ n)
    (hg : RetainedCmpGoodPrefix prior hN s h Cs cρ x z n b d1 L ℓ) :
    RetainedCmpGoodPrefix prior hN s h Cs cρ x z m b d1 L ℓ :=
  ⟨hg.euler, fun j hj => hg.points j (by omega)⟩

/-- The good prefix is closed under adding the certificates of the next round. -/
theorem RetainedCmpGoodPrefix.succ
    (hg : RetainedCmpGoodPrefix prior hN s h Cs cρ x z n b d1 L ℓ)
    (hn : ∀ (i : Fin M) (q : Fin (N + 1) × Bool), RetainedCmpPointCert prior s h b d1 L ℓ z
      (retainedTrajAux prior hN s h Cs (rhoJ cρ (N + 1)) x i z (Channel.posteriorMean prior) n q)) :
    RetainedCmpGoodPrefix prior hN s h Cs cρ x z (n + 1) b d1 L ℓ :=
  ⟨hg.euler, fun j hj i q => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hg.points j hj i q
    · exact hn i q⟩

/-- **(c) The assembled induction** (`retainedFamily_all`): the good prefix of length `n` certifies the Euler
family and the families `0, …, n-1` at every subinterval.  By induction on `n`: the base is
`retainedFamily_zero` (the Euler family) and the step is `retainedFamily_succ_of_certs`; the family `0` is
the step from the prefix `n = 0`, which consists of the Euler family only. -/
theorem retainedFamily_all (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) :
    ∀ n : ℕ, RetainedCmpGoodPrefix prior hN s h Cs cρ x z n b d1 L ℓ →
      RetainedCmpPrefix prior hN s h Cs cρ x z n b d1 L ℓ := by
  intro n
  induction n with
  | zero =>
    intro hg
    exact ⟨fun i => retainedFamily_zero prior hS hg.euler i, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro hg
    have hpre := ih (hg.mono prior (Nat.le_succ n))
    exact hpre.succ prior (fun i =>
      retainedFamily_succ_of_certs prior hm hS hc1 hpre hg.euler i (hg.points n (Nat.lt_succ_self n) i))

/-- Every family `j < n` is tested under the good prefix of length `n`. -/
theorem retainedFamily_tested (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hg : RetainedCmpGoodPrefix prior hN s h Cs cρ x z n b d1 L ℓ) {j : ℕ} (hj : j < n)
    (i : Fin M) :
    RetainedCmpTested prior hN s h Cs cρ x i z (Channel.posteriorMean prior) j b d1 L ℓ :=
  (retainedFamily_all prior hm hS hc1 n hg).family j hj i

/-- **`RetainedCmpCertified … k` for every `k ≤ K`** from the good prefix of length `K + 1`. -/
theorem retainedFamily_certified (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {K : ℕ}
    (hg : RetainedCmpGoodPrefix prior hN s h Cs cρ x z (K + 1) b d1 L ℓ) {k : ℕ} (hk : k ≤ K) :
    RetainedCmpCertified prior hN s h Cs cρ x z k b d1 L ℓ :=
  ((retainedFamily_all prior hm hS hc1 (K + 1) hg).mono prior (by omega : k + 1 ≤ K + 1)).toCertified
    prior

/-- The good set of the next-update package contains the set of starting points with a good prefix. -/
theorem retainedCmpGoodPrefixSet_subset_good (hm : RetainedMeshHyp s h x)
    (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (k : ℕ) :
    {z | RetainedCmpGoodPrefix prior hN s h Cs cρ x z (k + 1) b d1 L ℓ} ⊆
      retainedCmpGood prior hN s h Cs cρ x k b d1 L ℓ :=
  fun _ hz => retainedFamily_certified prior hm hS hc1 hz le_rfl

/-- The four scaled-coefficient bounds of `eq:scaled-coefficient-bounds` for the update `k + 1`, from the
good prefix (certificates at the new points of the rounds `≤ k` and the Euler certificates). -/
theorem retainedCmp_scaledCoefficient_bounds_of_goodPrefix (hp : MemLp id 2 prior)
    (hm : RetainedMeshHyp s h x) (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) {k : ℕ}
    (hg : RetainedCmpGoodPrefix prior hN s h Cs cρ x z (k + 1) b d1 L ℓ) (i : Fin M)
    (r : Fin (N + 1)) :
    ‖retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z‖ ≤
        retainedTrajScaleCoeff (N + 1) b ℓ L Cs cρ ∧
      Real.sqrt (clmFrobeniusSq (retainedCmpAuxCoefficientDeriv prior hN s x Cs (rhoJ cρ (N + 1))
        (k + 1) i r z)) ≤
        2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
          ((10 / 3) * retainedTrajScaleHullCov ℓ L) ∧
      |⟪z - Channel.posteriorMean prior s z,
          retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ -
          Channel.operatorTrace (retainedCmpAuxCoefficientDeriv prior hN s x Cs (rhoJ cρ (N + 1))
            (k + 1) i r z)| ≤
        2 * (Cs * Real.exp cρ) * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleLam (N + 1) *
          retainedTrajScaleTrace (N + 1) b d1 h L ℓ Cs cρ ∧
      ∀ v : EuclideanSpace ℝ ι,
        ⟪v, retainedCmpAuxCoefficient prior hN s x Cs (rhoJ cρ (N + 1)) (k + 1) i r z⟫ ^ 2 ≤
          retainedTrajScaleLoewner (N + 1) b ℓ Cs cρ * ⟪Channel.posteriorCovariance prior s z v, v⟫ :=
  retainedCmp_scaledCoefficient_bounds prior hm hS hc1
    (retainedFamily_certified prior hm hS hc1 hg le_rfl) hp hℓ i r

end GoodPrefix

end SqrtDiffusion.RetainedComparison
