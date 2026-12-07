import SqrtDiffusion.Algorithm.RetainedComparison.NextUpdateInjectivity

/-!
# Domination of the new nominal points of the next update (Track E2, part 6)

Source: `prop:approximate-exact-counterpart`(a) (snapshot 4398-4480): "the change of variables gives part (a)
before the new test", with `lem:perturbed-euler-density`.

For the next update `k + 1`, a measurable set `S` of starting points inside the good set
`retainedCmpGood … k` (the certificates of the Euler look-ahead family and the families `0..k` hold at
every point of `S`) and a measure `μ ≤ q_s` (`Channel.outputLaw prior s`), the image of the unnormalized
restricted measure `μ.restrict S` is dominated by `e^{9/16} q_u` at the new time `u`:

* `retainedCmp_nextAuxMap_pushforward_le`: auxiliary points `Z^E(u₊) ± ω_{u₊} β_g`
  and (any `|a| ≤ sinh(3h)`) the points `Z^E(u₊) ± θ ω_{u₊} β_g` of the equal-time test segments, `u₊ = s + 3h`;
* `retainedCmp_nextAuxSegment_pushforward_le`: the same in the notation `retainedCmpAuxSegment`;
* `retainedCmp_nextCandidate_pushforward_le`: the candidate values `Z^{[k+2]}_u`, `u ∈ (s, s+h]`.

The constant `e^{9/16}` is uniform in `k` (no compounding over the iterations): each new map is compared
with `q_u` directly through the change of variables `retainedCmp_map_restrict_le_of_density_ineq`.
Hypotheses are deterministic and pointwise on the good set; there is no execution record.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

section Measurability

variable {ι : Type*} [Fintype ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)

theorem measurable_retainedCmpPerturbation (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ) :
    Measurable (retainedCmpPerturbation prior hN s x k u) :=
  (measurable_retainedCmpPicard prior hN s x hp k u).sub (measurable_eulerMap prior hp s (u - s))

end Measurability

section Domination

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} {b d1 L ℓ Cs cρ : ℝ} {k : ℕ}
variable (hm : RetainedMeshHyp s h x) (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
  (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)

include hm hS hc1

/-- **Domination at the auxiliary points and on the equal-time test segments.** -/
theorem retainedCmp_nextAuxMap_pushforward_le (hp : MemLp id 2 prior)
    (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) {a : ℝ} (ha : |a| ≤ Real.sinh (3 * h))
    (i : Fin M) (r : Fin (N + 1))
    {S : Set (EuclideanSpace ℝ ι)} (hS' : MeasurableSet S)
    (hSG : S ⊆ retainedCmpGood prior hN s h Cs cρ x k b d1 L ℓ)
    {μ : Measure (EuclideanSpace ℝ ι)} (hμs : μ ≤ Channel.outputLaw prior s) :
    (μ.restrict S).map (retainedCmpAuxMap prior hN s x (3 * h) a Cs (rhoJ cρ (N + 1)) (k + 1) i r) ≤
      ENNReal.ofReal (Real.exp (9 / 16)) • Channel.outputLaw prior (s + 3 * h) := by
  have hh := hS.step_pos
  have h3 : 3 * h ≤ 1 := by linarith [hS.h_small]
  refine retainedCmp_auxMap_pushforward_le prior hN s x hp (3 * h) a Cs (rhoJ cρ (N + 1)) (k + 1) i r
    (by linarith) h3 hS' hμs ?_
    ((retainedCmp_injOn_nextAuxMap prior hm hS hc1 hp ha i r).mono hSG) (B := 9 / 16) ?_
  · intro z hz
    exact (retainedCmp_aux_distortion prior hm hS hc1 (hSG hz) hp hℓ ha i r (le_of_lt
      (by linarith)) le_rfl).1
  · intro z hz
    exact (retainedCmp_aux_distortion prior hm hS hc1 (hSG hz) hp hℓ ha i r (le_of_lt
      (by linarith)) le_rfl).2

/-- The same, for the points of the equal-time test segments in the notation `retainedCmpAuxSegment`
(`Z^E(u₊) + θσω_{u₊} β_g`, `0 ≤ θ ≤ 1`, `|σ| ≤ 1`, `ω_{u₊} = sinh(3h)`). -/
theorem retainedCmp_nextAuxSegment_pushforward_le (hp : MemLp id 2 prior)
    (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) {σ θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hσ : |σ| ≤ 1) (i : Fin M) (r : Fin (N + 1))
    {S : Set (EuclideanSpace ℝ ι)} (hS' : MeasurableSet S)
    (hSG : S ⊆ retainedCmpGood prior hN s h Cs cρ x k b d1 L ℓ)
    {μ : Measure (EuclideanSpace ℝ ι)} (hμs : μ ≤ Channel.outputLaw prior s) :
    (μ.restrict S).map (retainedCmpAuxSegment prior hN s x (3 * h) σ (Real.sinh (3 * h)) θ Cs
        (rhoJ cρ (N + 1)) (k + 1) i r) ≤
      ENNReal.ofReal (Real.exp (9 / 16)) • Channel.outputLaw prior (s + 3 * h) := by
  have hh := hS.step_pos
  have hsinh0 : 0 ≤ Real.sinh (3 * h) := Real.sinh_nonneg_iff.mpr (by linarith)
  have ha : |θ * (σ * Real.sinh (3 * h))| ≤ Real.sinh (3 * h) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hθ.1, abs_of_nonneg hsinh0]
    have h1 : |σ| * Real.sinh (3 * h) ≤ 1 * Real.sinh (3 * h) :=
      mul_le_mul_of_nonneg_right hσ hsinh0
    calc θ * (|σ| * Real.sinh (3 * h)) ≤ 1 * (1 * Real.sinh (3 * h)) :=
          mul_le_mul hθ.2 h1 (mul_nonneg (abs_nonneg σ) hsinh0) zero_le_one
      _ = _ := by ring
  exact retainedCmp_nextAuxMap_pushforward_le prior hm hS hc1 hp hℓ ha i r hS' hSG hμs

/-- **Domination at the candidate values.**  For `u ∈ (s, s + h]`, the image of `μ.restrict S` under the
candidate `z ↦ Z^{[k+2]}_u(z)` is at most `e^{9/16} q_u`. -/
theorem retainedCmp_nextCandidate_pushforward_le (hp : MemLp id 2 prior)
    (hℓ : 16 * interpolationRemainderConstant 2 + 1 ≤ ℓ) {u : ℝ} (hu : u ∈ Ioc s (s + h))
    {S : Set (EuclideanSpace ℝ ι)} (hS' : MeasurableSet S)
    (hSG : S ⊆ retainedCmpGood prior hN s h Cs cρ x k b d1 L ℓ)
    {μ : Measure (EuclideanSpace ℝ ι)} (hμs : μ ≤ Channel.outputLaw prior s) :
    (μ.restrict S).map (retainedCmpPicard prior hN s x (k + 2) u) ≤
      ENNReal.ofReal (Real.exp (9 / 16)) • Channel.outputLaw prior u := by
  have hh := hS.step_pos
  have hτ0 : 0 < u - s := by linarith [hu.1]
  have hτh : u - s ≤ h := by linarith [hu.2]
  have hτ1 : u - s ≤ 1 := hτh.trans (by linarith [hS.h_small])
  have hmem : u ∈ Icc s (s + h) := ⟨hu.1.le, hu.2⟩
  have e1 : (fun z => eulerMap prior s (u - s) z + retainedCmpPerturbation prior hN s x (k + 2) u z) =
      retainedCmpPicard prior hN s x (k + 2) u :=
    funext fun z => (retainedCmpPicard_eq_euler_add prior hN s x (k + 2) u z).symm
  have e2 : s + (u - s) = u := by ring
  have hinj : Set.InjOn (retainedCmpPicard prior hN s x (k + 2) (s + (u - s)))
      (retainedCmpGood prior hN s h Cs cρ x k b d1 L ℓ) :=
    retainedCmp_injOn_nextCandidate prior hm hS hc1 hp hτ0 hτh
  rw [e2] at hinj
  have hmain := retainedCmp_perturbedEulerMap_pushforward_le prior hp s (u - s) hτ0.le hτ1 hS' hμs
    (Δ := retainedCmpPerturbation prior hN s x (k + 2) u)
    (Δ' := retainedCmpPerturbationDeriv prior hN s x (k + 2) u)
    ((measurable_retainedCmpPerturbation prior hN s x hp (k + 2) u).comp measurable_subtype_coe)
    (fun z _ => (hasFDerivAt_retainedCmpPerturbation prior hN s x hp (k + 2) u z).hasFDerivWithinAt)
    (fun z hz => (retainedCmp_candidate_distortion prior hm hS hc1 (hSG hz) hp hℓ hmem).1)
    (by rw [e1]; exact hinj.mono hSG) (B := 9 / 16)
    (fun z hz => (retainedCmp_candidate_distortion prior hm hS hc1 (hSG hz) hp hℓ hmem).2)
  rw [e1, e2] at hmain
  exact hmain

end Domination

end SqrtDiffusion.RetainedComparison
