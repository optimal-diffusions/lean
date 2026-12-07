import SqrtDiffusion.Posterior.RetainedHull.RealTime
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.PositiveControl

/-!
# The retained hull weights on the geometric mesh: coefficient bounds and trajectory control

`lem:natural-parameter-representation`, coefficient part: on the ellipse `E_ρ(I_ι)` of an
interpolation subinterval of the retained geometric mesh (`RetainedMeshHyp`), the weights
`ς_{r,±}(u)` of `retainedHullWeight` are `HullCoefficients` (`eq:interpolation-coefficients`:
non-negative real parts, `|Im| ≤ Re`, total weight `≤ 2001/6000 < 1/2`) with Euler-offset bound
`|c_u| ≤ 17 |u - s| h`; for real `u ∈ I_ι` they are non-negative with total `≤ 1/3`.

The consumer `trajectory_hull_control` of `Posterior/TrajectoryNeighborhood/Single.lean` (part (a)/(b)
of `lem:trajectory-neighborhood` at one time) is instantiated with these weights in
`retainedHull_trajectory_control`: the manuscript's `ρ_J` and `ρ_*` cases are the parameter
`1 ≤ ρ ≤ 21/20`.
-/

noncomputable section

open MeasureTheory Set Polynomial
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

section Mesh

variable {M : ℕ} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)

include hm in
/-- On the retained mesh the subinterval `I_ι = [x_ι, x_{ι+1}]` is `[s + τ, s + τ + w]` with
`0 < w ≤ τ` and `τ + w ≤ h` (`τ = τ_ι`, `w = τ_{ι+1} - τ_ι ≤ τ_ι`). -/
theorem retainedHull_mesh_interval (i : Fin M) :
    ∃ τ w : ℝ, 0 < τ ∧ 0 < w ∧ w ≤ τ ∧ τ + w ≤ h ∧ x i.castSucc = s + τ ∧
      x i.succ = s + τ + w := by
  have h1 := Predictor.s_lt_retainedMesh hm i.castSucc
  have h2 : x i.castSucc < x i.succ := hm.strictMono (Fin.castSucc_lt_succ)
  have h3 := hm.grow i
  have h4 : x i.succ ≤ s + h := by
    rw [← hm.last_eq]
    exact hm.strictMono.monotone (Fin.le_last _)
  refine ⟨x i.castSucc - s, x i.succ - x i.castSucc, by linarith, by linarith, by linarith,
    by linarith, by ring, by ring⟩

include hm in
/-- **Coefficient bounds of `lem:natural-parameter-representation` on the retained mesh.**  For
`C_* ≥ 4`, `1 ≤ ρ ≤ 21/20` (so `ρ_*` and `ρ_J`), `0 < h`, `3h ≤ log 2` and
`u ∈ E_ρ(I_ι)`: `u ≠ s`, `ς(u) ≠ 0`, the weights sum to `ς(u)`, and they are `HullCoefficients`
with `|c_u| ≤ 17 |u - s| h`. -/
theorem retainedHull_coefficients_on_mesh {N : ℕ} {Cstar ρ : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (i : Fin M)
    {u : ℂ} (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    u ≠ (s : ℂ) ∧ Predictor.hullTotalWeight s h u ≠ 0 ∧
      (∑ k : Fin (N + 1) × Bool,
        retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k =
          Predictor.hullTotalWeight s h u) ∧
      HullCoefficients (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u)
        (Predictor.hullEulerOffset s h u) (17 * ‖u - (s : ℂ)‖ * h) := by
  obtain ⟨τ, w, hτ, hw, hwτ, hτw, hl, hr⟩ := retainedHull_mesh_interval hm i
  rw [hl, hr] at hu ⊢
  obtain ⟨hne, hς, hsum, hsec, hcap, hςn, hc⟩ :=
    Predictor.retainedHull_coefficients_on_ellipse (N := N) (Cstar := Cstar) hh h3 hτ hw hwτ hτw
      hρ hρ' hC hu
  have hsum' : ∑ k : Fin (N + 1) × Bool,
      retainedHullWeightsAt N s h Cstar ρ (s + τ) (s + τ + w) u k =
        Predictor.hullTotalWeight s h u := by
    unfold retainedHullWeightsAt
    rw [Fintype.sum_prod_type]
    exact hsum
  refine ⟨hne, hς, hsum', ?_⟩
  exact
    { re_nonneg := fun k => (hsec k.1 k.2).1.le
      im_le := fun k => (hsec k.1 k.2).2
      mass := by rw [hsum']; exact hςn
      c_le := hc }

include hm in
/-- The two instances of the lemma: `ρ_* = 26/25` (`retainedRhoStar`, the manuscript's `1.04` is
the same number as `26/25`; both lie in `[1, 21/20]`). -/
theorem retainedHull_coefficients_on_mesh_rhoStar {N : ℕ} {Cstar : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hC : 4 ≤ Cstar) (i : Fin M) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) Predictor.retainedRhoStar) :
    u ≠ (s : ℂ) ∧ Predictor.hullTotalWeight s h u ≠ 0 ∧
      (∑ k : Fin (N + 1) × Bool,
        retainedHullWeightsAt N s h Cstar Predictor.retainedRhoStar (x i.castSucc) (x i.succ) u k =
          Predictor.hullTotalWeight s h u) ∧
      HullCoefficients
        (retainedHullWeightsAt N s h Cstar Predictor.retainedRhoStar (x i.castSucc) (x i.succ) u)
        (Predictor.hullEulerOffset s h u) (17 * ‖u - (s : ℂ)‖ * h) :=
  retainedHull_coefficients_on_mesh hm hh h3 Predictor.rhoStar_range.1 Predictor.rhoStar_range.2 hC
    i hu

include hm in
/-- `ρ_J = 1 + c_ρ/J` with `J = N + 1` and `0 ≤ c_ρ ≤ J/20`. -/
theorem retainedHull_coefficients_on_mesh_rhoJ {N : ℕ} {Cstar cρ : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hC : 4 ≤ Cstar) (hc0 : 0 ≤ cρ) (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (i : Fin M) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) (Predictor.rhoJ cρ (N + 1))) :
    u ≠ (s : ℂ) ∧ Predictor.hullTotalWeight s h u ≠ 0 ∧
      (∑ k : Fin (N + 1) × Bool,
        retainedHullWeightsAt N s h Cstar (Predictor.rhoJ cρ (N + 1)) (x i.castSucc) (x i.succ) u k =
          Predictor.hullTotalWeight s h u) ∧
      HullCoefficients
        (retainedHullWeightsAt N s h Cstar (Predictor.rhoJ cρ (N + 1)) (x i.castSucc) (x i.succ) u)
        (Predictor.hullEulerOffset s h u) (17 * ‖u - (s : ℂ)‖ * h) := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  exact retainedHull_coefficients_on_mesh hm hh h3 hr.1 hr.2 hC i hu

include hm in
/-- **Real times on the retained mesh.**  For real `u ∈ I_ι` (and `C_* ≥ 1`, `ρ ≥ 1`):
`ς(u) ∈ [0, 1/3]` is real, every weight is a non-negative real number, and the total real part is
at most `1/3`: the starting and auxiliary parameters enter `eq:spectral-hull` as a convex
combination (total weight on the auxiliary parameters `ς(u) ≤ 1/3`). -/
theorem retainedHull_real_time_on_mesh {N : ℕ} {Cstar ρ : ℝ} (hh : 0 < h) (hC : 1 ≤ Cstar)
    (hρ : 1 ≤ ρ) (i : Fin M) {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 / 3 ∧ Predictor.hullTotalWeight s h (u : ℂ) = (y : ℂ)) ∧
      (∀ k : Fin (N + 1) × Bool, ∃ y : ℝ, 0 ≤ y ∧
        retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) k = (y : ℂ)) ∧
      (∑ k : Fin (N + 1) × Bool,
        (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) (u : ℂ) k).re ≤ 1 / 3) := by
  obtain ⟨τ, w, hτ, hw, hwτ, hτw, hl, hr⟩ := retainedHull_mesh_interval hm i
  have hab : x i.castSucc < x i.succ := hm.strictMono (Fin.castSucc_lt_succ)
  have hsa : s ≤ x i.castSucc := (Predictor.s_lt_retainedMesh hm i.castSucc).le
  have hbh : x i.succ ≤ s + h := by rw [hr]; linarith
  obtain ⟨h1, h2, h3⟩ := Predictor.retainedHull_real_time (N := N) (Cstar := Cstar) (ρ := ρ) hh hab
    hsa hbh hC hρ hu
  refine ⟨h1, fun k => h2 k.1 k.2, ?_⟩
  unfold retainedHullWeightsAt
  rw [Fintype.sum_prod_type]
  exact h3

end Mesh

/-! ### Instantiation of the trajectory-neighbourhood control -/

section Control

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)
variable {z : EuclideanSpace ℝ ι} {L θ D V δ : ℝ}

include hm in
/-- **`lem:trajectory-neighborhood` (a), (b) at one time, for the retained construction at a
generic `ρ` (`ρ_J` and `ρ_*`).**  Let `u ∈ E_ρ(I_ι)` (`1 ≤ ρ ≤ 21/20`, `C_* ≥ 4`, `0 < h`,
`3h ≤ log 2`), `g` the Chebyshev coefficients of the update on `I_ι`, and assume the tested
posteriors (the auxiliary points `retainedHullAuxPoint` with the weights
`retainedHullWeight`, with `ν_{s,z}`) satisfy `TrajectoryTested` and the Euler-offset tilt is small
(`TiltSmall`).  Then the density `H_u` of the complex posterior at `(u, Z_u)` relative to `ν_{s,z}`
(`channelComplexTiltDensity` at `(u - s, Z_u - Z^E(u))`, equal to the hull likelihood with the
retained weights) satisfies the `L²` bound, the weighted exponential moment bound, the covariance
bound `158 L` and the directional mean-offset bounds of `trajectory_hull_control`. -/
theorem retainedHull_trajectory_control {Cstar ρ : ℝ} (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (i : Fin M)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ)
    (hT : TrajectoryTested prior s z (hullTestedTime s h)
      (retainedHullAuxPoint prior s h Cstar ρ z g) L θ D V δ)
    (hc : TiltSmall L θ D V δ (Predictor.hullEulerOffset s h u)) :
    let μ := Channel.posterior prior s z
    let H := channelComplexTiltDensity prior s z
      (u - (s : ℂ), retainedHullDisplacement s (x i.castSucc) (x i.succ) g u)
    let Jkl := ∑ k : Fin (N + 1) × Bool, (InformationTheory.klDiv μ
      (Channel.posterior prior (hullTestedTime s h k)
        (retainedHullAuxPoint prior s h Cstar ρ z g k))).toReal
    let ε := ‖Predictor.hullEulerOffset s h u‖ * trajExpBound L θ D V δ / trajExpExponent θ
    let M' := 32 * interpolationRemainderConstant 2 *
      (∑ k : Fin (N + 1) × Bool,
        (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k).re) * Jkl +
      3584 * ε ^ 2
    (MemLp (fun y => H y - 1) 2 μ ∧ (∫ y, ‖H y - 1‖ ^ 2 ∂μ) ≤ M') ∧
    (∀ θ'' : ℝ, θ'' + ‖Predictor.hullEulerOffset s h u‖ ≤ trajExpExponent θ →
      Integrable (fun y => ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y)) μ ∧
      (∫ y, ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y) ∂μ) ≤
        4 * Real.exp (trajExpBound L θ D V δ)) ∧
    (complexFrobeniusNorm (complexCenteredSecondMoment μ H
        (Channel.posteriorFluctuation prior s z)) ≤ 158 * L ∧
      ∀ m : EuclideanSpace ℝ ι, complexFrobeniusNorm (complexCenteredSecondMoment μ H
        (fun y => Channel.posteriorFluctuation prior s z y + m)) ≤ 158 * L) ∧
    (∀ v : EuclideanSpace ℝ ι,
      ‖∑ i, (v i : ℂ) * complexWeightedMean μ H (Channel.posteriorFluctuation prior s z) i‖ ^ 2 ≤
          M' * ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ ∧
        (∑ i, v i * (complexWeightedMean μ H (Channel.posteriorFluctuation prior s z) i).re) ^ 2 ≤
          M' * ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ ∧
        (∑ i, v i * (complexWeightedMean μ H (Channel.posteriorFluctuation prior s z) i).im) ^ 2 ≤
          M' * ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ) := by
  obtain ⟨-, hς, -, hcoef⟩ := retainedHull_coefficients_on_mesh (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have key := trajectory_hull_control hT hcoef hc
  have hH := retainedHullLikelihood_eq prior s hh (by linarith : 0 < Cstar)
    (by linarith : 0 < ρ) (x i.castSucc) (x i.succ) u hς z g
  simp only [] at key ⊢
  rw [hH] at key
  exact key


variable {Q : ℝ}

include hm in
/-- The same instantiation for the sharp consumer `positiveTrajectory_hull_control` (fixed
exponent `1/32`, positive covariance scale `L`, KL budget `Q ≤ trajKLThreshold`): in addition the
hull likelihood has unit mass and a non-zero partition. -/
theorem retainedHull_positiveTrajectory_control {Cstar ρ : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (i : Fin M)
    (g : Fin (N + 1) → EuclideanSpace ℝ ι) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ)
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (retainedHullAuxPoint prior s h Cstar ρ z g) L D Q δ)
    (hc : 64 * ‖Predictor.hullEulerOffset s h u‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80) :
    let μ := Channel.posterior prior s z
    let H := channelComplexTiltDensity prior s z
      (u - (s : ℂ), retainedHullDisplacement s (x i.castSucc) (x i.succ) g u)
    let Jkl := ∑ k : Fin (N + 1) × Bool, (InformationTheory.klDiv μ
      (Channel.posterior prior (hullTestedTime s h k)
        (retainedHullAuxPoint prior s h Cstar ρ z g k))).toReal
    let ε := ‖Predictor.hullEulerOffset s h u‖ * positiveTrajectoryBudget L D Q δ / (1 / 80)
    let M' := 32 * interpolationRemainderConstant 2 *
      (∑ k : Fin (N + 1) × Bool,
        (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k).re) * Jkl +
      3584 * ε ^ 2
    ((∫ y, H y ∂μ) = 1 ∧
      partition μ (fun y => Complex.exp (hullExponent
        (trajCoeff (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u)
          (Predictor.hullEulerOffset s h u))
        (trajStat prior s z (hullTestedTime s h)
          (retainedHullAuxPoint prior s h Cstar ρ z g)) y)) ≠ 0) ∧
    (MemLp (fun y => H y - 1) 2 μ ∧ (∫ y, ‖H y - 1‖ ^ 2 ∂μ) ≤ M') ∧
    (∀ θ'' : ℝ, θ'' + ‖Predictor.hullEulerOffset s h u‖ ≤ (1 / 80) →
      Integrable (fun y => ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y)) μ ∧
      (∫ y, ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y) ∂μ) ≤
        4 * Real.exp (positiveTrajectoryBudget L D Q δ)) ∧
    (complexFrobeniusNorm (complexCenteredSecondMoment μ H
        (Channel.posteriorFluctuation prior s z)) ≤ 158 * L ∧
      ∀ m : EuclideanSpace ℝ ι, complexFrobeniusNorm (complexCenteredSecondMoment μ H
        (fun y => Channel.posteriorFluctuation prior s z y + m)) ≤ 158 * L) ∧
    (∀ v : EuclideanSpace ℝ ι,
      ‖∑ i, (v i : ℂ) * complexWeightedMean μ H (Channel.posteriorFluctuation prior s z) i‖ ^ 2 ≤
          M' * ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ ∧
        (∑ i, v i * (complexWeightedMean μ H (Channel.posteriorFluctuation prior s z) i).re) ^ 2 ≤
          M' * ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ ∧
        (∑ i, v i * (complexWeightedMean μ H (Channel.posteriorFluctuation prior s z) i).im) ^ 2 ≤
          M' * ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ) := by
  obtain ⟨-, hς, -, hcoef⟩ := retainedHull_coefficients_on_mesh (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have key := positiveTrajectory_hull_control hT hcoef hc
  have hH := retainedHullLikelihood_eq prior s hh (by linarith : 0 < Cstar)
    (by linarith : 0 < ρ) (x i.castSucc) (x i.succ) u hς z g
  simp only [] at key ⊢
  rw [hH] at key
  exact key

end Control

end SqrtDiffusion.Posterior
