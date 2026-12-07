import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsm
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.RowInduction

/-!
# The good event of the v3 KL assembly: the forward moment supply at computed points

`docs/implementation/T5-v3-good-event.md`.  Deterministic consequences of the starting event `PosteriorExpMoment prior s z (1/32) (16 d₁)` and the
cache error `‖m̂ - m_s(z)‖ ≤ E_c` at the *computed* nominal points `x = z + (e^τ - 1) m̂ + Δ'` (Euler points `Δ' = 0`, auxiliary points
`Δ' = ` auxiliary shift, Picard and validation nodes `Δ' = ` hull displacement), for `0 ≤ τ ≤ 3h`:

* `dirKLGood_loc_computed_point`: the exponential moment bound with exponent `ϑ ≤ 1/131 · 16 d₁/(40 d₁ + 1218)` (in particular `1/10400`) and level
  `16 d₁` (`ExpG.expMoment_at_point`, Jensen scaling);
* `dirKLGood_anc_computed_point`: the anchor `e^τ m̂` is within `385 √(17 d₁) + 2 E_c` of `m_{s+τ}(x)` (`startMoment_at_computed_point`);
* `dirKLGood_euler_loc`, `dirKLGood_euler_anc`: the same at the Euler quadrature points `dirApproxV3KLPoint P h z cache j`.

Nothing here reads the program; these are the statements of `lem:forward-posterior-moments` used as "moments before a test" in `lem:propagation`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
universe u

section Computed

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The displacement of a computed point from `z + (e^τ - 1) m_s(z)` is at most `1`. -/
theorem dirKLGood_displacement_le (s τ : ℝ) (z Δ' mhat : EuclideanSpace ℝ ι) {E δ' : ℝ}
    (hτ0 : 0 ≤ τ) (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ E) (hΔ' : ‖Δ'‖ ≤ δ')
    (hsmall : (Real.exp τ - 1) * E + δ' ≤ 1) :
    ‖(Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z) + Δ'‖ ≤ 1 := by
  have hexp1 : 0 ≤ Real.exp τ - 1 := by
    have := Real.one_le_exp hτ0
    linarith
  calc ‖(Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z) + Δ'‖
      ≤ ‖(Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z)‖ + ‖Δ'‖ := norm_add_le _ _
    _ = (Real.exp τ - 1) * ‖mhat - Channel.posteriorMean prior s z‖ + ‖Δ'‖ := by
        rw [norm_smul, Real.norm_of_nonneg hexp1]
    _ ≤ (Real.exp τ - 1) * E + δ' := by gcongr
    _ ≤ 1 := hsmall

/-- **Exponential moment bound `(ϑ, 16 d₁)` at the computed point** `z + (e^τ - 1) m̂ + Δ'`, from the starting event and the cache error. -/
theorem dirKLGood_loc_computed_point (s τ h : ℝ) (z Δ' mhat : EuclideanSpace ℝ ι) {d1 E δ' ϑ : ℝ}
    (hd1 : 1 ≤ d1) (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1)) (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h)
    (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048) (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ E)
    (hΔ' : ‖Δ'‖ ≤ δ') (hsmall : (Real.exp τ - 1) * E + δ' ≤ 1)
    (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)) :
    PosteriorExpMoment prior (s + τ) (z + (Real.exp τ - 1) • mhat + Δ') ϑ (16 * d1) := by
  have hpt : z + (Real.exp τ - 1) • mhat + Δ' =
      channelEulerPoint prior s τ z ((Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z) + Δ') := by
    unfold channelEulerPoint
    module
  rw [hpt]
  exact SqrtDiffusion.RhoJ.ExpG.expMoment_at_point prior s τ h z _ hd1 hstart hτ0 hτh h3e
    (dirKLGood_displacement_le prior s τ z Δ' mhat hτ0 hcache hΔ' hsmall) hϑ

/-- **Anchor accuracy at the computed point**: `‖e^τ m̂ - m_{s+τ}(x)‖ ≤ 385 √(17 d₁) + 2 E`. -/
theorem dirKLGood_anc_computed_point (s τ h : ℝ) (z Δ' mhat : EuclideanSpace ℝ ι) {d1 E δ' : ℝ}
    (hd1 : 1 ≤ d1) (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1)) (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h)
    (h3 : 3 * h ≤ 1 / 65) (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ E)
    (hΔ' : ‖Δ'‖ ≤ δ') (hsmall : (Real.exp τ - 1) * E + δ' ≤ 1) :
    ‖Real.exp τ • mhat - Channel.posteriorMean prior (s + τ) (z + (Real.exp τ - 1) • mhat + Δ')‖ ≤
      385 * Real.sqrt (17 * d1) + 2 * E := by
  rw [norm_sub_rev]
  exact (startMoment_at_computed_point prior s τ h z Δ' mhat hd1 hstart hτ0 hτh h3 hcache hΔ' hsmall).2

end Computed

section Euler

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams)

/-- The scale of the Euler quadrature point `j` is in `[1, e^{3h}]` and its time increment is in `[0, 3h]`. -/
theorem dirKLGood_euler_time_bounds {h : ℝ} (hh : 0 ≤ h) (j : Fin (P.J + 2)) :
    0 ≤ Real.log (dirApproxV3KLScale P h j) ∧ Real.log (dirApproxV3KLScale P h j) ≤ 3 * h ∧
      1 ≤ dirApproxV3KLScale P h j ∧ dirApproxV3KLScale P h j ≤ Real.exp (3 * h) := by
  have hvp : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv1 : 1 ≤ dirApproxV3KLScale P h j := Tests.one_le_approxKLScale hvp P.J j
  have hv2 : dirApproxV3KLScale P h j ≤ Real.exp (3 * h) := Tests.approxKLScale_le hvp P.J j
  refine ⟨Real.log_nonneg hv1, ?_, hv1, hv2⟩
  calc Real.log (dirApproxV3KLScale P h j) ≤ Real.log (Real.exp (3 * h)) :=
        Real.log_le_log (by linarith) hv2
    _ = 3 * h := Real.log_exp _

/-- The Euler quadrature point `j` is `z + (e^{τ_j} - 1) m̂` with `τ_j = log v_j`. -/
theorem dirKLGood_euler_point_eq {h : ℝ} (hh : 0 ≤ h) (z cache : EuclideanSpace ℝ ι) (j : Fin (P.J + 2)) :
    z + (Real.exp (Real.log (dirApproxV3KLScale P h j)) - 1) • cache + (0 : EuclideanSpace ℝ ι) =
      dirApproxV3KLPoint P h z cache j := by
  obtain ⟨hl0, -, hv1, -⟩ := dirKLGood_euler_time_bounds P hh j
  have hexp : Real.exp (Real.log (dirApproxV3KLScale P h j)) = dirApproxV3KLScale P h j :=
    Real.exp_log (by linarith)
  rw [hexp]
  simp [dirApproxV3KLPoint, Tests.approxKLPoint, dirApproxV3KLScale]

/-- The smallness `(e^{τ_j} - 1) E ≤ 1` at every Euler quadrature point, from `(e^{3h} - 1) E ≤ 1`. -/
theorem dirKLGood_euler_small {h E : ℝ} (hh : 0 ≤ h) (hE : 0 ≤ E) (hsmall : (Real.exp (3 * h) - 1) * E ≤ 1)
    (j : Fin (P.J + 2)) :
    (Real.exp (Real.log (dirApproxV3KLScale P h j)) - 1) * E + ‖(0 : EuclideanSpace ℝ ι)‖ ≤ 1 := by
  obtain ⟨hl0, -, hv1, hv2⟩ := dirKLGood_euler_time_bounds P hh j
  have hexp : Real.exp (Real.log (dirApproxV3KLScale P h j)) = dirApproxV3KLScale P h j :=
    Real.exp_log (by linarith)
  rw [hexp, norm_zero, add_zero]
  have : dirApproxV3KLScale P h j - 1 ≤ Real.exp (3 * h) - 1 := by linarith
  nlinarith

/-- **Exponential moment bound `(ϑ, 16 d₁)` at every Euler quadrature point** (no exceptional event). -/
theorem dirKLGood_euler_loc (s h : ℝ) (z cache : EuclideanSpace ℝ ι) {d1 E ϑ : ℝ} (hd1 : 1 ≤ d1)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1)) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hh : 0 ≤ h) (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048) (hsmall : (Real.exp (3 * h) - 1) * E ≤ 1)
    (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)) (j : Fin (P.J + 2)) :
    PosteriorExpMoment prior (dirApproxV3KLTime P s h j) (dirApproxV3KLPoint P h z cache j) ϑ (16 * d1) := by
  obtain ⟨hl0, hlh, -, -⟩ := dirKLGood_euler_time_bounds P hh j
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hcache
  have := dirKLGood_loc_computed_point prior s (Real.log (dirApproxV3KLScale P h j)) h z (0 : EuclideanSpace ℝ ι)
    cache hd1 hstart hl0 hlh h3e hcache (le_refl _) (dirKLGood_euler_small P hh hE0 hsmall j) hϑ
  rw [dirKLGood_euler_point_eq P hh z cache j] at this
  exact this

/-- **Anchor accuracy at every Euler quadrature point** (`dirKL_anc_euler`): `‖v_j m̂ - m_{u_j}(z_j)‖ ≤ R`. -/
theorem dirKLGood_euler_anc (s h : ℝ) (z cache : EuclideanSpace ℝ ι) {d1 E R : ℝ} (hd1 : 1 ≤ d1)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1)) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ 1 / 65) (hsmall : (Real.exp (3 * h) - 1) * E ≤ 1)
    (hR : 385 * Real.sqrt (17 * d1) + 2 * E ≤ R) (j : Fin (P.J + 2)) :
    ‖dirApproxV3KLCenter P h cache j -
      Channel.posteriorMean prior (dirApproxV3KLTime P s h j) (dirApproxV3KLPoint P h z cache j)‖ ≤ R :=
  dirKL_anc_euler prior P s h z cache hd1 hstart hcache hh h3 hsmall hR j

end Euler

end SqrtDiffusion.Algorithm.DirectApprox
