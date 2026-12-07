import SqrtDiffusion.Posterior.RetainedHull.Coefficients
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.HullDirectionalMean
import SqrtDiffusion.Predictor.HullWeightTimeBound

/-!
# Complex-time domain of the retained hull (N3c, part 1)

`lem:trajectory-neighborhood` (a) on the Bernstein ellipses `E_ρ(I_ι)` of the retained mesh
(`ρ_J` and `ρ_*`, i.e. any `1 ≤ ρ ≤ 21/20`): the retained coefficient map

`u ↦ (c_u, ς_{r,±}(u))`   (`retainedTrajCCoeff`, an *entire* map `ℂ → (Option (Fin (N+1) × Bool) → ℂ)`)

takes the closed filled ellipse into the actual open convergence/non-vanishing domain of the hull
integrals (`actualHullOpen`), so that every normalized moment is holomorphic there.  This is the
retained analogue of `CoarseHullDomain`; the retained weights need no cancellation of `ς`
(`differentiable_retainedHullWeight`).

Nothing about the iterate is assumed: the hypotheses are the genuine posterior tests
`PositiveTrajectoryTested` for the `2J` auxiliary points `retainedHullAuxPoint` of an update with
Chebyshev coefficients `g`, and the tilt guard with the constant `18 h²` (the bound on `‖c_u‖` on the
ellipses, `17 ‖u-s‖ h ≤ 17 · (2001/2000) h²`).
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-! ### The entire coefficient map -/

/-- The entire coefficient map of the retained hull exponent on the subinterval `[a, b]`:
`none ↦ c_u` (Euler offset), `some (r, σ) ↦ ς_{r,σ}(u)`. -/
def retainedTrajCCoeff (N : ℕ) (s h Cstar ρ a b : ℝ) (u : ℂ) :
    Option (Fin (N + 1) × Bool) → ℂ
  | none => Predictor.hullEulerOffset s h u
  | some k => retainedHullWeightsAt N s h Cstar ρ a b u k

theorem differentiable_retainedTrajCCoeff (N : ℕ) (s h Cstar ρ a b : ℝ) :
    Differentiable ℂ (retainedTrajCCoeff N s h Cstar ρ a b) := by
  apply differentiable_pi.mpr
  intro i
  cases i with
  | none =>
    change Differentiable ℂ (Predictor.hullEulerOffset s h)
    unfold Predictor.hullEulerOffset
    exact (((Predictor.differentiable_hullScale s).sub_const 1).mul
      (differentiable_const _ |>.sub (Predictor.differentiable_hullScale s))).div_const _
  | some k =>
    exact Predictor.differentiable_retainedHullWeight N s h Cstar ρ a b k.1 k.2

theorem retainedTrajCCoeff_eq (N : ℕ) (s h Cstar ρ a b : ℝ) (u : ℂ) :
    retainedTrajCCoeff N s h Cstar ρ a b u =
      trajCoeff (retainedHullWeightsAt N s h Cstar ρ a b u) (Predictor.hullEulerOffset s h u) := by
  funext i
  cases i <;> rfl

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (N : ℕ) (s h Cstar ρ a b : ℝ) (z : EuclideanSpace ℝ ι)
  (g : Fin (N + 1) → EuclideanSpace ℝ ι)

/-- The actual open domain of the retained hull in the time variable: the preimage of the actual
convergence/non-zero-partition domain `actualHullOpen` under the entire coefficient map. -/
def retainedTrajCOpen : Set ℂ :=
  retainedTrajCCoeff N s h Cstar ρ a b ⁻¹'
    actualHullOpen prior s z (hullTestedTime s h) (retainedHullAuxPoint prior s h Cstar ρ z g)

theorem isOpen_retainedTrajCOpen {D : ℝ} (hexp : PosteriorExpMoment prior s z (1 / 32) D) :
    IsOpen (retainedTrajCOpen prior N s h Cstar ρ a b z g) :=
  (isOpen_actualHullOpen prior s z (hullTestedTime s h)
    (retainedHullAuxPoint prior s h Cstar ρ z g) hexp).preimage
    (differentiable_retainedTrajCCoeff N s h Cstar ρ a b).continuous

/-! ### Coefficient facts on the ellipses of the retained mesh -/

section Ellipse

variable {N : ℕ} {M : ℕ} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)

include hm in
/-- The ellipse `E_ρ(I_ι)` (`1 ≤ ρ ≤ 21/20`) avoids `s` and lies within `(2001/2000) h` of it. -/
theorem retainedTrajC_norm_sub_le {ρ : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (i : Fin M) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    ‖u - (s : ℂ)‖ ≤ 2001 / 2000 * h := by
  obtain ⟨τ, w, hτ, hw, hwτ, hτw, hl, hr⟩ := retainedHull_mesh_interval hm i
  rw [hl, hr] at hu
  exact (Predictor.retainedHull_ellipse_displacement hτ hw hwτ hτw hρ hρ' hu).2.2.1

include hm in
/-- **Coefficient facts on `E_ρ(I_ι)`** (`1 ≤ ρ ≤ 21/20`, `C_* ≥ 4`, `3h ≤ log 2`): the ellipse
avoids `s`, `ς(u) ≠ 0`, `|u - s| ≤ (2001/2000) h`, every weight has strictly positive real part,
the weights are `HullCoefficients` with `|c_u| ≤ 17 |u - s| h ≤ 18 h²`, and
`|ς(u)| ≤ |u - s|/(3h)`. -/
theorem retainedTrajC_ellipse_facts {Cstar ρ : ℝ} (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (i : Fin M) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ) :
    u ≠ (s : ℂ) ∧ Predictor.hullTotalWeight s h u ≠ 0 ∧ ‖u - (s : ℂ)‖ ≤ 2001 / 2000 * h ∧
      (∀ k : Fin (N + 1) × Bool,
        0 < (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k).re) ∧
      HullCoefficients (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u)
        (Predictor.hullEulerOffset s h u) (17 * ‖u - (s : ℂ)‖ * h) ∧
      ‖Predictor.hullEulerOffset s h u‖ ≤ 18 * h ^ 2 ∧
      ‖Predictor.hullTotalWeight s h u‖ ≤ ‖u - (s : ℂ)‖ / (3 * h) := by
  obtain ⟨hne, hς, -, hcoef⟩ := retainedHull_coefficients_on_mesh (N := N) (Cstar := Cstar) hm hh
    h3 hρ hρ' hC i hu
  obtain ⟨τ, w, hτ, hw, hwτ, hτw, hl, hr⟩ := retainedHull_mesh_interval hm i
  rw [hl, hr] at hu
  have hdisp := (Predictor.retainedHull_ellipse_displacement hτ hw hwτ hτw hρ hρ' hu).2.2.1
  obtain ⟨-, -, -, hpos, -⟩ := Predictor.retainedHull_coefficients_on_ellipse (N := N)
    (Cstar := Cstar) hh h3 hτ hw hwτ hτw hρ hρ' hC hu
  have hnorm : ‖Predictor.hullEulerOffset s h u‖ ≤ 18 * h ^ 2 := by
    have h1 := hcoef.c_le
    nlinarith [mul_le_mul_of_nonneg_right hdisp hh.le, norm_nonneg (u - (s : ℂ))]
  refine ⟨hne, hς, hdisp, ?_, hcoef, hnorm, Predictor.norm_hullTotalWeight_le_time_third hh hdisp⟩
  intro k
  rw [hl, hr]
  exact (hpos k.1 k.2).1

end Ellipse

/-! ### The filled ellipse lies in the actual open domain -/

section Subset

variable {N M : ℕ} {s h Cstar ρ : ℝ} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)
variable {z : EuclideanSpace ℝ ι} {g : Fin (N + 1) → EuclideanSpace ℝ ι} {L D Q δ : ℝ}

include hm in
/-- **The tilt guard on the ellipse.**  The guard with the constant `18 h²` (the bound of
`‖c_u‖` on `E_ρ(I_ι)`) is the `TiltSmall` hypothesis of the hull control at every point of the
ellipse. -/
theorem retainedTrajC_point_tilt_small (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ)
    (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (i : Fin M) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ)
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (retainedHullAuxPoint prior s h Cstar ρ z g) L D Q δ)
    (hc : 64 * (18 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80) :
    64 * ‖Predictor.hullEulerOffset s h u‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80 := by
  obtain ⟨-, -, -, -, -, hnorm, -⟩ := retainedTrajC_ellipse_facts (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
  have hden : (1 / 80 : ℝ) * min 1 L ≤ 1 / 80 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L)
      (by norm_num : (0 : ℝ) ≤ 1 / 80)
  have hlog : 0 ≤ Real.log (16 / ((1 / 80) * min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    (by linarith [hT.one_le_budget])).trans hc

include hm in
/-- **The actual closed filled ellipse `E_ρ(I_ι)` is contained in the genuine open domain of the
retained hull** (convergence slab and non-zero partition function), derived from the tested
posteriors and the tilt guard. -/
theorem panelEllipse_subset_retainedTrajCOpen (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (i : Fin M)
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (retainedHullAuxPoint prior s h Cstar ρ z g) L D Q δ)
    (hc : 64 * (18 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80) :
    Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ ⊆
      retainedTrajCOpen prior N s h Cstar ρ (x i.castSucc) (x i.succ) z g := by
  intro u hu
  obtain ⟨-, -, -, hpos, hσ, -, -⟩ := retainedTrajC_ellipse_facts (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have hc' := retainedTrajC_point_tilt_small prior hm hh h3 hρ hρ' hC i hu hT hc
  have hcontrol := positiveTrajectory_hull_control hT hσ hc'
  change retainedTrajCCoeff N s h Cstar ρ (x i.castSucc) (x i.succ) u ∈ actualHullOpen prior s z _ _
  rw [retainedTrajCCoeff_eq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    exact hpos k
  · change 2 * ∑ k, (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k).re < 1
    linarith [hσ.sum_re_le]
  · exact hT.tilt_norm_lt prior hc'
  · change hullIntegral _ (fun _ => (1 : ℂ)) _ _ ≠ 0
    simpa only [hullIntegral, smul_eq_mul, mul_one, partition] using hcontrol.1.2

end Subset

end SqrtDiffusion.Posterior
