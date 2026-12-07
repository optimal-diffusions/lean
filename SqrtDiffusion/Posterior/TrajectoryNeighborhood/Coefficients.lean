import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Representation

/-!
# The hull weights satisfy `HullCoefficients` on the narrow ellipses

`hull_coefficients_on_ellipse` (`Predictor/HullGeometry.lean`) gives the sector, cap and
Euler-offset bounds of `lem:natural-parameter-representation` for `1 ≤ ρ ≤ 1.05`, `C_* ≥ 32`,
`3h ≤ log 2`.  Here they are repackaged as `HullCoefficients` for `trajectory_hull_control`.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SqrtDiffusion.Posterior

/-- On `E_ρ(I_q)` (`1 ≤ ρ ≤ 21/20`, `C_* ≥ 32`, `0 < h`, `3h ≤ log 2`) the hull weights
`ς_{j,r,±}(u)` are `HullCoefficients` with Euler-offset bound `|c_u| ≤ 17 |u - s| h`. -/
theorem hullCoefficients_on_ellipse {J : ℕ} (hJ : J ≠ 0) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) {ρ Cstar : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20)
    (hC : 32 ≤ Cstar) (q : Fin J) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (Predictor.directCoarseEndpoint J s h q.castSucc)
      (Predictor.directCoarseEndpoint J s h q.succ) ρ) :
    u ≠ (s : ℂ) ∧ Predictor.hullTotalWeight s h u ≠ 0 ∧
    (∑ k : HullIndex J, hullWeightsAt J s h Cstar ρ q u k = Predictor.hullTotalWeight s h u) ∧
    HullCoefficients (hullWeightsAt J s h Cstar ρ q u) (Predictor.hullEulerOffset s h u)
      (17 * ‖u - (s : ℂ)‖ * h) := by
  obtain ⟨hne, hς, hsum, hsec, -, hnorm, hc⟩ :=
    Predictor.hull_coefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hsum' : ∑ k : HullIndex J, hullWeightsAt J s h Cstar ρ q u k =
      Predictor.hullTotalWeight s h u := by
    unfold hullWeightsAt
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    exact hsum
  refine ⟨hne, hς, hsum', ?_⟩
  exact
    { re_nonneg := fun k => (hsec k.1.1 k.1.2 k.2).1.le
      im_le := fun k => (hsec k.1.1 k.1.2 k.2).2
      mass := by rw [hsum']; exact hnorm
      c_le := hc }

end SqrtDiffusion.Posterior
