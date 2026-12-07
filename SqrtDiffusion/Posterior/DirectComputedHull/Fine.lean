import SqrtDiffusion.Posterior.FineLocalEllipse
import SqrtDiffusion.Predictor.DirectUpdate

/-!
# The computed fine iterate: local posterior bounds (T5 item 3, part 11)

On fine intervals the manuscript does not use the hull (there are no acceptance tests): the posterior bounds
along the computed single-panel iterate come from the local posterior bounds `lem:local-posterior` at the
starting point (`FineLocalNeighborhood`, `FineLocalEllipse`), applied with the displacement `Δ(u)` of the
computed iterate from the EXACT-score Euler trajectory,
`Δ(u) = Z^P(u) - Z^E(u) = (e^{u-s} - 1)(m̂ - m_s(z)) + (𝒰f)(u)`,
which contains the cache error.  These local bounds are displacement-agnostic, so the computed cache enters
only through the hypothesis `‖Δ(u)‖ ≤ c₁/√d₁`.

* `fine_computed_displacement_le`: `‖Δ(u)‖ ≤ E_c + δ_f` for the direct single-panel update
  `directFineUpdate` with cache `m̂`;
* `directComputed_fine_real_bounds`: at every real `u ∈ [s, s+h]`, the mean offset
  `‖m_u(Z^P(u)) - e^{u-s} m_s(z)‖`, the covariance `|C_u(Z^P(u))|_F`, and the exponential moment bound
  `eq:exp-moment` at `(u, Z^P(u))` (constants `(c/72, (18+c) C)`).
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The displacement of a real curve `W` from the exact-score Euler trajectory is the real part of the Euler
tilt parameter: `W(u) = z + (e^{u-s} - 1) m_s + Δ(u)`. -/
theorem channelEulerPoint_sub_directEuler (s u : ℝ) (z : EuclideanSpace ℝ ι) (W : EuclideanSpace ℝ ι) :
    channelEulerPoint prior s (u - s) z
        (W - Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u) = W := by
  unfold channelEulerPoint Predictor.directEulerCurve
  abel

/-- **Displacement of the computed single-panel iterate.**  For the direct single-panel update with cache
`m̂` (`‖m̂ - m_s(z)‖ ≤ E_c`) and correction `(𝒰f)(u)` of norm at most `δ_f`, the displacement from the
exact-score Euler trajectory is at most `E_c + δ_f` at every `u ∈ [s, s + h]`, `3h ≤ log 2`. -/
theorem fine_computed_displacement_le {J : ℕ} (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (z mhat : EuclideanSpace ℝ ι)
    (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (previous : ℝ → EuclideanSpace ℝ ι)
    {u : ℝ} (hu : u ∈ Set.Icc s (s + h)) {Ec δf : ℝ}
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hcorr : ‖Predictor.directFineNodalIntegral hJ s h
      (Predictor.directFineSamples hJ s h mhat F previous) u‖ ≤ δf) :
    ‖Predictor.directFineUpdate hJ s h z mhat F previous u -
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u‖ ≤ Ec + δf := by
  have e : Predictor.directFineUpdate hJ s h z mhat F previous u -
      Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u =
      (Real.exp (u - s) - 1) • (mhat - Channel.posteriorMean prior s z) +
        Predictor.directFineNodalIntegral hJ s h
          (Predictor.directFineSamples hJ s h mhat F previous) u := by
    unfold Predictor.directFineUpdate Predictor.directEulerCurve
    module
  have hv : Real.exp (u - s) ≤ 2 := by
    calc Real.exp (u - s) ≤ Real.exp (3 * h) := Real.exp_le_exp.mpr (by linarith [hu.2])
      _ ≤ 2 := (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))
  have hv1 : 1 ≤ Real.exp (u - s) := Real.one_le_exp (by linarith [hu.1])
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ hcorr)
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  calc (Real.exp (u - s) - 1) * ‖mhat - Channel.posteriorMean prior s z‖
      ≤ 1 * Ec := mul_le_mul (by linarith) hmhat (norm_nonneg _)
        (by norm_num)
    _ = Ec := one_mul _

/-- **Local posterior bounds along the computed fine iterate** (`lem:fine-propagation`, posterior part;
`lem:local-posterior` applied with the displacement of the computed iterate from the exact-score Euler
trajectory).  Let `W : ℝ → ℝ^ι` be any real curve (in particular the computed fine candidate
`directFineUpdate … m̂ …`), `(s, z)` satisfy the local moment bound `LocalMoments prior s z c C d₁`, `u ∈ [s, s+h]`
with `h d₁ ≤ c₁`, and the displacement `‖W(u) - Z^E(u)‖ ≤ c₁/√d₁` (`c₁ = fineLocalRadius c C`).  Then the mean
offset, the covariance, and the exponential moment bound hold at `(u, W(u))`. -/
theorem directComputed_fine_real_bounds (s u : ℝ) (z : EuclideanSpace ℝ ι) (W : EuclideanSpace ℝ ι)
    {c C d₁ h : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hd₁ : 1 ≤ d₁)
    (hm : LocalMoments prior s z c C d₁) (hu : u ∈ Set.Icc s (s + h))
    (hmargin : h * d₁ ≤ fineLocalRadius c C)
    (hΔ : ‖W - Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u‖ ≤
      fineLocalRadius c C / Real.sqrt d₁) :
    ‖Channel.posteriorMean prior u W - Real.exp (u - s) • Channel.posteriorMean prior s z‖ ≤
        fineLocalMeanTimeConstant c C * h * (d₁ * Real.sqrt d₁) +
          fineLocalMeanSpaceConstant c C *
            ‖W - Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) u‖ * d₁ ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u W)) ≤ fineLocalCovConstant c C * d₁ ∧
      LocalMoments prior u W (c / 72) ((18 + c) * C) d₁ := by
  have hpt := channelEulerPoint_sub_directEuler prior s u z W
  obtain ⟨h1, h2⟩ := fineLocal_interval_real_bounds prior s u z _ hc hC hd₁ hm hu hmargin hΔ
  rw [hpt] at h1 h2
  have hτ : |u - s| ≤ fineLocalRadius c C / d₁ := by
    have hτ0 : 0 ≤ u - s := by linarith [hu.1]
    have hτh : u - s ≤ h := by linarith [hu.2]
    have hd₁0 : 0 < d₁ := by linarith
    rw [abs_of_nonneg hτ0, le_div_iff₀ hd₁0]
    nlinarith
  have h3 := fineLocal_real_time_moment prior s (u - s) z _ hc hC hd₁ hm hτ hΔ
  rw [hpt, show s + (u - s) = u by ring] at h3
  exact ⟨h1, h2, h3⟩

end SqrtDiffusion.Posterior
