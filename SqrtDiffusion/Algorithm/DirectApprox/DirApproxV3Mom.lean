import SqrtDiffusion.Posterior.ForwardMoments

/-! # `lem:forward-posterior-moments` at the nominal points of the sampler: explicit constants

The starting moment event of the sampler is `PosteriorExpMoment prior s z (1/32) (16 d₁)`
(`Algorithm/Execution/NominalMomentProbability`: `nominalMoment_source_bad_measure_le`, level `16 (d_* + p)` with
`p = 𝔏₁`, hence `≤ 16 d₁`).  `forwardPosteriorMoments` (`Posterior/ForwardMoments`) applied with `κ = 1/32`,
`K₀ = 16 d₁` gives, at every point `x = z + (e^τ - 1) m_s(z) + Δ`, `0 ≤ τ ≤ 3h`, `|Δ| ≤ 1`, the own-centred
exponential moment with the **explicit constants**

* exponent `forwardMomentsExp (1/32) = 1/1536`,
* level `forwardMomentsConst (1/32) · (16 + 1) · d₁ = 385 · 17 · d₁ = 6545 d₁`,

and the mean bound `|m_{s+τ}(x) - e^τ m_s(z)| ≤ 385 √(17 d₁)`.  The time condition `3h ≤ τ_*(1/32)` is implied by
`3h ≤ 1/65` (`τ_*(1/32) = log (65/64) ≥ 1/65`).

* `startMoment_at_point`, `startMoment_at_query_point`: the **exact** points (exact-score Euler look-ahead point and
  the auxiliary points of the exact-score comparison, which are at displacement `≤ δ ≤ 1` from `z + (e^{3h}-1) m_s(z)`).
* `startMoment_at_computed_point`: the **computed** points `z + (e^τ - 1) m̂^cache + Δ'` (cache error `E`, displacement
  `Δ'` from the computed Euler point); the cache error adds `(e^τ - 1) E` to the displacement of the exact formulation.
  The mean bound is with respect to the rescaled cache `m̂_u^cache = e^τ m̂_s^cache` and costs `+ 2E`.
* `startMoment_anchor_margin`: the rough anchor bound `≤ √d₂ / 2` of `lem:propagation` ("Moments before a test") when
  `E ≤ √d₁` and `d₂ ≥ 10200000 d₁` (the schedule has `d₂ = 𝔏₂ d₁` with `𝔏₂ ≥ 104^8`).

Nothing here changes the exponent: the result is `(1/1536, 6545 d₁)`, **not** `(1/32, 16 d₁)`.  See
`docs/implementation/T5-v3-moments.md` for why `(1/32, 16 d₁)` does not follow from `lem:forward-posterior-moments` as stated (uniform in `Δ` and `τ`); an exponent-preserving small-displacement variant is plausible, see the review notes.
-/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior

/-! ### The constants for `κ = 1/32` -/

theorem forwardMomentsStartExp_thirtyTwo : forwardMomentsStartExp (1 / 32) = 1 / 128 := by
  unfold forwardMomentsStartExp
  rw [min_eq_left (by norm_num)]
  norm_num

theorem forwardMomentsStartConst_thirtyTwo : forwardMomentsStartConst (1 / 32) = 128 := by
  unfold forwardMomentsStartConst
  rw [max_eq_right (by norm_num)]
  norm_num

/-- `forwardMomentsExp (1/32) = 1/1536`. -/
theorem forwardMomentsExp_thirtyTwo : forwardMomentsExp (1 / 32) = 1 / 1536 := by
  unfold forwardMomentsExp
  rw [forwardMomentsStartExp_thirtyTwo]
  norm_num

/-- `forwardMomentsConst (1/32) = 385`. -/
theorem forwardMomentsConst_thirtyTwo : forwardMomentsConst (1 / 32) = 385 := by
  unfold forwardMomentsConst
  rw [forwardMomentsStartConst_thirtyTwo, forwardMomentsStartExp_thirtyTwo]
  have h : Real.sqrt (128 / (1 / 128)) = 128 := by
    rw [show (128 : ℝ) / (1 / 128) = 128 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h]
  norm_num

/-- `τ_*(1/32) = log (65/64) ≥ 1/65`. -/
theorem one_div_sixtyFive_le_tauStar : (1 / 65 : ℝ) ≤ forwardMomentsTauStar (1 / 32) := by
  unfold forwardMomentsTauStar
  rw [min_eq_left (by norm_num : (1 / 32 : ℝ) / 2 ≤ 1)]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 / 65 by norm_num)
  have hl : Real.log (1 + 1 / 32 / 2) = - Real.log (64 / 65) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [hl]
  linarith

/-- The exponent of the moments at the later nominal points. -/
def momExp : ℝ := 1 / 1536

/-- The level of the moments at the later nominal points, for the starting level `16 d₁`. -/
def momLevel (d₁ : ℝ) : ℝ := 6545 * d₁

theorem momExp_pos : 0 < momExp := by unfold momExp; norm_num

theorem momExp_le : momExp ≤ 1 / 32 := by unfold momExp; norm_num

theorem sixteen_mul_le_momLevel {d₁ : ℝ} (hd₁ : 0 ≤ d₁) : 16 * d₁ ≤ momLevel d₁ := by
  unfold momLevel; linarith

/-! ### Exact points -/

variable {ι : Type*} [Fintype ι]
variable (prior : MeasureTheory.Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Exact point `x = z + (e^τ - 1) m_s(z) + Δ`** (`lem:forward-posterior-moments` at the starting event
`(1/32, 16 d₁)`): own-centred exponential moment `(1/1536, 6545 d₁)` and the mean bound
`|m_{s+τ}(x) - e^τ m_s(z)| ≤ 385 √(17 d₁)`. -/
theorem startMoment_at_point (s τ h : ℝ) (z Δ : EuclideanSpace ℝ ι) {d₁ : ℝ} (hd₁ : 1 ≤ d₁)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d₁)) (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h)
    (h3 : 3 * h ≤ 1 / 65) (hΔ : ‖Δ‖ ≤ 1) :
    PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ) momExp (momLevel d₁) ∧
    ‖Channel.posteriorMean prior (s + τ) (channelEulerPoint prior s τ z Δ) -
        Real.exp τ • Channel.posteriorMean prior s z‖ ≤ 385 * Real.sqrt (17 * d₁) := by
  have h3' : 3 * h ≤ forwardMomentsTauStar (1 / 32) := h3.trans one_div_sixtyFive_le_tauStar
  have hK0 : (0 : ℝ) ≤ 16 * d₁ := by linarith
  obtain ⟨h1, h2⟩ := forwardMoments_nominal prior s τ h z Δ (Channel.posteriorMean prior s z)
    (κ := 1 / 32) (K₀ := 16 * d₁) (A := 16) (d₁ := d₁) (E := 0) (by norm_num) hd₁ hK0 le_rfl hstart
    hτ0 hτh h3' hΔ (by simp)
  rw [forwardMomentsExp_thirtyTwo, forwardMomentsConst_thirtyTwo] at h1
  rw [forwardMomentsConst_thirtyTwo] at h2
  refine ⟨?_, ?_⟩
  · have e : (385 : ℝ) * (16 + 1) * d₁ = momLevel d₁ := by unfold momLevel; ring
    rw [e] at h1
    exact h1
  · have e : (16 + 1) * d₁ = 17 * d₁ := by ring
    rw [e] at h2
    linarith

/-- The same at a query point `x` given by its displacement from `z + (e^τ - 1) m_s(z)`. -/
theorem startMoment_at_query_point (s τ h : ℝ) (z x : EuclideanSpace ℝ ι) {d₁ : ℝ} (hd₁ : 1 ≤ d₁)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d₁)) (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h)
    (h3 : 3 * h ≤ 1 / 65)
    (hx : ‖x - z - (Real.exp τ - 1) • Channel.posteriorMean prior s z‖ ≤ 1) :
    PosteriorExpMoment prior (s + τ) x momExp (momLevel d₁) ∧
    ‖Channel.posteriorMean prior (s + τ) x - Real.exp τ • Channel.posteriorMean prior s z‖ ≤
      385 * Real.sqrt (17 * d₁) := by
  have hxe : x = channelEulerPoint prior s τ z (x - z - (Real.exp τ - 1) • Channel.posteriorMean prior s z) := by
    unfold channelEulerPoint
    module
  have := startMoment_at_point prior s τ h z
    (x - z - (Real.exp τ - 1) • Channel.posteriorMean prior s z) hd₁ hstart hτ0 hτh h3 hx
  rw [← hxe] at this
  exact this

/-! ### Computed points -/

/-- **Computed point `x̂ = z + (e^τ - 1) m̂^cache + Δ'`.**  Let `|m̂^cache - m_s(z)| ≤ E` and `|Δ'| ≤ δ'` with
`(e^τ - 1) E + δ' ≤ 1`.  Then `x̂` is within distance `1` of `z + (e^τ - 1) m_s(z)`, so the exponential moment
`(1/1536, 6545 d₁)` holds at `(s+τ, x̂)` before its test, and
`|m_{s+τ}(x̂) - e^τ m̂^cache| ≤ 385 √(17 d₁) + 2E`. -/
theorem startMoment_at_computed_point (s τ h : ℝ) (z Δ' mhat : EuclideanSpace ℝ ι) {d₁ E δ' : ℝ}
    (hd₁ : 1 ≤ d₁) (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d₁)) (hτ0 : 0 ≤ τ)
    (hτh : τ ≤ 3 * h) (h3 : 3 * h ≤ 1 / 65)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ E) (hΔ' : ‖Δ'‖ ≤ δ')
    (hsmall : (Real.exp τ - 1) * E + δ' ≤ 1) :
    PosteriorExpMoment prior (s + τ) (z + (Real.exp τ - 1) • mhat + Δ') momExp (momLevel d₁) ∧
    ‖Channel.posteriorMean prior (s + τ) (z + (Real.exp τ - 1) • mhat + Δ') -
        Real.exp τ • mhat‖ ≤ 385 * Real.sqrt (17 * d₁) + 2 * E := by
  have h3' : 3 * h ≤ forwardMomentsTauStar (1 / 32) := h3.trans one_div_sixtyFive_le_tauStar
  have hK0 : (0 : ℝ) ≤ 16 * d₁ := by linarith
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hcache
  have hexp1 : 0 ≤ Real.exp τ - 1 := by
    have := Real.one_le_exp hτ0
    linarith
  set Δ : EuclideanSpace ℝ ι := (Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z) + Δ' with hΔdef
  have hpt : z + (Real.exp τ - 1) • mhat + Δ' = channelEulerPoint prior s τ z Δ := by
    unfold channelEulerPoint
    rw [hΔdef]
    module
  have hΔn : ‖Δ‖ ≤ 1 := by
    calc ‖Δ‖ ≤ ‖(Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z)‖ + ‖Δ'‖ := norm_add_le _ _
      _ = (Real.exp τ - 1) * ‖mhat - Channel.posteriorMean prior s z‖ + ‖Δ'‖ := by
          rw [norm_smul, Real.norm_of_nonneg hexp1]
      _ ≤ (Real.exp τ - 1) * E + δ' := by
          gcongr
      _ ≤ 1 := hsmall
  obtain ⟨h1, h2⟩ := forwardMoments_nominal prior s τ h z Δ mhat
    (κ := 1 / 32) (K₀ := 16 * d₁) (A := 16) (d₁ := d₁) (E := E) (by norm_num) hd₁ hK0 le_rfl hstart
    hτ0 hτh h3' hΔn hcache
  rw [forwardMomentsExp_thirtyTwo, forwardMomentsConst_thirtyTwo] at h1
  rw [forwardMomentsConst_thirtyTwo] at h2
  rw [hpt]
  refine ⟨?_, ?_⟩
  · have e : (385 : ℝ) * (16 + 1) * d₁ = momLevel d₁ := by unfold momLevel; ring
    rw [e] at h1
    exact h1
  · have e : (16 + 1) * d₁ = 17 * d₁ := by ring
    rw [e] at h2
    exact h2

/-- `√17 ≤ 4.124`, hence `4 (385 √17 + 2)² ≤ 10200000`. -/
theorem momMargin_numeric : 4 * (385 * Real.sqrt 17 + 2) ^ 2 ≤ 10200000 := by
  have h : Real.sqrt 17 ≤ 4.124 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h0 := Real.sqrt_nonneg 17
  nlinarith

/-- **The rough anchor bound of `lem:propagation`** ("Moments before a test"): `E ≤ √d₁` and `d₂ ≥ 10200000 d₁` give
`385 √(17 d₁) + 2E ≤ √d₂ / 2`. -/
theorem startMoment_anchor_margin {d₁ d₂ E : ℝ} (hd₁ : 0 ≤ d₁) (hE : E ≤ Real.sqrt d₁)
    (hd₂ : 10200000 * d₁ ≤ d₂) :
    385 * Real.sqrt (17 * d₁) + 2 * E ≤ Real.sqrt d₂ / 2 := by
  have h := forwardMoments_margin (κ := 1 / 32) (A := 16) (d₁ := d₁) (d₂ := d₂) (E := E) (by norm_num) hE
    (by
      rw [forwardMomentsConst_thirtyTwo]
      have h1 : (385 : ℝ) * Real.sqrt (16 + 1) + 2 = 385 * Real.sqrt 17 + 2 := by norm_num
      rw [h1]
      nlinarith [momMargin_numeric])
  rw [forwardMomentsConst_thirtyTwo] at h
  have e : (16 + 1) * d₁ = 17 * d₁ := by ring
  rw [e] at h
  exact h

end SqrtDiffusion.Algorithm.DirectApprox
