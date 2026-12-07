import SqrtDiffusion.Tests.ApproxMoment.KLSound

/-! # Soundness and completeness of the forward KL test, probabilistic form

History `x : H` (the data before the fresh arrays: starting point `z x`, raw cache `cache x`),
arrays `G ~ klArrayLaw J Jc`.  The exceptional events are

* `E1 = klExactMedianBad`: the exact-score median is farther than `δ` from `S*_KL`
  (`approxKLExactStatistic_close_except`, probability `exp(-9J_cov/32)` per history, Fubini over `μ`);
* `E2`: the computed median is farther than `θ/L₂` from the exact-score median
  (`klStatisticError_probability_le`, the first failure of a prescribed replica score bound).

Outside `E1 ∪ E2` and the localization event (hypotheses almost everywhere in the history) the
deterministic statements of `KLSound.lean` hold.  See `docs/implementation/T5-v3-kl-sound.md`, §2.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- **`E1`**: the exact-score median is farther than `δ` from `S*_KL`, along a history and an array. -/
def klExactMedianBad (prior : Measure E) [IsProbabilityMeasure prior] (s vp ah δ : ℝ) (J Jc : ℕ)
    (z cache : H → E) : Set (H × (Fin Jc → Fin (J + 2) → E)) :=
  {p | δ < |approxKLExactStatistic prior s vp ah J Jc (z p.1) (cache p.1) p.2 -
    approxKLTarget prior s vp J (z p.1) (cache p.1)|}

/-- **`E2` bound** (`lem:forward-kl-score`, median form): the right-hand side of
`klStatisticError_probability_le`, with the retention parameters `Lr, cr`, the domination constant `Cd`, the trace
budget `trB`, the displacement margin `Bδ` and the score error `ε`. -/
def klScoreFailure (μuniv : ℝ≥0∞) (J Jc : ℕ) (vp ah Lr cr Cd trB Bδ ε θ L2 : ℝ) : ℝ≥0∞ :=
  ((Jc * ((J + 2) * 2) : ℕ) : ℝ≥0∞) * (μuniv * ENNReal.ofReal (Real.exp (-Lr / (2 * cr)))) +
    (Jc : ℝ≥0∞) * ENNReal.ofReal (8 * (Cd * Real.exp (1 + cr / (2 * Lr) + trB / 2)) * (1 + Bδ) *
      (vp - 1) ^ 2 * ε ^ 2 * L2 ^ 2 / (ah * θ ^ 2))

/-- **`E1` has probability at most `μ(univ) exp(-9 J_cov/32)`**: per history by
`approxKLExactStatistic_close_except` (moment conditions at the `J+2` nodes almost everywhere in the history),
then Fubini. The measurability of `E1` is a hypothesis. -/
theorem klExactMedianBad_measure_le (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure H) [IsFiniteMeasure μ] (s vp ah c0 C0 rate D L δ : ℝ) (J Jc : ℕ) (z cache : H → E)
    (hvp : 1 ≤ vp) (hvp2 : vp ≤ 2) (hah : 0 < ah) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hm : ∀ᵐ x ∂μ, ∀ j : Fin (J + 2),
      mixedTimeMomentConditions prior s (z x) (cache x) (approxKLScale vp J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision vp ah J j * 2 ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (hδ : 0 < δ) (hB : 8 * (approxKLReplicaBudget vp ah J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (hmeas : MeasurableSet (klExactMedianBad prior s vp ah δ J Jc z cache)) :
    (μ.prod (klArrayLaw (ι := ι) J Jc)) (klExactMedianBad prior s vp ah δ J Jc z cache) ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) := by
  rw [Measure.prod_apply hmeas]
  calc ∫⁻ x, klArrayLaw (ι := ι) J Jc (Prod.mk x ⁻¹' klExactMedianBad prior s vp ah δ J Jc z cache) ∂μ
      ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hm] with x hx
        exact approxKLExactStatistic_close_except prior s vp ah c0 C0 rate D L δ J Jc (z x) (cache x)
          hvp hvp2 hah hc0 hD hrate hK0 hL hLD hx hprec hδ hB
    _ = μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) := by
        rw [lintegral_const, mul_comm]

/-- The localization event and cache accuracy at a history: the starting exponential moment and the raw cache error. -/
def KLStartHyp (prior : Measure E) [IsProbabilityMeasure prior] (s κ K0 d1 : ℝ) (z cache : E) : Prop :=
  Posterior.PosteriorExpMoment prior s z κ K0 ∧ ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1

/-- **Soundness of the forward KL test, probabilistic form.**  For every history and array outside `E1 ∪ E2`
(and almost every history satisfies `KLStartHyp`), `Ŝ_KL ≤ crit` implies
`KL(ν_{s,z}‖ν_{s+3h,z_+}) ≤ crit + (δ + θ/L₂) + 18h²K_H`.  The exceptional probability is at most
`μ(univ) exp(-9J_cov/32)` (`E1`) plus `klScoreFailure` (`E2`). -/
theorem klSound_probability_le (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure H) [IsFiniteMeasure μ] (field : ℝ → E → E)
    (s h κ K0 d1 ah crit δ : ℝ) (c0 C0 rate D L : ℝ) (Lr cr Cd trB Bδ ε θ L2 : ℝ) (J Jc : ℕ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E)
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ)
    (hJ : 1 ≤ J) (hJc : 0 < Jc) (hah : 0 < ah) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0' : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D) (hδ : 0 < δ)
    (hcert : ∀ᵐ x ∂μ, KLStartHyp prior s κ K0 d1 (z x) (cache x))
    (hm : ∀ᵐ x ∂μ, ∀ j : Fin (J + 2),
      mixedTimeMomentConditions prior s (z x) (cache x) (approxKLScale (Real.exp (3 * h)) J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision (Real.exp (3 * h)) ah J j * 2 ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (hB : 8 * (approxKLReplicaBudget (Real.exp (3 * h)) ah J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (hmeas : MeasurableSet (klExactMedianBad prior s (Real.exp (3 * h)) ah δ J Jc z cache))
    (hLr : 0 < Lr) (hcr : 0 < cr) (hCd : 0 ≤ Cd) (hT : 0 ≤ trB) (hBδ : 0 ≤ Bδ)
    (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε J z cache barX)
    (hθ : 0 < θ) (hL2 : 0 < L2) :
    (μ.prod (klArrayLaw (ι := ι) J Jc))
      {p | approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc (z p.1) (cache p.1) p.2 ≤ crit ∧
        crit + (δ + θ / L2) + klDyadicLower κ K0 d1 h < approxKLForward prior s h (z p.1) (cache p.1)} ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) +
        klScoreFailure (μ Set.univ) J Jc (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε θ L2 := by
  have hvp : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hvp2 : Real.exp (3 * h) ≤ 2 :=
    (Posterior.exp_le_of_le_forwardMomentsTauStar hκ h3).trans (by have := min_le_right (κ / 2) 1; linarith)
  have hE1 := klExactMedianBad_measure_le prior μ s (Real.exp (3 * h)) ah c0 C0 rate D L δ J Jc z cache
    hvp hvp2 hah hc0 hD hrate hK0' hL hLD hm hprec hδ hB hmeas
  have hE2 := klStatisticError_probability_le μ prior field s (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε J Jc
    hJc hvp hah hLr hcr hCd hT hBδ z cache barX hz hc hb hyp θ L2 hθ hL2
  have hae : ∀ᵐ p ∂(μ.prod (klArrayLaw (ι := ι) J Jc)),
      KLStartHyp prior s κ K0 d1 (z p.1) (cache p.1) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := klArrayLaw (ι := ι) J Jc)).ae hcert
  refine (measure_mono_ae (hae.mono fun p hp hbad => ?_)).trans
    ((measure_union_le _ _).trans (add_le_add hE1 hE2))
  by_contra hnot
  simp only [Set.mem_union, not_or, klExactMedianBad, Set.mem_ofPred_eq, not_lt] at hnot
  exact absurd (approxKL_sound_of_close prior field hκ hK0 hp.1 hp.2 hh0 h3 hJ hnot.1 hnot.2 hbad.1) (not_le.mpr hbad.2)

/-- **Completeness of the forward KL test, probabilistic form.**  For every history and array outside
`E1 ∪ E2`, forward KL at most `c₀` with `2c₀ + e_up + (δ + θ/L₂) ≤ crit` forces acceptance
`Ŝ_KL ≤ crit`. -/
theorem klComplete_probability_le (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure H) [IsFiniteMeasure μ] (field : ℝ → E → E)
    (s h κ K0 d1 ah crit δ c1 : ℝ) (c0 C0 rate D L : ℝ) (Lr cr Cd trB Bδ ε θ L2 : ℝ) (J Jc : ℕ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E)
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ)
    (hJ : 1 ≤ J) (hJc : 0 < Jc) (hah : 0 < ah) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0' : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D) (hδ : 0 < δ)
    (hmargin : 2 * c1 + klDyadicUpper κ K0 d1 h J + (δ + θ / L2) ≤ crit)
    (hcert : ∀ᵐ x ∂μ, KLStartHyp prior s κ K0 d1 (z x) (cache x))
    (hm : ∀ᵐ x ∂μ, ∀ j : Fin (J + 2),
      mixedTimeMomentConditions prior s (z x) (cache x) (approxKLScale (Real.exp (3 * h)) J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision (Real.exp (3 * h)) ah J j * 2 ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (hB : 8 * (approxKLReplicaBudget (Real.exp (3 * h)) ah J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (hmeas : MeasurableSet (klExactMedianBad prior s (Real.exp (3 * h)) ah δ J Jc z cache))
    (hLr : 0 < Lr) (hcr : 0 < cr) (hCd : 0 ≤ Cd) (hT : 0 ≤ trB) (hBδ : 0 ≤ Bδ)
    (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε J z cache barX)
    (hθ : 0 < θ) (hL2 : 0 < L2) :
    (μ.prod (klArrayLaw (ι := ι) J Jc))
      {p | approxKLForward prior s h (z p.1) (cache p.1) ≤ c1 ∧
        crit < approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc (z p.1) (cache p.1) p.2} ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) +
        klScoreFailure (μ Set.univ) J Jc (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε θ L2 := by
  have hvp : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hvp2 : Real.exp (3 * h) ≤ 2 :=
    (Posterior.exp_le_of_le_forwardMomentsTauStar hκ h3).trans (by have := min_le_right (κ / 2) 1; linarith)
  have hE1 := klExactMedianBad_measure_le prior μ s (Real.exp (3 * h)) ah c0 C0 rate D L δ J Jc z cache
    hvp hvp2 hah hc0 hD hrate hK0' hL hLD hm hprec hδ hB hmeas
  have hE2 := klStatisticError_probability_le μ prior field s (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε J Jc
    hJc hvp hah hLr hcr hCd hT hBδ z cache barX hz hc hb hyp θ L2 hθ hL2
  have hae : ∀ᵐ p ∂(μ.prod (klArrayLaw (ι := ι) J Jc)),
      KLStartHyp prior s κ K0 d1 (z p.1) (cache p.1) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := klArrayLaw (ι := ι) J Jc)).ae hcert
  refine (measure_mono_ae (hae.mono fun p hp hbad => ?_)).trans
    ((measure_union_le _ _).trans (add_le_add hE1 hE2))
  by_contra hnot
  simp only [Set.mem_union, not_or, klExactMedianBad, Set.mem_ofPred_eq, not_lt] at hnot
  exact absurd (approxKL_complete_of_close prior field hκ hK0 hp.1 hp.2 hh0 h3 hJ hnot.1 hnot.2 hbad.1
    hmargin) (not_le.mpr hbad.2)

/-- **Exact-score soundness** (`field = Channel.posteriorMean prior`, no score error): outside `E1` only. -/
theorem klExactSound_probability_le (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure H) [IsFiniteMeasure μ]
    (s h κ K0 d1 ah crit δ : ℝ) (c0 C0 rate D L : ℝ) (J Jc : ℕ) (z cache : H → E)
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ)
    (hJ : 1 ≤ J) (hah : 0 < ah) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0' : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D) (hδ : 0 < δ)
    (hcert : ∀ᵐ x ∂μ, KLStartHyp prior s κ K0 d1 (z x) (cache x))
    (hm : ∀ᵐ x ∂μ, ∀ j : Fin (J + 2),
      mixedTimeMomentConditions prior s (z x) (cache x) (approxKLScale (Real.exp (3 * h)) J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision (Real.exp (3 * h)) ah J j * 2 ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (hB : 8 * (approxKLReplicaBudget (Real.exp (3 * h)) ah J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (hmeas : MeasurableSet (klExactMedianBad prior s (Real.exp (3 * h)) ah δ J Jc z cache)) :
    (μ.prod (klArrayLaw (ι := ι) J Jc))
      {p | approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc (z p.1) (cache p.1) p.2 ≤ crit ∧
        crit + δ + klDyadicLower κ K0 d1 h < approxKLForward prior s h (z p.1) (cache p.1)} ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) := by
  have hvp : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hvp2 : Real.exp (3 * h) ≤ 2 :=
    (Posterior.exp_le_of_le_forwardMomentsTauStar hκ h3).trans (by have := min_le_right (κ / 2) 1; linarith)
  have hE1 := klExactMedianBad_measure_le prior μ s (Real.exp (3 * h)) ah c0 C0 rate D L δ J Jc z cache
    hvp hvp2 hah hc0 hD hrate hK0' hL hLD hm hprec hδ hB hmeas
  have hae : ∀ᵐ p ∂(μ.prod (klArrayLaw (ι := ι) J Jc)),
      KLStartHyp prior s κ K0 d1 (z p.1) (cache p.1) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := klArrayLaw (ι := ι) J Jc)).ae hcert
  refine (measure_mono_ae (hae.mono fun p hp hbad => ?_)).trans hE1
  by_contra hnot
  simp only [klExactMedianBad, Set.mem_ofPred_eq, not_lt] at hnot
  have := approxKL_sound_of_close prior (Channel.posteriorMean prior) (η := 0) hκ hK0 hp.1 hp.2 hh0 h3 hJ hnot
    (by simp [approxKLFieldStatistic, approxKLExactStatistic]) hbad.1
  linarith [hbad.2]

/-! ### The manuscript's constants -/

/-- **`lem:forward-kl-test`, soundness at tolerance `ℓ = 𝔏₂⁻¹`, deterministic form.**
Critical value `κ_t ℓ`, `κ_t ≤ 1`; closeness `δ = η = ϑℓ`, `e_low ≤ ϑℓ`, `ϑ ≤ 1/24`:
acceptance gives forward KL at most `2ℓ`. -/
theorem approxKL_sound_constants (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) {s h κ K0 d1 ah κt ℓ ϑ : ℝ} {z cache : E} {J Jc : ℕ}
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ) (hJ : 1 ≤ J) {G : Fin Jc → Fin (J + 2) → E}
    (hℓ : 0 < ℓ) (hϑ : ϑ ≤ 1 / 24) (hκt1 : κt ≤ 1)
    (hlow : klDyadicLower κ K0 d1 h ≤ ϑ * ℓ)
    (hex : |approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLTarget prior s (Real.exp (3 * h)) J z cache| ≤ ϑ * ℓ)
    (hsc : |approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G| ≤ ϑ * ℓ)
    (hacc : approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G ≤ κt * ℓ) :
    approxKLForward prior s h z cache ≤ 2 * ℓ := by
  have hϑℓ : ϑ * ℓ ≤ ℓ / 24 := by nlinarith
  have := approxKL_sound_of_close prior field hκ hK0 hm hcache hh0 h3 hJ hex hsc hacc
  nlinarith

/-- **`lem:forward-kl-test`, completeness at tolerance `ℓ`, deterministic form.**
`7/8 ≤ κ_t`, `δ = η = ϑℓ`, `e_up ≤ ϑℓ`, `ϑ ≤ 1/24`: forward KL at most `ℓ/4` forces acceptance. -/
theorem approxKL_complete_constants (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) {s h κ K0 d1 ah κt ℓ ϑ : ℝ} {z cache : E} {J Jc : ℕ}
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ) (hJ : 1 ≤ J) {G : Fin Jc → Fin (J + 2) → E}
    (hℓ : 0 < ℓ) (hϑ : ϑ ≤ 1 / 24) (hκt : 7 / 8 ≤ κt)
    (hup : klDyadicUpper κ K0 d1 h J ≤ ϑ * ℓ)
    (hex : |approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLTarget prior s (Real.exp (3 * h)) J z cache| ≤ ϑ * ℓ)
    (hsc : |approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G| ≤ ϑ * ℓ)
    (hKL : approxKLForward prior s h z cache ≤ ℓ / 4) :
    approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G ≤ κt * ℓ := by
  have hϑℓ : ϑ * ℓ ≤ ℓ / 24 := by nlinarith
  refine approxKL_complete_of_close prior field hκ hK0 hm hcache hh0 h3 hJ hex hsc hKL ?_
  nlinarith

/-- **Soundness at tolerance `ℓ` (probabilistic, manuscript constants).** Critical value `κ_t ℓ`, `κ_t ≤ 1`,
`δ = ϑℓ`, score threshold `ϑℓ` (`θ = ϑ`, `L₂ = ℓ⁻¹`), `e_low ≤ ϑℓ`, `ϑ ≤ 1/24`: acceptance with forward KL
above `2ℓ` has probability at most `μ(univ)exp(-9J_cov/32) + klScoreFailure`. -/
theorem klSound_probability_le_constants (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure H) [IsFiniteMeasure μ] (field : ℝ → E → E)
    (s h κ K0 d1 ah κt ℓ ϑ : ℝ) (c0 C0 rate D L : ℝ) (Lr cr Cd trB Bδ ε : ℝ) (J Jc : ℕ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E)
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ)
    (hJ : 1 ≤ J) (hJc : 0 < Jc) (hah : 0 < ah) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0' : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hℓ : 0 < ℓ) (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ 1 / 24) (hκt1 : κt ≤ 1)
    (hlow : klDyadicLower κ K0 d1 h ≤ ϑ * ℓ)
    (hcert : ∀ᵐ x ∂μ, KLStartHyp prior s κ K0 d1 (z x) (cache x))
    (hm : ∀ᵐ x ∂μ, ∀ j : Fin (J + 2),
      mixedTimeMomentConditions prior s (z x) (cache x) (approxKLScale (Real.exp (3 * h)) J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision (Real.exp (3 * h)) ah J j * 2 ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (hB : 8 * (approxKLReplicaBudget (Real.exp (3 * h)) ah J c0 C0 rate D 2 L) ^ 2 ≤ (ϑ * ℓ) ^ 2)
    (hmeas : MeasurableSet (klExactMedianBad prior s (Real.exp (3 * h)) ah (ϑ * ℓ) J Jc z cache))
    (hLr : 0 < Lr) (hcr : 0 < cr) (hCd : 0 ≤ Cd) (hT : 0 ≤ trB) (hBδ : 0 ≤ Bδ)
    (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε J z cache barX) :
    (μ.prod (klArrayLaw (ι := ι) J Jc))
      {p | approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc (z p.1) (cache p.1) p.2 ≤ κt * ℓ ∧
        2 * ℓ < approxKLForward prior s h (z p.1) (cache p.1)} ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) +
        klScoreFailure (μ Set.univ) J Jc (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε ϑ ℓ⁻¹ := by
  have hL2 : 0 < ℓ⁻¹ := inv_pos.mpr hℓ
  have hdiv : ϑ / ℓ⁻¹ = ϑ * ℓ := div_inv_eq_mul ϑ ℓ
  have hmain := klSound_probability_le prior μ field s h κ K0 d1 ah (κt * ℓ) (ϑ * ℓ) c0 C0 rate D L Lr cr Cd trB
    Bδ ε ϑ ℓ⁻¹ J Jc z cache barX hκ hK0 hh0 h3 hJ hJc hah hc0 hD hrate hK0' hL hLD (mul_pos hϑ0 hℓ) hcert hm
    hprec hB hmeas hLr hcr hCd hT hBδ hz hc hb hyp hϑ0 hL2
  refine (measure_mono ?_).trans hmain
  intro p hp
  refine ⟨hp.1, ?_⟩
  rw [hdiv]
  have : κt * ℓ + (ϑ * ℓ + ϑ * ℓ) + klDyadicLower κ K0 d1 h ≤ 2 * ℓ := by nlinarith
  exact lt_of_le_of_lt this hp.2

/-- **Completeness at tolerance `ℓ` (probabilistic, manuscript constants).** `7/8 ≤ κ_t`, `e_up ≤ ϑℓ`, `ϑ ≤ 1/24`:
forward KL at most `ℓ/4` and rejection has probability at most `μ(univ)exp(-9J_cov/32) + klScoreFailure`. -/
theorem klComplete_probability_le_constants (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure H) [IsFiniteMeasure μ] (field : ℝ → E → E)
    (s h κ K0 d1 ah κt ℓ ϑ : ℝ) (c0 C0 rate D L : ℝ) (Lr cr Cd trB Bδ ε : ℝ) (J Jc : ℕ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E)
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ)
    (hJ : 1 ≤ J) (hJc : 0 < Jc) (hah : 0 < ah) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0' : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hℓ : 0 < ℓ) (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ 1 / 24) (hκt : 7 / 8 ≤ κt)
    (hup : klDyadicUpper κ K0 d1 h J ≤ ϑ * ℓ)
    (hcert : ∀ᵐ x ∂μ, KLStartHyp prior s κ K0 d1 (z x) (cache x))
    (hm : ∀ᵐ x ∂μ, ∀ j : Fin (J + 2),
      mixedTimeMomentConditions prior s (z x) (cache x) (approxKLScale (Real.exp (3 * h)) J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision (Real.exp (3 * h)) ah J j * 2 ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (hB : 8 * (approxKLReplicaBudget (Real.exp (3 * h)) ah J c0 C0 rate D 2 L) ^ 2 ≤ (ϑ * ℓ) ^ 2)
    (hmeas : MeasurableSet (klExactMedianBad prior s (Real.exp (3 * h)) ah (ϑ * ℓ) J Jc z cache))
    (hLr : 0 < Lr) (hcr : 0 < cr) (hCd : 0 ≤ Cd) (hT : 0 ≤ trB) (hBδ : 0 ≤ Bδ)
    (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε J z cache barX) :
    (μ.prod (klArrayLaw (ι := ι) J Jc))
      {p | approxKLForward prior s h (z p.1) (cache p.1) ≤ ℓ / 4 ∧
        κt * ℓ < approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc (z p.1) (cache p.1) p.2} ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) +
        klScoreFailure (μ Set.univ) J Jc (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε ϑ ℓ⁻¹ := by
  have hL2 : 0 < ℓ⁻¹ := inv_pos.mpr hℓ
  have hdiv : ϑ / ℓ⁻¹ = ϑ * ℓ := div_inv_eq_mul ϑ ℓ
  exact klComplete_probability_le prior μ field s h κ K0 d1 ah (κt * ℓ) (ϑ * ℓ) (ℓ / 4) c0 C0 rate D L Lr cr Cd
    trB Bδ ε ϑ ℓ⁻¹ J Jc z cache barX hκ hK0 hh0 h3 hJ hJc hah hc0 hD hrate hK0' hL hLD (mul_pos hϑ0 hℓ)
    (by rw [hdiv]; nlinarith) hcert hm hprec hB hmeas hLr hcr hCd hT hBδ hz hc hb hyp hϑ0 hL2

/-! ### Soundness with the node moment conditions only on accepted histories -/

/-- `E1` restricted to the histories `Hgood` at which the node moment conditions hold. -/
def klExactMedianBadGood (prior : Measure E) [IsProbabilityMeasure prior] (s vp ah δ : ℝ) (J Jc : ℕ)
    (z cache : H → E) (Hgood : Set H) : Set (H × (Fin Jc → Fin (J + 2) → E)) :=
  klExactMedianBad prior s vp ah δ J Jc z cache ∩ {p | p.1 ∈ Hgood}

/-- `E1` on the good histories has probability at most `μ(univ) exp(-9J_cov/32)`; on a history outside `Hgood`
the fibre is empty. -/
theorem klExactMedianBadGood_measure_le (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure H) [IsFiniteMeasure μ] (s vp ah c0 C0 rate D L δ : ℝ) (J Jc : ℕ) (z cache : H → E)
    (Hgood : Set H)
    (hvp : 1 ≤ vp) (hvp2 : vp ≤ 2) (hah : 0 < ah) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hgood : ∀ x ∈ Hgood, ∀ j : Fin (J + 2),
      mixedTimeMomentConditions prior s (z x) (cache x) (approxKLScale vp J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision vp ah J j * 2 ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (hδ : 0 < δ) (hB : 8 * (approxKLReplicaBudget vp ah J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (hmeas : MeasurableSet (klExactMedianBadGood prior s vp ah δ J Jc z cache Hgood)) :
    (μ.prod (klArrayLaw (ι := ι) J Jc)) (klExactMedianBadGood prior s vp ah δ J Jc z cache Hgood) ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) := by
  rw [Measure.prod_apply hmeas]
  calc ∫⁻ x, klArrayLaw (ι := ι) J Jc
        (Prod.mk x ⁻¹' klExactMedianBadGood prior s vp ah δ J Jc z cache Hgood) ∂μ
      ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Hgood
        · refine (measure_mono ?_).trans (approxKLExactStatistic_close_except prior s vp ah c0 C0 rate D L δ J Jc
            (z x) (cache x) hvp hvp2 hah hc0 hD hrate hK0 hL hLD (hgood x hx) hprec hδ hB)
          intro G hG
          exact hG.1
        · have : Prod.mk x ⁻¹' klExactMedianBadGood prior s vp ah δ J Jc z cache Hgood = ∅ := by
            ext G
            simp [klExactMedianBadGood, hx]
          rw [this]
          simp
    _ = μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) := by
        rw [lintegral_const, mul_comm]

/-- **Soundness, with the moment conditions of the nodes only on the histories `Hgood`.**  `Acc` is the event that the
second moment tests at the nodes accepted.  The exceptional events are `E1` on good histories, `E2`, and the
false moment acceptance `Acc ∩ {history ∉ Hgood}` (its probability is the second moment tests' soundness statement,
not bounded here). -/
theorem klSound_probability_le_acc (prior : Measure E) [IsProbabilityMeasure prior]
    (μ : Measure H) [IsFiniteMeasure μ] (field : ℝ → E → E)
    (s h κ K0 d1 ah crit δ : ℝ) (c0 C0 rate D L : ℝ) (Lr cr Cd trB Bδ ε θ L2 : ℝ) (J Jc : ℕ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E) (Hgood : Set H) (Acc : Set (H × (Fin Jc → Fin (J + 2) → E)))
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ)
    (hJ : 1 ≤ J) (hJc : 0 < Jc) (hah : 0 < ah) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate)
    (hK0' : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D) (hδ : 0 < δ)
    (hcert : ∀ᵐ x ∂μ, KLStartHyp prior s κ K0 d1 (z x) (cache x))
    (hgood : ∀ x ∈ Hgood, ∀ j : Fin (J + 2),
      mixedTimeMomentConditions prior s (z x) (cache x) (approxKLScale (Real.exp (3 * h)) J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision (Real.exp (3 * h)) ah J j * 2 ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (hB : 8 * (approxKLReplicaBudget (Real.exp (3 * h)) ah J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (hmeas : MeasurableSet (klExactMedianBadGood prior s (Real.exp (3 * h)) ah δ J Jc z cache Hgood))
    (hLr : 0 < Lr) (hcr : 0 < cr) (hCd : 0 ≤ Cd) (hT : 0 ≤ trB) (hBδ : 0 ≤ Bδ)
    (hz : Measurable z) (hc : Measurable cache) (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε J z cache barX)
    (hθ : 0 < θ) (hL2 : 0 < L2) :
    (μ.prod (klArrayLaw (ι := ι) J Jc))
      {p | p ∈ Acc ∧
        approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc (z p.1) (cache p.1) p.2 ≤ crit ∧
        crit + (δ + θ / L2) + klDyadicLower κ K0 d1 h < approxKLForward prior s h (z p.1) (cache p.1)} ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) +
        klScoreFailure (μ Set.univ) J Jc (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε θ L2 +
        (μ.prod (klArrayLaw (ι := ι) J Jc)) (Acc ∩ {p | p.1 ∉ Hgood}) := by
  have hvp : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hvp2 : Real.exp (3 * h) ≤ 2 :=
    (Posterior.exp_le_of_le_forwardMomentsTauStar hκ h3).trans (by have := min_le_right (κ / 2) 1; linarith)
  have hE1 := klExactMedianBadGood_measure_le prior μ s (Real.exp (3 * h)) ah c0 C0 rate D L δ J Jc z cache
    Hgood hvp hvp2 hah hc0 hD hrate hK0' hL hLD hgood hprec hδ hB hmeas
  have hE2 := klStatisticError_probability_le μ prior field s (Real.exp (3 * h)) ah Lr cr Cd trB Bδ ε J Jc
    hJc hvp hah hLr hcr hCd hT hBδ z cache barX hz hc hb hyp θ L2 hθ hL2
  have hae : ∀ᵐ p ∂(μ.prod (klArrayLaw (ι := ι) J Jc)),
      KLStartHyp prior s κ K0 d1 (z p.1) (cache p.1) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := klArrayLaw (ι := ι) J Jc)).ae hcert
  refine (measure_mono_ae (hae.mono fun p hp hbad => ?_)).trans
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hE1 hE2)) le_rfl))
  by_cases hgp : p.1 ∈ Hgood
  · left
    by_contra hnot
    have h1 : ¬ δ < |approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc (z p.1) (cache p.1) p.2 -
        approxKLTarget prior s (Real.exp (3 * h)) J (z p.1) (cache p.1)| := fun hh =>
      hnot (Or.inl ⟨hh, hgp⟩)
    have h2 : ¬ θ / L2 < |approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc (z p.1) (cache p.1) p.2 -
        approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc (z p.1) (cache p.1) p.2| := fun hh =>
      hnot (Or.inr hh)
    exact absurd (approxKL_sound_of_close prior field hκ hK0 hp.1 hp.2 hh0 h3 hJ (not_lt.mp h1) (not_lt.mp h2)
      hbad.2.1) (not_le.mpr hbad.2.2)
  · right
    exact ⟨hbad.1, hgp⟩

end SqrtDiffusion.Tests
