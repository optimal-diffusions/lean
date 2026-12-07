import SqrtDiffusion.Algorithm.V3CorrectorExactClaimA

/-!
# `corrector_claimA_exact`: Claim A against the exact reverse diffusion

See `V3CorrectorExactClaimA` for the pieces.  Hypotheses: the fixed-time `L^q(γ_d)` bounds of the remaining
drift (`hLp`, the output of `prop:remaining-drift`), the second moment of the prior (`hD`, `hmom`, the
hypothesis of the construction of the reverse diffusion), `η ≠ 1`, and a bound `AM` of the guiding mean on
`[0, h]` (automatic for fixed data, `exists_norm_retardedMean_le`).
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram Filter
open scoped Topology ENNReal
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin

universe v
variable {d : ℕ} {H : Type v} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hRpos : 0 < R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]

theorem squaredHellinger_congr {α : Type*} [MeasurableSpace α] {P P' Q Q' : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (hP : P = P') (hQ : Q = Q') : SqrtDiffusion.squaredHellinger P Q = SqrtDiffusion.squaredHellinger P' Q' := by
  subst hP; subst hQ; rfl

include hz hm hp hscore hRpos heta hh hD hmom in
/-- **Claim A (`prop:corrector`, `eq:local-error`, squared Hellinger form) against the exact reverse diffusion.**
The squared Hellinger distance between the exact transition law `exactEndpointLaw` of the reverse diffusion with
strength `η` from `(s, z)` (labels retained) and the law of the corrector's output (the literal law of the typed
one-coin subdivision sampler, returned to the physical coordinates by `retardedReturn`) is at most
`3 [δ₁ + (1/4η)(E_exact F + (2R)² clock(h) √δ₁) + 2ε]`, with `δ₁ = (1/4η) clock(h) √(exp(..)) R² 2^{-q}` and
`F` the physical score error integral `physicalScoreError` along the exact diffusion. -/
theorem corrector_claimA_exact (_heta1 : eta ≠ 1) (hhpos : 0 < h) {q : ℝ} (hq : 4 ≤ q)
    (hLp : ∀ᵐ ℓ ∂μ, ∀ τ ∈ Ioc 0 h,
      eLpNorm (fun g => retardedRemainingDrift hJ s h eta prior (z ℓ) (m ℓ) (stored ℓ)
        (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g))
        (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal (R / 4))
    (AM : ℝ) (hAM : ∀ ℓ, ∀ τ ∈ Icc 0 h,
      ‖correctorGuidingMean hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + τ)‖ ≤ AM)
    (C ε : ℝ) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1 / 4) :
    let T := correctorClock eta h
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let M := truncationDepth C p
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
      unfold subdivisionSeedLaw; infer_instance
    let S' := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      (v.1, retardedReturn hJ s h eta (z v.1) (m v.1) (stored v.1)
        (run score (correctorSubdivisionOracle d M k hJ s h eta R
          (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1))
    SqrtDiffusion.squaredHellinger
        (exactEndpointLaw s h eta z prior hD hmom heta hh (le_add_of_nonneg_right hh) μ) S' ≤
      3 * (1 / (4 * eta) * (correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
            correctorClock eta h)) * (R ^ 2 * (2 ^ q)⁻¹))) +
        1 / (4 * eta) * (∫ p, physicalScoreError hJ s h eta R z m stored hh (exactVarianceScore prior) score
              p.1 p.2 ∂(exactPhysicalLaw s h eta z prior hD hmom heta hh (le_add_of_nonneg_right hh) μ) +
          (2 * R) ^ 2 * correctorClock eta h * Real.sqrt (1 / (4 * eta) *
            (correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
              correctorClock eta h)) * (R ^ 2 * (2 ^ q)⁻¹))))) + 2 * ε) := by
  intro T p k M hseed S'
  have hab : s ≤ s + h := le_add_of_nonneg_right hh
  have hT : 0 < T := correctorClock_pos heta hhpos
  have hlim := tendsto_tv_exactBaselineLaw hJ s h eta R z m stored prior hD hmom heta hh hRpos.le hz hm hp
    (measurable_exactVarianceScore prior) hab AM hAM μ
  have hmain := corrector_claimA' hJ s h eta R z m stored prior score heta hh hRpos hz hm hp
    hscore μ hq hLp C T ε hC hT le_rfl hε hεhi
    (exactBaselineLaw hJ s h eta z m stored prior hD hmom heta hh hab μ) hlim
  obtain ⟨hSprob, hmain⟩ := hmain
  -- notation for the objects
  set P₀ := exactBaselineLaw hJ s h eta z m stored prior hD hmom heta hh hab μ with hP₀
  set Pphys := exactPhysicalLaw s h eta z prior hD hmom heta hh hab μ with hPphys
  set Pend := exactEndpointLaw s h eta z prior hD hmom heta hh hab μ with hPend
  set e := fun v : H × VectorPath 0 (correctorClock eta h) (Fin d) =>
    ((v.1, T), Real.sqrt (2 * eta) • v.2 ⟨T, hT.le, le_rfl⟩) with he
  let G : H → EuclideanSpace ℝ (Fin d) := fun ℓ =>
    correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + h)
  have hG : Measurable G := measurable_correctorGuide hJ s h eta hz hm hp measurable_const
  have hc : Real.exp (-eta * h) ≠ 0 := (Real.exp_pos _).ne'
  let Ξ := affineReturnEquiv G hG (Real.exp (-eta * h)) hc
  have hΞ := Ξ.measurableEmbedding
  have hΦT := measurableEmbedding_constPair (H := H) (E := EuclideanSpace ℝ (Fin d)) T
  -- the sampler output
  have hSmeas := measurable_typedSubdivisionOutput hJ s h eta R z m stored score hz hm hp hscore M k T
  set S := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1, T), (run score (correctorSubdivisionOracle d M k hJ s h eta R
        (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1)) with hS
  have hout : Measurable (fun v : H × (Fin k → Seed d M) => (run score (correctorSubdivisionOracle d M k hJ s h eta R
        (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1) := measurable_snd.comp hSmeas
  have hf2 : Measurable (fun v : H × (Fin k → Seed d M) =>
      (v.1, retardedReturn hJ s h eta (z v.1) (m v.1) (stored v.1)
        (run score (correctorSubdivisionOracle d M k hJ s h eta R
          (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1)) :=
    measurable_fst.prodMk ((hG.comp measurable_fst).add (hout.const_smul (Real.exp (-eta * h))))
  have hΦTm : Measurable (fun q : H × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2)) := hΦT.measurable
  have hS'eq : S.map Ξ = S'.map (fun q : H × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2)) := by
    have hS'def : S' = (μ.prod (subdivisionSeedLaw d M k)).map (fun v : H × (Fin k → Seed d M) =>
      (v.1, retardedReturn hJ s h eta (z v.1) (m v.1) (stored v.1)
        (run score (correctorSubdivisionOracle d M k hJ s h eta R
          (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1)) := rfl
    rw [hS, hS'def, Measure.map_map Ξ.measurable hSmeas, Measure.map_map hΦTm hf2]
    rfl
  have hE2 : (P₀.map e).map Ξ = Pend.map (fun q : H × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2)) := by
    have hΘ := measurable_physicalToBaseline hJ s h eta z m stored heta hh hz hm hp
    have hΦm := measurable_exactPhysicalCoordinates s h eta z prior hD hmom heta hz hab
    have he_m : Measurable e :=
      (measurable_fst.prodMk measurable_const).prodMk
        (((ContinuousMap.measurable_eval (⟨T, hT.le, le_rfl⟩ : Icc (0 : ℝ) (correctorClock eta h))).comp
          measurable_snd).const_smul (Real.sqrt (2 * eta)))
    have hEnd : Measurable (fun p : H × VectorPath 0 h (Fin d) =>
        (p.1, exactPhysicalPath s h eta prior hD hmom heta hab (z p.1) p.2 ⟨h, hh, le_rfl⟩)) :=
      measurable_fst.prodMk (((ContinuousMap.measurable_eval (⟨h, hh, le_rfl⟩ : Icc (0 : ℝ) h)).comp
        (measurable_exactPhysicalPath_comp s h eta prior hD hmom heta hab (hz.comp measurable_fst)
          measurable_snd)))
    rw [hP₀, exactBaselineLaw, exactPhysicalLaw, Measure.map_map hΘ hΦm,
      Measure.map_map he_m (hΘ.comp hΦm), Measure.map_map Ξ.measurable (he_m.comp (hΘ.comp hΦm)),
      hPend, exactEndpointLaw, Measure.map_map hΦTm hEnd]
    congr 1
    funext q
    refine Prod.ext rfl ?_
    exact retardedReturn_baseline_endpoint hJ s h eta z m stored heta hh q.1
      (exactPhysicalPath s h eta prior hD hmom heta hab (z q.1) q.2)
  have hF : ∫ ω, scoreErrorIntegral hJ s h eta R z m stored (exactVarianceScore prior) score ω ∂P₀ =
      ∫ p, physicalScoreError hJ s h eta R z m stored hh (exactVarianceScore prior) score p.1 p.2 ∂Pphys := by
    have hΘ := measurable_physicalToBaseline hJ s h eta z m stored heta hh hz hm hp
    have hFm := measurable_scoreErrorIntegral hJ s h eta R z m stored (exactVarianceScore prior) score heta hh hz hm hp
      (measurable_exactVarianceScore prior) hscore
    rw [hP₀, exactBaselineLaw, integral_map hΘ.aemeasurable hFm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    have h1 := scoreErrorIntegral_eq_physical hJ s h eta R z m stored heta hh hRpos.le (exactVarianceScore prior) score
      (physicalToBaseline hJ s h eta z m stored heta hh q)
    have h2 := physicalCoordinates_physicalToBaseline hJ s h eta z m stored heta hh q
    have h3 : physicalStatePath hJ s h eta z m stored heta hh (physicalToBaseline hJ s h eta z m stored heta hh q) =
        q.2 := congrArg Prod.snd h2
    simp only [h1, h3]
    rfl
  have hH : SqrtDiffusion.squaredHellinger (P₀.map e) S = SqrtDiffusion.squaredHellinger Pend S' := by
    calc SqrtDiffusion.squaredHellinger (P₀.map e) S
        = SqrtDiffusion.squaredHellinger ((P₀.map e).map Ξ) (S.map Ξ) :=
          (SqrtDiffusion.squaredHellinger_map _ _ hΞ).symm
      _ = SqrtDiffusion.squaredHellinger (Pend.map (fun q : H × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2)))
            (S'.map (fun q : H × EuclideanSpace ℝ (Fin d) => ((q.1, T), q.2))) :=
          squaredHellinger_congr hE2 hS'eq
      _ = SqrtDiffusion.squaredHellinger Pend S' := SqrtDiffusion.squaredHellinger_map _ _ hΦT
  rw [hH, hF] at hmain
  exact hmain

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
