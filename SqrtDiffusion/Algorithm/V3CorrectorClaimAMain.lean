import SqrtDiffusion.Algorithm.V3CorrectorClippingHarmless
import SqrtDiffusion.Algorithm.V3CorrectorClaimA
import SqrtDiffusion.Algorithm.V3CorrectorTwoRadius

/-!
# Claim A (`prop:corrector`) for the v3 corrector: assembly modulo `lem:drift-comparison`

`corrector_claimA` proves the conditional error bound `eq:local-error` of `prop:corrector` (in the squared
Hellinger form, endpoint laws) from its three facts, for the retarded v3 corrector of
`Algorithm.Execution.CorrectorV3`:

1. `prop:remaining-drift` (proved, `retardedRemainingDrift_lp_bound_doc`), entering through the hypothesis
   `hLp` (the fixed-time `L^q(γ_d)` bounds `‖V‖ ≤ R/4`, one per label and time) and the moment lemma
   `remainingDriftZero_moment_le`;
2. `lem:drift-comparison`: for the two bounded clipped tilts (score error) it is a theorem
   (`corrector_two_score_kl`); for the exact (unbounded) drift against the clipped exact diffusion it is the
   hypothesis `hdc` below, which is the instance
   `KL(P*_clip ‖ P*) ≤ (1/4η) E_{P*_clip} ∫ |D_unc - D*|² dσ`;
3. `thm:bounded-drift`, the sampler bound `TV(P_clip, K) ≤ ε`
   (`sourceGridEndpoint_typedSubdivision_bound`).

The clipping step ("clipping is harmless", Markov and Cauchy–Schwarz with the exponential martingale) and the
Hellinger assembly are proved here.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram
open scoped ENNReal
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin

variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hRpos : 0 < R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]

/-- The corrector tilt is a probability measure (registered for the total variation statements). -/
instance instIsProbabilityMeasureAuxiliaryTilt {R : ℝ} {hR : 0 ≤ R} {score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hscore : Measurable (Function.uncurry score)} :
    IsProbabilityMeasure (auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ) :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ

include hscore in
/-- **The conditional error of the corrector (`prop:corrector`, `eq:local-error` in squared Hellinger form),
modulo the drift comparison `hdc`.**  See the module documentation. -/
theorem corrector_claimA {q : ℝ} (hq : 4 ≤ q)
    (hLp : ∀ᵐ ℓ ∂μ, ∀ τ ∈ Ioc 0 h,
      eLpNorm (fun g => retardedRemainingDrift hJ s h eta prior (z ℓ) (m ℓ) (stored ℓ)
        (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g))
        (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal (R / 4))
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T) (hTB : T ≤ correctorClock eta h) (hε : 0 < ε)
    (hεhi : ε < 1 / 4)
    (P₀ : Measure (H × VectorPath 0 (correctorClock eta h) (Fin d))) [IsProbabilityMeasure P₀]
    (hdc : klDiv (auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hRpos.le hz hm hp
        (measurable_exactVarianceScore prior) μ) P₀ ≤
      ENNReal.ofReal (1 / (4 * eta)) * ∫⁻ ω, clippingEnergy hJ s h eta R z m stored prior ω
        ∂(auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hRpos.le hz hm hp
          (measurable_exactVarianceScore prior) μ)) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let M := truncationDepth C p
    let e := fun v : H × VectorPath 0 (correctorClock eta h) (Fin d) =>
      ((v.1, T), Real.sqrt (2 * eta) • v.2 ⟨T, hT.le, hTB⟩)
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
      unfold subdivisionSeedLaw; infer_instance
    let S := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1, T), (run score (correctorSubdivisionOracle d M k hJ s h eta R
        (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1))
    ∃ _ : IsProbabilityMeasure S,
      SqrtDiffusion.squaredHellinger (P₀.map e) S ≤
        3 * (1 / (4 * eta) * (correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
            correctorClock eta h)) * (R ^ 2 * (2 ^ q)⁻¹))) +
          1 / (4 * eta) * (∫ ω, scoreErrorIntegral hJ s h eta R z m stored (exactVarianceScore prior) score ω ∂P₀ +
            (2 * R) ^ 2 * correctorClock eta h * Real.sqrt (1 / (4 * eta) *
              (correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
                correctorClock eta h)) * (R ^ 2 * (2 ^ q)⁻¹))))) + 2 * ε) := by
  intro p k M e hseed
  have hmom := remainingDriftZero_moment_le hJ s h eta z m stored prior heta hh hz hm hp μ
    (r := q) (Rb := R / 4) (by linarith) (by positivity) hLp
  have hharm := clipping_energy_lintegral_le hJ s h eta R z m stored prior heta hh hz hm hp μ hRpos hq
    (by simpa using hmom)
  set X : ℝ := correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
    correctorClock eta h)) * (R ^ 2 * (2 ^ q)⁻¹)) with hX
  have hX0 : 0 ≤ X := by
    have := correctorClock_nonneg heta hh
    positivity
  have hcl : klDiv (auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hRpos.le hz hm hp
      (measurable_exactVarianceScore prior) μ) P₀ ≤ ENNReal.ofReal (1 / (4 * eta) * X) := by
    refine hdc.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
  exact corrector_claimA_of_clipping hJ s h eta R z m stored (exactVarianceScore prior) score heta hh
    hRpos.le hz hm hp (measurable_exactVarianceScore prior) hscore μ C T ε hC hT hTB hε hεhi P₀
    (1 / (4 * eta) * X) (by positivity) hcl

include heta hh hRpos hz hm hp hscore in
/-- **The conditional error of the corrector (`prop:corrector`, `eq:local-error` in squared Hellinger form),
modulo the total variation convergence of the clipped diffusions to the exact reverse diffusion.**

Compared with `corrector_claimA`, the unbounded drift comparison `hdc` is replaced by its consequence
actually used, and which is derived here: the exact clipped diffusions `Q*_{R+n}` (clipping radius `R + n`)
satisfy `KL(Q*_R ‖ Q*_{R+n}) ≤ (1/4η) E_{Q*_R} ∫ |D_unc - D*_R|² ≤ δ₁` for every `n`
(`clipRadius_klDiv_le` and the clipping energy estimate), so that `H²(Q*_R, P₀) ≤ δ₁` as soon as
`TV(Q*_{R+n}, P₀) → 0` (`hlim`: the exact reverse diffusion with law `P₀` is the total variation limit of the
clipped diffusions, i.e. non-explosion and localization). -/
theorem corrector_claimA' {q : ℝ} (hq : 4 ≤ q)
    (hLp : ∀ᵐ ℓ ∂μ, ∀ τ ∈ Ioc 0 h,
      eLpNorm (fun g => retardedRemainingDrift hJ s h eta prior (z ℓ) (m ℓ) (stored ℓ)
        (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g))
        (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal (R / 4))
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T) (hTB : T ≤ correctorClock eta h) (hε : 0 < ε)
    (hεhi : ε < 1 / 4)
    (P₀ : Measure (H × VectorPath 0 (correctorClock eta h) (Fin d))) [IsProbabilityMeasure P₀]
    (hlim : Filter.Tendsto (fun n : ℕ => totalVariationDistance
      (auxiliaryTilt hJ s h eta (R + n) z m stored (exactVarianceScore prior) heta hh
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hz hm hp
        (measurable_exactVarianceScore prior) μ) P₀) Filter.atTop (nhds 0)) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let M := truncationDepth C p
    let e := fun v : H × VectorPath 0 (correctorClock eta h) (Fin d) =>
      ((v.1, T), Real.sqrt (2 * eta) • v.2 ⟨T, hT.le, hTB⟩)
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
      unfold subdivisionSeedLaw; infer_instance
    let S := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1, T), (run score (correctorSubdivisionOracle d M k hJ s h eta R
        (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1))
    ∃ _ : IsProbabilityMeasure S,
      SqrtDiffusion.squaredHellinger (P₀.map e) S ≤
        3 * (1 / (4 * eta) * (correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
            correctorClock eta h)) * (R ^ 2 * (2 ^ q)⁻¹))) +
          1 / (4 * eta) * (∫ ω, scoreErrorIntegral hJ s h eta R z m stored (exactVarianceScore prior) score ω ∂P₀ +
            (2 * R) ^ 2 * correctorClock eta h * Real.sqrt (1 / (4 * eta) *
              (correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
                correctorClock eta h)) * (R ^ 2 * (2 ^ q)⁻¹))))) + 2 * ε) := by
  intro p k M e hseed
  have hmom := remainingDriftZero_moment_le hJ s h eta z m stored prior heta hh hz hm hp μ
    (r := q) (Rb := R / 4) (by linarith) (by positivity) hLp
  have hharm := clipping_energy_lintegral_le hJ s h eta R z m stored prior heta hh hz hm hp μ hRpos hq
    (by simpa using hmom)
  set X : ℝ := correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
    correctorClock eta h)) * (R ^ 2 * (2 ^ q)⁻¹)) with hX
  have hX0 : 0 ≤ X := by
    have := correctorClock_nonneg heta hh
    positivity
  set δ₁ : ℝ := 1 / (4 * eta) * X with hδ₁
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  -- uniform entropy bound for the clipping radii
  have hkl : ∀ n : ℕ, klDiv (auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hRpos.le
      hz hm hp (measurable_exactVarianceScore prior) μ)
      (auxiliaryTilt hJ s h eta (R + n) z m stored (exactVarianceScore prior) heta hh
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hz hm hp
        (measurable_exactVarianceScore prior) μ) ≤ ENNReal.ofReal δ₁ := by
    intro n
    refine (clipRadius_klDiv_le hJ s h eta z m stored heta hh hz hm hp prior R (R + n) hRpos.le
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) μ).trans ?_
    rw [hδ₁, ENNReal.ofReal_mul (by positivity)]
    gcongr
  have hQ₁ := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh
    hRpos.le hz hm hp (measurable_exactVarianceScore prior) μ
  have hQn : ∀ n : ℕ, IsProbabilityMeasure (auxiliaryTilt hJ s h eta (R + n) z m stored
      (exactVarianceScore prior) heta hh (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hz hm hp
      (measurable_exactVarianceScore prior) μ) := fun n =>
    isProbabilityMeasure_auxiliaryTilt hJ s h eta (R + n) z m stored (exactVarianceScore prior) heta hh
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hz hm hp
      (measurable_exactVarianceScore prior) μ
  have hH : SqrtDiffusion.squaredHellinger (auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior)
      heta hh hRpos.le hz hm hp (measurable_exactVarianceScore prior) μ) P₀ ≤ δ₁ := by
    refine SqrtDiffusion.squaredHellinger_le_of_tendsto_tv _ P₀ _ hlim hδ₁0
      (Filter.Eventually.of_forall fun n => ?_) Filter.atTop_neBot
    exact SqrtDiffusion.squaredHellinger_le_of_klDiv_le _ _ hδ₁0 (hkl n)
  have hseed' : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
    unfold subdivisionSeedLaw; infer_instance
  have hSmeas := measurable_typedSubdivisionOutput hJ s h eta R z m stored score hz hm hp hscore M k T
  set S := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1, T), (run score (correctorSubdivisionOracle d M k hJ s h eta R
        (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1)) with hS
  have hSprob : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff hSmeas.aemeasurable).mpr inferInstance
  refine ⟨hSprob, ?_⟩
  have hT7 := sourceGridEndpoint_typedSubdivision_bound hJ s h eta R z m stored score heta hh hRpos.le hz hm
    hp hscore μ C T ε hC hT hTB hε hεhi
  have hQ₂ := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hRpos.le hz hm hp
    hscore μ
  have he : Measurable e :=
    (measurable_fst.prodMk measurable_const).prodMk
      (((ContinuousMap.measurable_eval (⟨T, hT.le, hTB⟩ : Icc (0 : ℝ) (correctorClock eta h))).comp
        measurable_snd).const_smul (Real.sqrt (2 * eta)))
  have hkl2 := (corrector_two_score_kl hJ s h eta R z m stored (exactVarianceScore prior) score heta hh
    hRpos.le hz hm hp (measurable_exactVarianceScore prior) hscore μ).2
  have hF := scoreErrorIntegral_bounds hJ s h eta R z m stored (exactVarianceScore prior) score heta hh
    hRpos.le
  have hFm := measurable_scoreErrorIntegral hJ s h eta R z m stored (exactVarianceScore prior) score heta hh
    hz hm hp (measurable_exactVarianceScore prior) hscore
  have hc : 0 ≤ 1 / (4 * eta) := by positivity
  exact SqrtDiffusion.claimA_assembly_hellinger _ _ P₀ S e he
    (scoreErrorIntegral hJ s h eta R z m stored (exactVarianceScore prior) score) hFm
    ((2 * R) ^ 2 * correctorClock eta h) (1 / (4 * eta)) δ₁ ε
    (fun ω => (hF ω).1) (fun ω => (hF ω).2) hc hH
    (by rw [hkl2]; exact le_rfl) hT7.2.2.2

end SqrtDiffusion.Algorithm.Execution.CorrectorV3

