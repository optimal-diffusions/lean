import SqrtDiffusion.Algorithm.V3CorrectorAssembly
import SqrtDiffusion.Algorithm.V3CorrectorScoreError
import SqrtDiffusion.Algorithm.Execution.CorrectorTypedEndpointRenyi

/-!
# Claim A (`prop:corrector`) for the v3 corrector, conditional on the clipping comparison

The four laws of the proof of `prop:corrector`, in the canonical labelled Brownian formulation of the
corrector (`Algorithm.Execution.CorrectorV3`, endpoint at the transformed clock time `T ≤ clock(h)`):

* `Q* = auxiliaryTilt` for the exact score (the exact clipped diffusion `P*_clip`);
* `Q = auxiliaryTilt` for the approximate score (the clipped diffusion `P_clip`);
* `P₀`, the law of the exact reverse diffusion `P*` in the same canonical coordinates;
* `S`, the literal output law of the typed one-coin subdivision sampler (`thm:bounded-drift`).

Proved facts used here:
* the score error comparison (`corrector_two_score_kl`, an exact identity, hence `lem:drift-comparison` for
  the two bounded tilts): `KL(Q* ‖ Q) = (1/4η) E_{Q*} F`, `F = scoreErrorIntegral`, `0 ≤ F ≤ 4R² clock(h)`;
* the simulation bound `TV(Q.map e, S) ≤ ε` (`sourceGridEndpoint_typedSubdivision_bound`);
* the assembly `claimA_assembly`.

The only fact *not* proved is the clipping comparison `KL(Q* ‖ P₀) ≤ δ₁` between the exact clipped diffusion
and the exact reverse diffusion (`lem:drift-comparison` for the unbounded exact drift together with the
estimate of `prop:remaining-drift`, "clipping is harmless"), which is the hypothesis `hclip`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin

variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score₁ score₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore₁ : Measurable (Function.uncurry score₁))
variable (hscore₂ : Measurable (Function.uncurry score₂))
variable (μ : Measure H) [IsProbabilityMeasure μ]

include hscore₂ in
/-- **Claim A for the v3 corrector, conditional on the clipping comparison.**  For the exact score
`score₁`, an approximate score `score₂`, any probability law `P₀` of the exact reverse diffusion (in the
canonical coordinates) with `KL(Q* ‖ P₀) ≤ δ₁`, a transformed time `T ≤ clock(h)`, `C ≥ 512` and
`ε ∈ (0,1/4)`, the squared Hellinger distance between the endpoint of the exact reverse diffusion and the
output law `S` of the sampler satisfies
`H²(e#P₀, S) ≤ 3 [δ₁ + (1/4η)(∫F dP₀ + 4R² clock(h) √δ₁) + 2ε]`. -/
theorem corrector_claimA_of_clipping
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T) (hTB : T ≤ correctorClock eta h) (hε : 0 < ε)
    (hεhi : ε < 1 / 4)
    (P₀ : Measure (H × VectorPath 0 (correctorClock eta h) (Fin d))) [IsProbabilityMeasure P₀]
    (δ₁ : ℝ) (hδ₁ : 0 ≤ δ₁)
    (hclip : klDiv (auxiliaryTilt hJ s h eta R z m stored score₁ heta hh hR hz hm hp hscore₁ μ) P₀ ≤
      ENNReal.ofReal δ₁) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let M := truncationDepth C p
    let e := fun v : H × VectorPath 0 (correctorClock eta h) (Fin d) =>
      ((v.1, T), Real.sqrt (2 * eta) • v.2 ⟨T, hT.le, hTB⟩)
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
      unfold subdivisionSeedLaw; infer_instance
    let S := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1, T), (run score₂ (correctorSubdivisionOracle d M k hJ s h eta R
        (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1))
    ∃ _ : IsProbabilityMeasure S,
      SqrtDiffusion.squaredHellinger (P₀.map e) S ≤
        3 * (δ₁ + 1 / (4 * eta) * (∫ ω, scoreErrorIntegral hJ s h eta R z m stored score₁ score₂ ω ∂P₀ +
          (2 * R) ^ 2 * correctorClock eta h * Real.sqrt δ₁) + 2 * ε) := by
  intro p k M e _
  have hseed : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
    unfold subdivisionSeedLaw; infer_instance
  have hSmeas := measurable_typedSubdivisionOutput hJ s h eta R z m stored score₂ hz hm hp hscore₂ M k T
  set S := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1, T), (run score₂ (correctorSubdivisionOracle d M k hJ s h eta R
        (z v.1) (m v.1) (stored v.1) (T / (k : ℝ)) 0 0 v.2)).1.1)) with hS
  have hSprob : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff hSmeas.aemeasurable).mpr inferInstance
  refine ⟨hSprob, ?_⟩
  have hT7 := sourceGridEndpoint_typedSubdivision_bound hJ s h eta R z m stored score₂ heta hh hR hz hm hp
    hscore₂ μ C T ε hC hT hTB hε hεhi
  have hQ₁ := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score₁ heta hh hR hz hm hp hscore₁ μ
  have hQ₂ := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score₂ heta hh hR hz hm hp hscore₂ μ
  have he : Measurable e :=
    (measurable_fst.prodMk measurable_const).prodMk
      (((ContinuousMap.measurable_eval (⟨T, hT.le, hTB⟩ : Icc (0 : ℝ) (correctorClock eta h))).comp measurable_snd).const_smul
        (Real.sqrt (2 * eta)))
  have hkl := (corrector_two_score_kl hJ s h eta R z m stored score₁ score₂ heta hh hR hz hm hp hscore₁
    hscore₂ μ).2
  have hF := scoreErrorIntegral_bounds hJ s h eta R z m stored score₁ score₂ heta hh hR
  have hFm := measurable_scoreErrorIntegral hJ s h eta R z m stored score₁ score₂ heta hh hz hm hp
    hscore₁ hscore₂
  have hc : 0 ≤ 1 / (4 * eta) := by positivity
  have := SqrtDiffusion.claimA_assembly
    (auxiliaryTilt hJ s h eta R z m stored score₁ heta hh hR hz hm hp hscore₁ μ)
    (auxiliaryTilt hJ s h eta R z m stored score₂ heta hh hR hz hm hp hscore₂ μ) P₀ S e he
    (scoreErrorIntegral hJ s h eta R z m stored score₁ score₂) hFm
    ((2 * R) ^ 2 * correctorClock eta h) (1 / (4 * eta)) δ₁ ε
    (fun ω => (hF ω).1) (fun ω => (hF ω).2) hc hδ₁ hclip
    (by rw [hkl]; exact le_rfl) hT7.2.2.2
  exact this

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
