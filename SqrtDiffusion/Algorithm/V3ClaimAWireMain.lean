import SqrtDiffusion.Algorithm.V3ClaimAWireArith
import SqrtDiffusion.Algorithm.V3ClaimAWireCost
import SqrtDiffusion.Algorithm.V3CorrectorTwoRadii

/-!
# Claim A in the cost form of `MainClaims.claimA`, from the hypotheses of the corrector theorem

`correctorLaw`: the law of the corrector's output (the literal typed one-coin subdivision sampler returned to the
physical coordinates).  `claimA_cost_form`: for a certified local step (the premises of `claimA_two_radii` with the moment order
`p = 3𝔏₁`), the squared Hellinger distance between the exact transition law `reverseTransitionKernel … z` and
`correctorLaw` is at most `a_loc + (C_A/η) ∫_{(s,s+h]} ∫ φ_u dT_u du`, for every cost `φ_u ≥ ‖m̂_u - m_u‖²` and every
family `T_u` of laws that are the exact transition laws from `(s, z)` to `u` (so `T_u = K.Ktrans (s,u,z)` for the
Markov structure of a comparison run, `T_u = tf.Tr s (u, z)` for a transition family).
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram Filter Predictor
open scoped Topology ENNReal
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation.OneCoin

variable {d J : ℕ}

/-- **The law of the corrector's output** from the starting point `z` with cached estimate `m` and stored predictor
`stored` (coarse array, or `none` for the Euler candidate of a boundary interval): the literal law of the typed
one-coin subdivision sampler with clipping radius `R`, moment parameter `C` and simulation accuracy `εs`, returned to the
physical coordinates by `retardedReturn`. -/
def correctorLaw (hJ : 2 ≤ J) (s h η R : ℝ) (z m : EuclideanSpace ℝ (Fin d)) (stored : CoarseStored J (Fin d))
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (C εs : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (subdivisionSeedLaw d (truncationDepth C (sourceMomentOrder C R η (correctorClock η h) εs))
    (subdivisionCount C R η (correctorClock η h) (sourceMomentOrder C R η (correctorClock η h) εs))).map
    (fun v => retardedReturn hJ s h η z m (Sum.inr stored)
      (run score (correctorSubdivisionOracle d
        (truncationDepth C (sourceMomentOrder C R η (correctorClock η h) εs))
        (subdivisionCount C R η (correctorClock η h) (sourceMomentOrder C R η (correctorClock η h) εs))
        hJ s h η R z m (Sum.inr stored)
        (correctorClock η h /
          (subdivisionCount C R η (correctorClock η h) (sourceMomentOrder C R η (correctorClock η h) εs) : ℝ))
        0 0 v)).1.1)

theorem isProbabilityMeasure_correctorLaw (hJ : 2 ≤ J) (s h η R : ℝ) (z m : EuclideanSpace ℝ (Fin d))
    (stored : CoarseStored J (Fin d)) (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) (C εs : ℝ) :
    IsProbabilityMeasure (correctorLaw hJ s h η R z m stored score C εs) := by
  unfold correctorLaw
  set M := truncationDepth C (sourceMomentOrder C R η (correctorClock η h) εs)
  set k := subdivisionCount C R η (correctorClock η h) (sourceMomentOrder C R η (correctorClock η h) εs)
  have : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by unfold subdivisionSeedLaw; infer_instance
  have hsm := measurable_typedSubdivisionOutput hJ s h η R (fun _ : Unit => z) (fun _ : Unit => m)
    (fun _ : Unit => (Sum.inr stored : CorrectorStored J (Fin d))) score measurable_const measurable_const
    measurable_const hscore M k (correctorClock η h)
  have hout : Measurable (fun v : Fin k → Seed d M => (run score (correctorSubdivisionOracle d M k hJ s h η R
      z m (Sum.inr stored) (correctorClock η h / (k : ℝ)) 0 0 v)).1.1) :=
    measurable_snd.comp (hsm.comp (measurable_prodMk_left (x := ())))
  have hret : Measurable (fun v : Fin k → Seed d M => retardedReturn hJ s h η z m (Sum.inr stored)
      (run score (correctorSubdivisionOracle d M k hJ s h η R z m (Sum.inr stored)
        (correctorClock η h / (k : ℝ)) 0 0 v)).1.1) :=
    measurable_const.add (hout.const_smul (Real.exp (-η * h)))
  exact (Measure.isProbabilityMeasure_map_iff hret.aemeasurable).mpr inferInstance

variable (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)

/-- **Claim A in the cost form of `MainClaims.claimA`.**  The premises are those of `claimA_two_radii` (anchor radius `Ra`,
clipping radius `R`, moment order `p = 3𝔏₁`), the smallness `R² h/η ≤ 1`, `2ηh ≤ log 2` of the clipping term, a cost `φ`
dominating `‖m̂_u - m_u‖²`, and a family `T_u` of exact transition laws from `(s, z)`.  The constants satisfy
`9 e^{-𝔏₁} + 6 ε_s ≤ a_loc` and `27/16 ≤ C_A`. -/
theorem claimA_cost_form (hJ : 2 ≤ J) (s h η : ℝ)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z m : EuclideanSpace ℝ (Fin d)) (stored : CoarseStored J (Fin d))
    (hhpos : 0 < h) (hh1 : h ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    {κ K0 ε L R Ra L1 : ℝ} (hκ : 0 < κ) (hK0 : 1 ≤ K0) (hε : 0 ≤ ε) (hp : 8 ≤ 3 * L1) (hL : 1 ≤ L)
    (hRpos : 0 < R) (hR : 1 ≤ Ra) (hhτ : h ≤ Posterior.forwardMomentsTauStar κ)
    (hmoment : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε)
    (hres : PicardResidual hJ s h prior z m stored ε)
    {Ω W : ℝ} (hΩ0 : 0 ≤ Ω) (hΩle : Ω ≤ picardOmega κ K0 ε)
    (hΩsel : ∀ u ∈ Icc s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ Ω)
    (hΩpanel : ∀ values, stored = some values → ∀ i : Fin J, ∀ y ∈ directCoarsePanel J s h i,
      ‖picardPiece hJ s h values i y‖ ≤ Ω)
    (hW0 : 0 ≤ W) (hΩW : Ω ≤ remainingDriftOmegaConst κ * W)
    (hcov : ∀ u ∈ Icc s (s + h), Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior u (coarseStoredEval hJ s h z m stored u))) ≤ L)
    (hrad : retardedRadiusConst κ * (K0 + ε ^ 2) ≤ Ra ^ 2)
    (hprec : η * h * (3 * L1) * Ra ^ 2 ≤ 1 / 16)
    (hclip : 384 * (1 + 1 / Posterior.forwardMomentsExp κ) * (ε + Real.sqrt (η * h * (3 * L1)) * L) +
      remainingDriftConst κ * η * (J : ℝ) ^ 2 * W ≤ R / 4)
    (hρ : R ^ 2 * h / η ≤ 1) (hsmall : 2 * η * h ≤ Real.log 2)
    (hscore : Measurable (Function.uncurry score))
    (C εs : ℝ) (hC : 512 ≤ C) (hεs : 0 < εs) (hεs1 : εs < 1 / 4) (aLoc CA : ℝ)
    (haLoc : 9 * Real.exp (-L1) + 6 * εs ≤ aLoc) (hCA : 27 / 16 ≤ CA)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hφm : Measurable (Function.uncurry φ))
    (hφ : ∀ u x, ENNReal.ofReal (‖Oracle.normalizedField score u x - Channel.posteriorMean prior u x‖ ^ 2) ≤ φ u x)
    (T : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (hT : ∀ u (hu : u ∈ Ioc s (s + h)),
      T u = Diffusion.reverseTransitionKernel prior hD hmom hη0.le (hu.1.le : s ≤ u) z)
    (κi : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure κi]
    (hκi : κi = correctorLaw hJ s h η R z m stored score C εs) :
    ENNReal.ofReal (squaredHellinger (Diffusion.reverseTransitionKernel prior hD hmom hη0.le
        (le_add_of_nonneg_right hhpos.le : s ≤ s + h) z) κi) ≤
      ENNReal.ofReal aLoc + ENNReal.ofReal (CA / η) * ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(T u) := by
  have hab : s ≤ s + h := le_add_of_nonneg_right hhpos.le
  have hmain := TwoRadii.claimA_two_radii hJ s h η prior hD hmom score z m stored hhpos hh1 hη0 hη1 hκ hK0 hε
    (p := 3 * L1) hp hL hRpos hR hhτ hmoment hcache hres hΩ0 hΩle hΩsel hΩpanel hW0 hΩW hcov hrad
    hprec hclip hscore C εs hC hεs hεs1
  dsimp only at hmain
  have hL10 : 0 ≤ L1 := by linarith
  set δ₁ := 1 / (4 * η) * (correctorClock η h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * η)) ^ 2 *
    correctorClock η h)) * (R ^ 2 * ((2 : ℝ) ^ (3 * L1))⁻¹))) with hδ₁
  set E := ∫ q, physicalScoreError hJ s h η R (fun _ : Unit => z) (fun _ : Unit => m)
    (fun _ : Unit => (Sum.inr stored : CorrectorStored J (Fin d))) hhpos.le
    (exactVarianceScore prior) score q.1 q.2 ∂(exactPhysicalLaw s h η (fun _ : Unit => z) prior hD hmom
      hη0 hhpos.le hab (Measure.dirac ())) with hE
  have hH : squaredHellinger (Diffusion.reverseTransitionKernel prior hD hmom hη0.le hab z) κi ≤
      3 * (δ₁ + 1 / (4 * η) * ((2 * R) ^ 2 * correctorClock η h * Real.sqrt δ₁)) + 6 * εs +
        3 / (4 * η) * E := by
    subst hκi
    refine le_trans (le_of_eq ?_) (hmain.trans (le_of_eq ?_))
    · congr
    · field_simp
      ring
  have hA0 : 3 * (δ₁ + 1 / (4 * η) * ((2 * R) ^ 2 * correctorClock η h * Real.sqrt δ₁)) + 6 * εs ≤ aLoc := by
    have := aloc_arith (η := η) (h := h) (R := R) (p := 3 * L1) (L1 := L1) (εs := εs) (δ₁ := δ₁) hη0 hhpos
      hsmall hρ le_rfl hL10 hδ₁
    linarith
  have hcost := exactCost_le_roundCost hJ s h η prior hD hmom score z m (Sum.inr stored : CorrectorStored J (Fin d))
    hhpos hη0 hRpos.le hscore hab φ hφm hφ T hT
  have hc0 : 0 ≤ 3 / (4 * η) := by positivity
  calc ENNReal.ofReal (squaredHellinger (Diffusion.reverseTransitionKernel prior hD hmom hη0.le hab z) κi)
      ≤ ENNReal.ofReal (aLoc + 3 / (4 * η) * E) := by
        apply ENNReal.ofReal_le_ofReal; linarith
    _ ≤ ENNReal.ofReal aLoc + ENNReal.ofReal (3 / (4 * η) * E) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal aLoc + ENNReal.ofReal (3 / (4 * η)) * ENNReal.ofReal E := by
        rw [ENNReal.ofReal_mul hc0]
    _ ≤ ENNReal.ofReal aLoc + ENNReal.ofReal (3 / (4 * η)) *
        (ENNReal.ofReal ((1 + η) ^ 2) * ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(T u)) := by
        gcongr
    _ = ENNReal.ofReal aLoc + ENNReal.ofReal (3 / (4 * η) * (1 + η) ^ 2) *
        ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(T u) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc0]
    _ ≤ ENNReal.ofReal aLoc + ENNReal.ofReal (CA / η) * ∫⁻ u in Ioc s (s + h), ∫⁻ x, φ u x ∂(T u) := by
        gcongr
        rw [show 3 / (4 * η) * (1 + η) ^ 2 = (3 * (1 + η) ^ 2 / 4) / η by field_simp]
        apply div_le_div_of_nonneg_right _ hη0.le
        nlinarith

end SqrtDiffusion.Algorithm.V3ClaimAWire
