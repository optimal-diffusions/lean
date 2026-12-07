import SqrtDiffusion.Algorithm.V3CorrectorLocalStep

/-!
# Claim A for one local step with two radii (found by independent review of `V3CorrectorLocalStep`)

`claimA_for_local_step` uses one radius `R` as clipping radius, anchor radius (`hrad`, `hR`) and precision radius (`hprec`); the manuscript separates them (anchor `R = √𝔡₂`, clipping radius `R_h = C_clip ε_h`).  `claimA_two_radii` takes a separate anchor radius `Ra` for `hrad`, `hprec`, `hR` and a clipping radius `R > 0`.

(Original docstring of the single-radius statement follows.)


`claimA_for_local_step`: for a single starting point `(s, z)` and a coarse candidate (stored predictor, or the
Euler trajectory on a boundary interval), under the hypotheses of `prop:remaining-drift` (starting moment
bound `P1`, cache error, residual bound `P3`, covariance bound `P2`, the radius conditions) and the clipping
radius `R ≥ 4·384(1+1/c)(ε + √(ηhp) L)` (the constant `C_clip`), the squared Hellinger distance between the exact
transition law of the reverse diffusion `Diffusion.reverseTransitionKernel` from `(s, z)` and the law of the
corrector's output (the literal typed one-coin subdivision sampler, `retardedReturn`) is bounded as in
`eq:local-error`.  The fixed-time `L^q(γ_d)` bounds of the remaining drift required by `corrector_claimA_exact`
are produced by `retardedRemainingDrift_lp_bound_doc`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram Filter Predictor
open scoped Topology ENNReal
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation.OneCoin

namespace TwoRadii
open SqrtDiffusion.Algorithm.Execution.CorrectorV3
variable {d : ℕ} {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)

/-- The embedding `x ↦ ((), x)`. -/
theorem measurableEmbedding_unitPair' {E : Type*} [MeasurableSpace E] :
    MeasurableEmbedding (fun x : E => ((), x)) := by
  refine ⟨?_, measurable_prodMk_left, ?_⟩
  · intro a b hab
    exact congrArg Prod.snd hab
  · intro A hA
    have : (fun x : E => ((), x)) '' A = (fun q : Unit × E => q.2) ⁻¹' A := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hq; exact ⟨q.2, hq, by cases q; rfl⟩
    rw [this]
    exact measurable_snd hA

/-- The exact transition law of the one-label case. -/
theorem exactEndpointLaw_dirac' (heta : 0 < eta) (hh : 0 ≤ h) (hab : s ≤ s + h) (z : EuclideanSpace ℝ (Fin d)) :
    exactEndpointLaw s h eta (fun _ : Unit => z) prior hD hmom heta hh hab (Measure.dirac ()) =
      (Diffusion.reverseTransitionKernel prior hD hmom heta.le hab z).map (fun x => ((), x)) := by
  have hg : Measurable (fun w : VectorPath 0 h (Fin d) =>
      exactPhysicalPath s h eta prior hD hmom heta hab z w ⟨h, hh, le_rfl⟩) :=
    (ContinuousMap.measurable_eval _).comp
      (measurable_exactPhysicalPath_comp s h eta prior hD hmom heta hab measurable_const measurable_id)
  have hx : Measurable (fun w' : VectorPath s (s + h) (Fin d) =>
      reverseSolutionPath prior hD hmom heta.le hab (z, w') ⟨s + h, hab, le_rfl⟩) :=
    (ContinuousMap.measurable_eval _).comp
      ((measurable_reverseSolutionPath prior hD hmom heta.le hab).comp (measurable_prodMk_left))
  have hK : Diffusion.reverseTransitionKernel prior hD hmom heta.le hab z =
      (vectorPathLaw hh (Fin d)).map (fun w : VectorPath 0 h (Fin d) =>
        exactPhysicalPath s h eta prior hD hmom heta hab z w ⟨h, hh, le_rfl⟩) := by
    rw [Diffusion.reverseTransitionKernel_apply, ← vectorPathLaw_map_shift s h hh,
      Measure.map_map hx (measurable_shiftPath s h)]
    rfl
  have hF : Measurable (fun p : Unit × VectorPath 0 h (Fin d) =>
      (p.1, exactPhysicalPath s h eta prior hD hmom heta hab z p.2 ⟨h, hh, le_rfl⟩)) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  rw [hK]
  unfold exactEndpointLaw
  rw [Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left,
    Measure.map_map measurable_prodMk_left hg]
  rfl


variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

theorem claimA_two_radii (z m : EuclideanSpace ℝ (Fin d)) (stored : CoarseStored J (Fin d))
    (hhpos : 0 < h) (hh1 : h ≤ 1) (hη0 : 0 < eta) (hη1 : eta ≤ 1 / 2)
    {κ K0 ε L R Ra p : ℝ} (hκ : 0 < κ) (hK0 : 1 ≤ K0) (hε : 0 ≤ ε) (hp : 8 ≤ p) (hL : 1 ≤ L)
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
    (hprec : eta * h * p * Ra ^ 2 ≤ 1 / 16)
    (hclip : 384 * (1 + 1 / Posterior.forwardMomentsExp κ) * (ε + Real.sqrt (eta * h * p) * L) +
      remainingDriftConst κ * eta * (J : ℝ) ^ 2 * W ≤ R / 4)
    (hscore : Measurable (Function.uncurry score))
    (C εs : ℝ) (hC : 512 ≤ C) (hεs : 0 < εs) (hεs1 : εs < 1 / 4) :
    let hab : s ≤ s + h := le_add_of_nonneg_right hhpos.le
    let T := correctorClock eta h
    let P := sourceMomentOrder C R eta T εs
    let k := subdivisionCount C R eta T P
    let M := truncationDepth C P
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
      unfold subdivisionSeedLaw; infer_instance
    squaredHellinger (Diffusion.reverseTransitionKernel prior hD hmom hη0.le hab z)
        ((subdivisionSeedLaw d M k).map (fun v : Fin k → Seed d M =>
          retardedReturn hJ s h eta z m (Sum.inr stored)
            (run score (correctorSubdivisionOracle d M k hJ s h eta R z m (Sum.inr stored)
              (T / (k : ℝ)) 0 0 v)).1.1)) ≤
      3 * (1 / (4 * eta) * (correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
            correctorClock eta h)) * (R ^ 2 * (2 ^ p)⁻¹))) +
        1 / (4 * eta) * (∫ q, physicalScoreError hJ s h eta R (fun _ : Unit => z) (fun _ : Unit => m)
              (fun _ : Unit => (Sum.inr stored : CorrectorStored J (Fin d))) hhpos.le
              (exactVarianceScore prior) score q.1 q.2 ∂(exactPhysicalLaw s h eta (fun _ : Unit => z) prior hD hmom
                hη0 hhpos.le hab (Measure.dirac ())) +
          (2 * R) ^ 2 * correctorClock eta h * Real.sqrt (1 / (4 * eta) *
            (correctorClock eta h * (Real.sqrt (Real.exp ((R / Real.sqrt (2 * eta)) ^ 2 *
              correctorClock eta h)) * (R ^ 2 * (2 ^ p)⁻¹))))) + 2 * εs) := by
  intro hab T P k M hseed
  obtain ⟨AM, -, hAM⟩ := exists_norm_guidingMean_le hJ s h eta z (Sum.inr stored) (m := m)
  obtain ⟨hR2, hRa⟩ := retarded_radius hκ (by linarith) hε hR hrad
  have hC0 := (Posterior.forwardMomentsConst_pos κ).le
  have hΩpo := picardOmega_nonneg (κ := κ) (K0 := K0) hε
  have hR2' : 8 * (Posterior.forwardMomentsConst κ * (K0 + (Ω + ε) ^ 2)) /
      Posterior.forwardMomentsExp κ ≤ Ra ^ 2 := by
    refine le_trans ?_ hR2
    have hc := (Posterior.forwardMomentsExp_pos hκ).le
    have hsq : (Ω + ε) ^ 2 ≤ (picardOmega κ K0 ε + ε) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hnum : 8 * (Posterior.forwardMomentsConst κ * (K0 + (Ω + ε) ^ 2)) ≤
        8 * (Posterior.forwardMomentsConst κ * (K0 + (picardOmega κ K0 ε + ε) ^ 2)) := by
      nlinarith [hC0, hsq]
    exact div_le_div_of_nonneg_right hnum hc
  have hRa' : (1 + Posterior.forwardMomentsConst κ) * Ω + picardA1 κ K0 ε ≤ Ra := by
    nlinarith
  have hLp : ∀ᵐ ℓ ∂(Measure.dirac ()), ∀ τ ∈ Ioc 0 h,
      eLpNorm (fun g => retardedRemainingDrift hJ s h eta prior ((fun _ : Unit => z) ℓ)
        ((fun _ : Unit => m) ℓ) ((fun _ : Unit => (Sum.inr stored : CorrectorStored J (Fin d))) ℓ)
        (correctorClock eta τ) (Real.sqrt (correctorReferencePrecision eta τ) • g))
        (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal (R / 4) := by
    refine Filter.Eventually.of_forall fun ℓ τ hτ => ?_
    have := (retardedRemainingDrift_lp_bound_doc hJ s h eta hhpos hh1 hη0 hη1 prior z m stored hκ hK0 hε hp hL hR
      hhτ hmoment hcache hres hΩsel hΩpanel hW0 hΩW hcov hR2' hRa' hprec hτ.1 hτ.2).2
    exact this.trans (ENNReal.ofReal_le_ofReal hclip)
  have hmain := corrector_claimA_exact hJ s h eta R (fun _ : Unit => z) (fun _ : Unit => m)
    (fun _ : Unit => (Sum.inr stored : CorrectorStored J (Fin d))) prior score hD hmom hη0 hhpos.le
    hRpos measurable_const measurable_const measurable_const hscore (Measure.dirac ())
    (by intro h1; exact absurd h1 (by linarith)) hhpos (by linarith) hLp AM
    (fun _ τ hτ => hAM τ hτ) C εs hC hεs hεs1
  have hsm := measurable_typedSubdivisionOutput hJ s h eta R (fun _ : Unit => z) (fun _ : Unit => m)
    (fun _ : Unit => (Sum.inr stored : CorrectorStored J (Fin d))) score measurable_const measurable_const
    measurable_const hscore M k T
  have hout : Measurable (fun v : Fin k → Seed d M => (run score (correctorSubdivisionOracle d M k hJ s h eta R
      z m (Sum.inr stored) (T / (k : ℝ)) 0 0 v)).1.1) :=
    measurable_snd.comp (hsm.comp (measurable_prodMk_left (x := ())))
  have hret : Measurable (fun v : Fin k → Seed d M => retardedReturn hJ s h eta z m (Sum.inr stored)
      (run score (correctorSubdivisionOracle d M k hJ s h eta R z m (Sum.inr stored)
        (T / (k : ℝ)) 0 0 v)).1.1) :=
    measurable_const.add (hout.const_smul (Real.exp (-eta * h)))
  refine le_trans (le_of_eq ?_) hmain
  refine (squaredHellinger_map _ _ (measurableEmbedding_unitPair (E := EuclideanSpace ℝ (Fin d)))).symm.trans
    (squaredHellinger_congr ?_ ?_)
  · exact (exactEndpointLaw_dirac s h eta prior hD hmom hη0 hhpos.le hab z).symm
  · have hFm : Measurable (fun v : Unit × (Fin k → Seed d M) =>
        (v.1, retardedReturn hJ s h eta z m (Sum.inr stored)
          (run score (correctorSubdivisionOracle d M k hJ s h eta R z m (Sum.inr stored)
            (T / (k : ℝ)) 0 0 v.2)).1.1)) :=
      measurable_fst.prodMk (hret.comp measurable_snd)
    rw [Measure.dirac_prod, Measure.map_map hFm (measurable_prodMk_left (x := ())),
      Measure.map_map (measurable_prodMk_left (x := ())) hret]
    rfl


end TwoRadii
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
