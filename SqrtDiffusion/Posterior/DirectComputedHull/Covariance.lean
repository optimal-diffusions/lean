import SqrtDiffusion.Posterior.DirectComputedHull.Bounds

/-!
# Complex covariance and real-time posterior of the direct computed candidate (T5 item 3, part 7)

The continuation of the posterior covariance `C_u(Z_u)` along the computed candidate
(`directComputedCovarianceField`, with the genuine channel scaling `v_u²`), its holomorphy on the derived open set,
its identification with the complex Euler-tilt covariance at `(u - s, directComputedDisplacement)`, the bound
`|C_u(Z_u)|_F ≤ 632 L` on `E_ρ(I_q)`, the `L²` bound of `Ĥ_u - 1` on the ellipse, and the real restrictions at
`t ∈ I_q`: `C_t = C_t(Z^P(t))` and `ν_{t,Z^P(t)} = Re Ĥ_t · ν_{s,z}`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Defs

variable (J : ℕ) (s h Cstar ρ : ℝ) (z mhat : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)

/-- The continuation of the posterior covariance `C_u(Z_u)` along the computed candidate, with the
channel scaling `v_u²`. -/
def directComputedCovarianceField (u : ℂ) (i j : ι) : ℂ :=
  Complex.exp (u - (s : ℂ)) ^ 2 *
    (normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => ((Channel.posteriorFluctuation prior s z y i *
        Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ))
      (retainedTrajCCStat prior s z (z - mhat) (hullTestedTime s h)
        (directComputedAuxPoint J h Cstar ρ z mhat d))
      (directComputedCoeff J s h Cstar ρ q u) -
    directComputedMeanOffset prior J s h Cstar ρ z mhat d q u i *
      directComputedMeanOffset prior J s h Cstar ρ z mhat d q u j)

/-- Cancellation of the centering constants identifies the normalized hull moments with the complex
Euler-tilt moments of `ν_{s,z}` (general observable `V`), wherever `ς(u) ≠ 0`. -/
theorem directComputedMoment_eq_channelNormalized {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (V : EuclideanSpace ℝ ι → E)
    (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    normalizedHullIntegral (Channel.posterior prior s z) V
      (retainedTrajCCStat prior s z (z - mhat) (hullTestedTime s h)
        (directComputedAuxPoint J h Cstar ρ z mhat d))
      (directComputedCoeff J s h Cstar ρ q u) =
    eulerTiltNormalizedMoment (Channel.posterior prior s z)
      (Channel.posteriorFluctuation prior s z) (z - Channel.posteriorMean prior s z) V
      (u - (s : ℂ),
        directComputedDisplacement J s h q d (mhat - Channel.posteriorMean prior s z) u) := by
  rw [directComputedCoeff_eq hς]
  have he := (directComputedDensity_eq_likelihood prior hJ s hh hC hρ q u hς z mhat d).symm
  have hi := congrArg (fun H => ∫ y, H y • V y ∂Channel.posterior prior s z) he
  simpa only [directComputedDensity, retainedTrajCCLikelihood, channelComplexTiltDensity,
    integral_normalizedDensity_smul, normalizedHullIntegral, hullIntegral, partition, smul_eq_mul,
    mul_one, eulerTiltNormalizedMoment, eulerTiltWeightedIntegral, eulerTiltPartitionIntegral,
    channelComplexTiltExponent] using hi

theorem differentiableOn_directComputedCovarianceField {D : ℝ}
    (hexp0 : PosteriorExpMoment prior s z (1 / 32) D) (i j : ι) :
    DifferentiableOn ℂ (fun u => directComputedCovarianceField prior J s h Cstar ρ z mhat d q u i j)
      (directComputedOpen prior J s h Cstar ρ z mhat d q) := by
  have hexp := directComputed_start_integrable prior s z mhat hexp0
  have hm : Measurable (fun y => ((Channel.posteriorFluctuation prior s z y i *
      Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ)) := by
    unfold Channel.posteriorFluctuation; fun_prop
  have hsecond := (differentiableOn_retainedTrajCCMoment prior s z (z - mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d) hexp hm.aestronglyMeasurable
    (fun y => norm_fluctuation_product_le_one_add_eulerTiltStatistic prior s z (z - mhat) y i j)).comp
      (differentiable_directComputedCoeff J s h Cstar ρ q).differentiableOn
      (fun _ (ha : _ ∈ directComputedOpen prior J s h Cstar ρ z mhat d q) => ha)
  have hmean := differentiableOn_directComputedMeanOffset prior J s h Cstar ρ z mhat d q hexp0
  have hi := (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hmean
  have hj := (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp_differentiableOn hmean
  exact ((Complex.differentiable_exp.comp
    (differentiable_id.sub_const (s : ℂ))).pow 2).differentiableOn.mul (hsecond.sub (hi.mul hj))

/-- Identification with the complex Euler-tilt covariance, wherever `ς(u) ≠ 0`. -/
theorem directComputedCovarianceField_eq_channel (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    directComputedCovarianceField prior J s h Cstar ρ z mhat d q u =
      channelComplexTiltCovariance prior s z
        (u - (s : ℂ),
          directComputedDisplacement J s h q d (mhat - Channel.posteriorMean prior s z) u) := by
  funext i j
  unfold directComputedCovarianceField channelComplexTiltCovariance
  rw [directComputedMeanOffset_eq_channel prior J s h Cstar ρ z mhat d q hJ hh hC hρ u hς]
  congr 2
  exact directComputedMoment_eq_channelNormalized prior J s h Cstar ρ z mhat d q _ hJ hh hC hρ u hς

end Defs

/-! ### Second moments -/

section Second

variable {κ : Type*} [Fintype κ]
variable (s : ℝ) (z r : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)

/-- The coordinate second moment is a genuine integral on the slab. -/
theorem directComputedMoment_second {θ : ℝ}
    (hexp : Integrable (fun y => Real.exp (θ * eulerTiltStatistic r
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z))
    {σ : κ → ℂ} {c : ℂ} (ha : trajCoeff σ c ∈ retainedTrajCCSlab θ) (i j : ι) :
    Integrable (fun y => retainedTrajCCLikelihood prior s z r u x σ c y *
      ((Channel.posteriorFluctuation prior s z y i * Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ))
      (Channel.posterior prior s z) ∧
    normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => ((Channel.posteriorFluctuation prior s z y i *
        Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ))
      (retainedTrajCCStat prior s z r u x) (trajCoeff σ c) =
      complexSecondMoment (Channel.posterior prior s z)
        (retainedTrajCCLikelihood prior s z r u x σ c)
        (Channel.posteriorFluctuation prior s z) i j := by
  have hm : Measurable (fun y => ((Channel.posteriorFluctuation prior s z y i *
      Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ)) := by
    unfold Channel.posteriorFluctuation; fun_prop
  simpa only [smul_eq_mul, complexSecondMoment] using
    retainedTrajCCMoment_eq_integral prior s z r u x hexp hm.aestronglyMeasurable
      (fun y => norm_fluctuation_product_le_one_add_eulerTiltStatistic prior s z r y i j) ha

end Second


/-! ### The covariance and the likelihood on the filled ellipse -/

section Ellipse

open Predictor

variable {J : ℕ} {s h Cstar ρ : ℝ} {z mhat : EuclideanSpace ℝ ι}
  {d : Fin J → Fin J → EuclideanSpace ℝ ι} {L D Q δ Ec : ℝ}
variable (hJ : J ≠ 0) (q : Fin J)
variable (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 32 ≤ Cstar)
variable (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
  (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
variable (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
variable (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget L D Q δ Ec +
  Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120)

include hJ hh h3 hρ hρ' hC hT hmhat hc in
/-- Exact `v²` covariance scaling of the continuation: on `E_ρ(I_q)` it is `v_u²` times the complex bilinear
centered second moment of the likelihood `Ĥ_u`, with all integrability and centering hypotheses
discharged. -/
theorem directComputedCovarianceField_eq_centered {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) :
    directComputedCovarianceField prior J s h Cstar ρ z mhat d q u =
      fun p r => Complex.exp (u - (s : ℂ)) ^ 2 *
        complexCenteredSecondMoment (Channel.posterior prior s z)
          (retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
            (directComputedAuxPoint J h Cstar ρ z mhat d)
            (hullWeightsAt J s h Cstar ρ q u)
            (Predictor.hullEulerOffset s h u))
          (Channel.posteriorFluctuation prior s z) p r := by
  obtain ⟨-, hς, -, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hc' := directComputed_point_tilt_small prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hc hu
  have ha := panelEllipse_subset_directComputedOpen prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hmhat hc hu
  change directComputedCoeff J s h Cstar ρ q u ∈ retainedTrajCCDom prior s z (z - mhat) _ _ _ at ha
  rw [directComputedCoeff_eq hς] at ha
  have hexp := directComputed_start_integrable prior s z mhat hT.exp_start
  have hcontrol := retainedTrajCC_hull_control hT hmhat hσ hc'
  funext p r
  unfold directComputedCovarianceField directComputedMeanOffset
  rw [directComputedCoeff_eq hς]
  congr 1
  have hiH := (memLp_of_memLp_sub_one hcontrol.2.1.1).integrable (by norm_num)
  have hmm : AEStronglyMeasurable (fun y => realEuclideanComplexification
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable
      (measurable_posteriorFluctuation (prior := prior) s z).aestronglyMeasurable
  have hiV := (retainedTrajCCMoment_eq_integral prior s z (z - mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d) hexp hmm
    (fun y => by simpa only [LinearIsometry.norm_map] using
      norm_fluctuation_le_one_add_eulerTiltStatistic prior s z (z - mhat) y) ha.1).1
  have hfirst (k : ι) : Integrable (fun y => retainedTrajCCLikelihood prior s z (z - mhat)
      (hullTestedTime s h) (directComputedAuxPoint J h Cstar ρ z mhat d)
      (hullWeightsAt J s h Cstar ρ q u)
      (Predictor.hullEulerOffset s h u) y *
      (Channel.posteriorFluctuation prior s z y k : ℂ)) (Channel.posterior prior s z) := by
    exact (EuclideanSpace.proj (𝕜 := ℂ) k).integrable_comp hiV
  have hsecond (k l : ι) := (directComputedMoment_second prior s z (z - mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d) hexp ha.1 k l).1
  rw [(directComputedMoment_second prior s z (z - mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) hexp ha.1 p r).2,
    retainedTrajCCMoment_apply prior s z (z - mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) hexp ha.1 p,
    retainedTrajCCMoment_apply prior s z (z - mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) hexp ha.1 r]
  exact (complexCenteredSecondMoment_eq_sub_rank_one _ _ hiH hfirst hsecond hcontrol.1.1 p r).symm

include hJ hh h3 hρ hρ' hC hT hmhat hc in
/-- **`|C_u(Z_u)|_F ≤ 632 L` on the filled ellipse**, along the computed candidate (dimension-free,
complex bilinear covariance). -/
theorem directComputedCovarianceField_norm_le {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) :
    complexFrobeniusNorm (directComputedCovarianceField prior J s h Cstar ρ z mhat d q u) ≤ 632 * L := by
  obtain ⟨-, -, -, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hc' := directComputed_point_tilt_small prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hc hu
  have hb := (retainedTrajCC_hull_control hT hmhat hσ hc').2.2.2.1.1
  have hv := directComputed_scale_le_two q hh h3 hρ hρ' hu
  have hv2 : ‖Complex.exp (u - (s : ℂ)) ^ 2‖ ≤ 4 := by
    rw [norm_pow]; nlinarith [norm_nonneg (Complex.exp (u - (s : ℂ)))]
  rw [directComputedCovarianceField_eq_centered prior hJ q hh h3 hρ hρ' hC hT hmhat hc hu,
    complexFrobeniusNorm_const_mul]
  exact (mul_le_mul hv2 hb (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

include hJ hh h3 hρ hρ' hC hT hmhat hc in
/-- **`L²` bound of the likelihood on the filled ellipse** (`‖H_u - 1‖²`, `eq:trajectory-bounds`): the
likelihood `Ĥ_u` of the computed hull satisfies `Ĥ_u - 1 ∈ L²(ν_{s,z})` and
`∫ ‖Ĥ_u - 1‖² ≤ 32 C(2) (∑ Re ς_k) ∑_k KL(ν_{s,z} ‖ x_k) + 3584 (‖c_u‖ B̂ / (1/120))²`, which is at most
`64 C(2) Q` under the scalar guard. -/
theorem directComputedLikelihood_l2
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget L D Q δ Ec / (1 / 120)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) :
    MemLp (fun y => retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
        (directComputedAuxPoint J h Cstar ρ z mhat d) (hullWeightsAt J s h Cstar ρ q u)
        (Predictor.hullEulerOffset s h u) y - 1) 2 (Channel.posterior prior s z) ∧
      (∫ y, ‖retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
          (directComputedAuxPoint J h Cstar ρ z mhat d) (hullWeightsAt J s h Cstar ρ q u)
          (Predictor.hullEulerOffset s h u) y - 1‖ ^ 2 ∂Channel.posterior prior s z) ≤
        64 * interpolationRemainderConstant 2 * Q := by
  obtain ⟨-, -, -, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hcn := directComputed_norm_eulerOffset_le q hh h3 hρ hρ' hu
  have hc' := directComputed_point_tilt_small prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hc hu
  have hctl := retainedTrajCC_hull_control hT hmhat hσ hc'
  have hB0 : 0 ≤ retainedTrajCCBudget L D Q δ Ec :=
    le_trans (by norm_num) (one_le_retainedTrajCCBudget (Ec := Ec) hT)
  have hC2 : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hs : ∑ k, (hullWeightsAt J s h Cstar ρ q u k).re ≤ 1 :=
    hσ.sum_re_le.trans (by norm_num)
  have hs0 : 0 ≤ ∑ k, (hullWeightsAt J s h Cstar ρ q u k).re :=
    Finset.sum_nonneg fun k _ => hσ.re_nonneg k
  have hk0 : 0 ≤ ∑ k, (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (hullTestedTime s h k)
        (directComputedAuxPoint J h Cstar ρ z mhat d k))).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hkl := hT.sum_kl_toReal_le prior
  have h1 := mul_le_mul hs hkl hk0 (by norm_num : (0 : ℝ) ≤ 1)
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hC2)
  have h2 : 3584 * (‖Predictor.hullEulerOffset s h u‖ * retainedTrajCCBudget L D Q δ Ec /
      (1 / 120)) ^ 2 ≤ 32 * interpolationRemainderConstant 2 * Q := by
    refine le_trans ?_ heps
    gcongr
  refine ⟨hctl.2.1.1, hctl.2.1.2.trans ?_⟩
  nlinarith

end Ellipse

/-! ### Real times -/

section Real

variable {J : ℕ} {s h Cstar ρ : ℝ}
variable {z mhat : EuclideanSpace ℝ ι} {d : Fin J → Fin J → EuclideanSpace ℝ ι} {q : Fin J}
variable {t : ℝ}

/-- **Real restriction of the covariance.**  At a real `t` with `ς(t) ≠ 0` (in particular `t ∈ I_q`) the
continuation is the complexification of the actual posterior covariance `C_t(Z^P(t))` of the computed
candidate. -/
theorem directComputedCovarianceField_real (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ)
    (hς : Predictor.hullTotalWeight s h (t : ℂ) ≠ 0) (p r : ι) :
    directComputedCovarianceField prior J s h Cstar ρ z mhat d q (t : ℂ) p r =
      ((channelCovarianceMatrix prior t ((Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t)) p r : ℝ) : ℂ) := by
  have hp := directComputed_param_real prior J s h z mhat d q t
  have he := directComputedCovarianceField_eq_channel prior J s h Cstar ρ z mhat d q hJ hh hC hρ (t : ℂ) hς
  have hcov := channelComplexTiltCovariance_real prior s (t - s) z
    ((Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) -
      Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t) p r
  have hpt : channelEulerPoint prior s (t - s) z
      ((Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) -
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t) =
      (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) := by
    unfold channelEulerPoint Predictor.directEulerCurve
    abel
  rw [hpt, show s + (t - s) = t by ring] at hcov
  rw [he, hp, hcov]

/-- **The posterior at the computed candidate** (real time `t` with `ς(t) ≠ 0`, in particular `t ∈ I_q`):
`ν_{t, Z^P(t)}` is the positive part of the real part of the computed likelihood, relative to `ν_{s,z}`. -/
theorem directComputed_posterior_eq (hJ : J ≠ 0) (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ)
    (hς : Predictor.hullTotalWeight s h (t : ℂ) ≠ 0) :
    Channel.posterior prior t ((Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t)) =
      positiveWeightMeasure (Channel.posterior prior s z)
        (fun y => (retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
          (directComputedAuxPoint J h Cstar ρ z mhat d) (hullWeightsAt J s h Cstar ρ q (t : ℂ))
          (Predictor.hullEulerOffset s h (t : ℂ)) y).re) := by
  have hp := directComputed_param_real prior J s h z mhat d q t
  have hL : retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) (hullWeightsAt J s h Cstar ρ q (t : ℂ))
      (Predictor.hullEulerOffset s h (t : ℂ)) =
      channelComplexTiltDensity prior s z
        ((t : ℂ) - (s : ℂ),
          directComputedDisplacement J s h q d (mhat - Channel.posteriorMean prior s z) (t : ℂ)) :=
    (directComputedDensity_eq_likelihood prior hJ s hh hC hρ q (t : ℂ) hς z mhat d).symm
  have hpost := posterior_channelComplexTiltDensity_real prior s (t - s) z
    ((Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) -
      Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t)
  have hpt : channelEulerPoint prior s (t - s) z
      ((Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) -
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t) =
      (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) := by
    unfold channelEulerPoint Predictor.directEulerCurve
    abel
  rw [hpt, show s + (t - s) = t by ring] at hpost
  rw [hpost, ← hp, ← hL]

end Real

end SqrtDiffusion.Posterior
