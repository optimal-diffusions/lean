import SqrtDiffusion.Posterior.RetainedTrajectory.ComplexDomain
import SqrtDiffusion.Posterior.RetainedTrajectory.Jeffreys

/-!
# Complex-time moments of the retained hull: holomorphy and identification (N3c, part 2)

Retained analogues of `CoarseHullMoment`, `CoarseHullDensity` and `CoarseHullReal`.  For a
coefficient array `g` of an update on `I_ι = [a, b]` we define, on all of `ℂ`, through the
*entire* coefficient map `retainedTrajCCoeff`,

* `retainedTrajCCenteredMean u = E_s[H_u (Y_s - m_s)]` (normalized hull integral),
* `retainedTrajCField u = v_u · retainedTrajCCenteredMean u` (the offset `ζ_u`,
  `ζ_u = m_u(Z_u) - v_u m_s`, `v_u = e^{u-s}`),
* `retainedTrajCCovariance u = v_u² (E_s[H_u (Y_s-m_s)(Y_s-m_s)^T] - (E_s[H_u(Y_s-m_s)])^{⊗2})`
  (`C_u(Z_u)`),
* `retainedTrajCDensity u` (the likelihood `H_u`, pointwise in the signal) and
  `retainedTrajCMean u = v_u (m_s + centered mean)` (the continuation of `m_u(Z_u)`),

and prove: holomorphy on the genuine open domain `retainedTrajCOpen` (no non-vanishing premise is
hidden: the open set is derived from the convergence slab and the non-zero partition), the
identification with the complex Euler-tilt moments of `ChannelComplexTilt*` wherever `ς(u) ≠ 0`,
and the exact restriction to real times `t ∈ I_ι`: the field at `t` is the complexification of the
actual posterior-mean offset `m_t(Z^{[k+1]}_t) - v_t m_s` of the retained iterate.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (N : ℕ) (s h Cstar ρ a b : ℝ) (z : EuclideanSpace ℝ ι)
  (g : Fin (N + 1) → EuclideanSpace ℝ ι)

/-! ### Definitions -/

/-- The centered signal moment `E_s[H_u (Y_s - m_s)]` along the retained natural-parameter hull. -/
def retainedTrajCCenteredMean (u : ℂ) : EuclideanSpace ℂ ι :=
  normalizedHullIntegral (Channel.posterior prior s z)
    (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
    (trajStat prior s z (hullTestedTime s h) (retainedHullAuxPoint prior s h Cstar ρ z g))
    (retainedTrajCCoeff N s h Cstar ρ a b u)

/-- The centered score field `ζ_u = v_u E_s[H_u (Y_s - m_s)]` (`= m_u(Z_u) - e^{u-s} m_s`). -/
def retainedTrajCField (u : ℂ) : EuclideanSpace ℂ ι :=
  Complex.exp (u - (s : ℂ)) • retainedTrajCCenteredMean prior N s h Cstar ρ a b z g u

/-- The complex covariance `C_u(Z_u)`, with the genuine channel scaling `v_u²`. -/
def retainedTrajCCovariance (u : ℂ) (i j : ι) : ℂ :=
  Complex.exp (u - (s : ℂ)) ^ 2 *
    (normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => ((Channel.posteriorFluctuation prior s z y i *
        Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ))
      (trajStat prior s z (hullTestedTime s h) (retainedHullAuxPoint prior s h Cstar ρ z g))
      (retainedTrajCCoeff N s h Cstar ρ a b u) -
    retainedTrajCCenteredMean prior N s h Cstar ρ a b z g u i *
      retainedTrajCCenteredMean prior N s h Cstar ρ a b z g u j)

/-- The likelihood `H_u(y)` (pointwise in the signal) with the retained weights. -/
def retainedTrajCDensity (u : ℂ) (y : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp (hullExponent (retainedTrajCCoeff N s h Cstar ρ a b u)
    (trajStat prior s z (hullTestedTime s h) (retainedHullAuxPoint prior s h Cstar ρ z g)) y) /
  hullIntegral (Channel.posterior prior s z) (fun _ => (1 : ℂ))
    (trajStat prior s z (hullTestedTime s h) (retainedHullAuxPoint prior s h Cstar ρ z g))
    (retainedTrajCCoeff N s h Cstar ρ a b u)

/-- The continuation of the posterior mean `m_u(Z_u)`: `v_u (m_s + E_s[H_u (Y_s - m_s)])`. -/
def retainedTrajCMean (u : ℂ) : EuclideanSpace ℂ ι :=
  Complex.exp (u - (s : ℂ)) • (realEuclideanComplexification (Channel.posteriorMean prior s z) +
    retainedTrajCCenteredMean prior N s h Cstar ρ a b z g u)

/-! ### Holomorphy on the genuine open domain -/

theorem differentiableOn_retainedTrajCCenteredMean {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1 / 32) D) :
    DifferentiableOn ℂ (retainedTrajCCenteredMean prior N s h Cstar ρ a b z g)
      (retainedTrajCOpen prior N s h Cstar ρ a b z g) := by
  have hm : AEStronglyMeasurable (fun y => realEuclideanComplexification
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable
      (measurable_posteriorFluctuation (prior := prior) s z).aestronglyMeasurable
  exact (differentiableOn_actualHullMoment prior s z (hullTestedTime s h)
    (retainedHullAuxPoint prior s h Cstar ρ z g) hexp hm
    (fun y => by simpa only [LinearIsometry.norm_map] using
      norm_fluctuation_le_one_add_statistic prior s z y)).comp
      (differentiable_retainedTrajCCoeff N s h Cstar ρ a b).differentiableOn (fun _ ha => ha)

theorem differentiableOn_retainedTrajCField {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1 / 32) D) :
    DifferentiableOn ℂ (retainedTrajCField prior N s h Cstar ρ a b z g)
      (retainedTrajCOpen prior N s h Cstar ρ a b z g) :=
  ((Complex.differentiable_exp.comp (differentiable_id.sub_const (s : ℂ))).differentiableOn).smul
    (differentiableOn_retainedTrajCCenteredMean prior N s h Cstar ρ a b z g hexp)

theorem differentiableOn_retainedTrajCMean {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1 / 32) D) :
    DifferentiableOn ℂ (retainedTrajCMean prior N s h Cstar ρ a b z g)
      (retainedTrajCOpen prior N s h Cstar ρ a b z g) :=
  ((Complex.differentiable_exp.comp (differentiable_id.sub_const (s : ℂ))).differentiableOn).smul
    ((differentiableOn_const _).add
      (differentiableOn_retainedTrajCCenteredMean prior N s h Cstar ρ a b z g hexp))

theorem differentiableOn_retainedTrajCCovariance {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1 / 32) D) (i j : ι) :
    DifferentiableOn ℂ (fun u => retainedTrajCCovariance prior N s h Cstar ρ a b z g u i j)
      (retainedTrajCOpen prior N s h Cstar ρ a b z g) := by
  have hm : Measurable (fun y => ((Channel.posteriorFluctuation prior s z y i *
      Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ)) := by
    unfold Channel.posteriorFluctuation; fun_prop
  have hsecond := (differentiableOn_actualHullMoment prior s z (hullTestedTime s h)
    (retainedHullAuxPoint prior s h Cstar ρ z g) hexp hm.aestronglyMeasurable
    (fun y => norm_fluctuation_product_le_one_add_statistic prior s z y i j)).comp
      (differentiable_retainedTrajCCoeff N s h Cstar ρ a b).differentiableOn
      (fun _ (ha : _ ∈ retainedTrajCOpen prior N s h Cstar ρ a b z g) => ha)
  have hmean := differentiableOn_retainedTrajCCenteredMean prior N s h Cstar ρ a b z g hexp
  have hi := (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hmean
  have hj := (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp_differentiableOn hmean
  exact ((Complex.differentiable_exp.comp
    (differentiable_id.sub_const (s : ℂ))).pow 2).differentiableOn.mul (hsecond.sub (hi.mul hj))

theorem differentiableOn_retainedTrajCDensity {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1 / 32) D) (y : EuclideanSpace ℝ ι) :
    DifferentiableOn ℂ (fun u => retainedTrajCDensity prior N s h Cstar ρ a b z g u y)
      (retainedTrajCOpen prior N s h Cstar ρ a b z g) :=
  (differentiableOn_actualHullDensity prior s z (hullTestedTime s h)
    (retainedHullAuxPoint prior s h Cstar ρ z g) hexp y).comp
    (differentiable_retainedTrajCCoeff N s h Cstar ρ a b).differentiableOn (fun _ hu => hu)

/-! ### Identification with the complex Euler-tilt moments -/

/-- Cancellation of the centering constants identifies the normalized hull moments with the complex
Euler-tilt moments of `ν_{s,z}` at `(u - s, ω_u ∑ g_r T_r(x_ι(u)))`, wherever `ς(u) ≠ 0`. -/
theorem retainedTrajCMoment_eq_channelNormalized {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (V : EuclideanSpace ℝ ι → E)
    (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    normalizedHullIntegral (Channel.posterior prior s z) V
      (trajStat prior s z (hullTestedTime s h) (retainedHullAuxPoint prior s h Cstar ρ z g))
      (retainedTrajCCoeff N s h Cstar ρ a b u) =
    eulerTiltNormalizedMoment (Channel.posterior prior s z)
      (Channel.posteriorFluctuation prior s z) (z - Channel.posteriorMean prior s z) V
      (u - (s : ℂ), retainedHullDisplacement s a b g u) := by
  rw [retainedTrajCCoeff_eq]
  have he := retainedHullLikelihood_eq prior (N := N) s hh hC hρ a b u hς z g
  have hi := congrArg (fun H => ∫ y, H y • V y ∂Channel.posterior prior s z) he
  simpa only [hullLikelihood, channelComplexTiltDensity, integral_normalizedDensity_smul,
    normalizedHullIntegral, hullIntegral, partition, smul_eq_mul, mul_one,
    eulerTiltNormalizedMoment, eulerTiltWeightedIntegral, eulerTiltPartitionIntegral,
    channelComplexTiltExponent] using hi

theorem retainedTrajCCenteredMean_eq_channel (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    retainedTrajCCenteredMean prior N s h Cstar ρ a b z g u =
      channelComplexTiltCenteredMean prior s z
        (u - (s : ℂ), retainedHullDisplacement s a b g u) :=
  retainedTrajCMoment_eq_channelNormalized prior N s h Cstar ρ a b z g _ hh hC hρ u hς

theorem retainedTrajCCovariance_eq_channel (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    retainedTrajCCovariance prior N s h Cstar ρ a b z g u =
      channelComplexTiltCovariance prior s z (u - (s : ℂ), retainedHullDisplacement s a b g u) := by
  funext i j
  unfold retainedTrajCCovariance channelComplexTiltCovariance
  rw [retainedTrajCCenteredMean_eq_channel prior N s h Cstar ρ a b z g hh hC hρ u hς]
  congr 2
  exact retainedTrajCMoment_eq_channelNormalized prior N s h Cstar ρ a b z g _ hh hC hρ u hς

theorem retainedTrajCDensity_eq_channel (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    retainedTrajCDensity prior N s h Cstar ρ a b z g u =
      channelComplexTiltDensity prior s z (u - (s : ℂ), retainedHullDisplacement s a b g u) := by
  unfold retainedTrajCDensity
  rw [retainedTrajCCoeff_eq]
  have he := retainedHullLikelihood_eq prior (N := N) s hh hC hρ a b u hς z g
  convert he using 1
  funext y
  simp only [hullLikelihood, normalizedDensity, partition, hullIntegral, smul_eq_mul, mul_one]

theorem retainedTrajCMean_eq_channel (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u ≠ 0) :
    retainedTrajCMean prior N s h Cstar ρ a b z g u =
      channelComplexTiltMean prior s z (u - (s : ℂ), retainedHullDisplacement s a b g u) := by
  unfold retainedTrajCMean channelComplexTiltMean
  rw [retainedTrajCCenteredMean_eq_channel prior N s h Cstar ρ a b z g hh hC hρ u hς]

/-! ### Restriction to real times -/

section Real

variable {M : ℕ} {hN : 0 < N} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)
  {i : Fin M} {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ} {t : ℝ}

include hm in
/-- **Real restriction of the field.**  At a real time `t ∈ I_ι`, the continuation `ζ_t` of the
retained hull (coefficients `g = g_{ι,·}^{[k]}` of the update `k`, exact cache `m_s(z)`, arbitrary
field `F`) is the complexification of the actual posterior-mean offset of the iterate,
`m_t(Z^{[k+1]}_t) - e^{t-s} m_s(z)`. -/
theorem retainedTrajCField_real (hh : 0 < h) (hC : 0 < Cstar) (hρ : 0 < ρ)
    (hu : t ∈ Icc (x i.castSucc) (x i.succ)) :
    retainedTrajCField prior N s h Cstar ρ (x i.castSucc) (x i.succ) z
        (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i) (t : ℂ) =
      realEuclideanComplexification
        (Channel.posteriorMean prior t (retainedTrajIterate prior hN s x z F k t) -
          Real.exp (t - s) • Channel.posteriorMean prior s z) := by
  obtain ⟨hst, -⟩ := retainedTraj_time_bounds hm hu
  have hς : Predictor.hullTotalWeight s h (t : ℂ) ≠ 0 :=
    Predictor.retainedHull_totalWeight_ne_zero_of_real hh hst
  have hp := retainedTraj_param_eq prior (N := N) (hN := hN) (z := z) (F := F) (k := k) hm hu
  have he := retainedTrajCCenteredMean_eq_channel prior N s h Cstar ρ (x i.castSucc) (x i.succ) z
    (retainedHullCoefficients hN s x (Channel.posteriorMean prior s z) F z k i) hh hC hρ (t : ℂ) hς
  have hmean := channelComplexTiltMean_real prior s (t - s) z
    (retainedTrajIterate prior hN s x z F k t -
      Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t)
  have hpt : channelEulerPoint prior s (t - s) z
      (retainedTrajIterate prior hN s x z F k t -
        Predictor.directEulerCurve s z (Channel.posteriorMean prior s z) t) =
      retainedTrajIterate prior hN s x z F k t := by
    unfold channelEulerPoint Predictor.directEulerCurve
    abel
  rw [hpt, show s + (t - s) = t by ring] at hmean
  rw [retainedTrajCField, he, hp]
  rw [map_sub, map_smul, ← hmean]
  unfold channelComplexTiltMean channelComplexRealParameter
  simp only [Complex.ofReal_sub, smul_add]
  have heR : Complex.exp ((t : ℂ) - (s : ℂ)) •
      realEuclideanComplexification (Channel.posteriorMean prior s z) =
      Real.exp (t - s) • realEuclideanComplexification (Channel.posteriorMean prior s z) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_exp]
    ext i
    simp
  rw [heR]
  module

end Real

end SqrtDiffusion.Posterior
