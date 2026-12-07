import SqrtDiffusion.Predictor.NovemberStartingCapsBridge
import SqrtDiffusion.Channel.PosteriorThetaConditional

/-! The existing intrinsic-dimension Gaussian channel moment supplies a
measurable, high-probability start set for the source caps. The coarser
Frobenius gate is only a restriction of this set; its probability is not
estimated here. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Literal manuscript starting set: P1 and the initial Frobenius cap
at this (deterministic) level. P1's exponential is integrable at every
point at the channel constant `1/32`. -/
def picardSourceStartingSet (s K F : ℝ) : Set E :=
  {z | Channel.posteriorThetaExponentialMoment prior s z ≤ Real.exp K ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F}

theorem measurableSet_picardSourceStartingSet (s K F : ℝ) :
    MeasurableSet (picardSourceStartingSet prior s K F) := by
  have hm := (Channel.measurable_posteriorThetaExponentialMoment prior).comp
    ((measurable_const (a := s)).prodMk (measurable_id (α := E)))
  change Measurable (Channel.posteriorThetaExponentialMoment prior s) at hm
  have hC := (Channel.measurable_posteriorCovariance prior).comp
    ((measurable_const (a := s)).prodMk (measurable_id (α := E)))
  change Measurable (fun z : E => Channel.posteriorCovariance prior s z) at hC
  have he (i j : ι) : Measurable (fun z : E => channelCovarianceMatrix prior s z i j) := by
    have h : Continuous (fun A : E →L[ℝ] E =>
      inner ℝ (A (EuclideanSpace.basisFun ι ℝ i)) (EuclideanSpace.basisFun ι ℝ j)) := by fun_prop
    exact h.measurable.comp hC
  have hF : Measurable (fun z : E => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))) := by
    apply Real.continuous_sqrt.measurable.comp
    unfold frobeniusSq
    exact Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => (he i j).pow_const 2
  exact (measurableSet_le hm measurable_const).inter (measurableSet_le hF measurable_const)

/-- Direct source of the `hInitCaps` input of the retained-exclusion
theorem for the exact, measurable set, allowing equality at each threshold. -/
theorem picardStartingCaps_on_sourceStartingSet (s : ℝ) {K F : ℝ} (hK : 1 ≤ K) :
    ∀ z ∈ picardSourceStartingSet prior s K F,
      PicardStartingCaps prior s z (1/32) (32*K) F (160*K) := by
  intro z hz
  obtain ⟨hP, hF⟩ := hz
  exact picardStartingCaps_of_sourceMoment prior s z (by norm_num) hK
    (Channel.integrable_posterior_theta_exp prior s z) hP hF
    (by linarith) (by apply le_of_eq; ring) (by apply le_of_eq; ring)

/-- Intersecting the source starting set with a sharper Frobenius threshold
adds no loss to the probability of P1 failure *inside* the allowed gate. -/
theorem measure_frobeniusGate_diff_sourceStartingSet_le {s δ : ℝ} (hδ : 0 < δ)
    (hs : s ≤ -Real.log δ / 2) (p F : ℝ) :
    let K := 16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p
    (Channel.outputLaw prior s).real
      ({z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F} \
        picardSourceStartingSet prior s K F) ≤ Real.exp (-p) := by
  dsimp only
  apply (measureReal_mono ?_).trans (Channel.posteriorThetaExponentialMoment_markov prior hδ hs p)
  intro z hz
  change Real.exp _ ≤ Channel.posteriorThetaExponentialMoment prior s z
  by_contra! h
  exact hz.2 ⟨h.le, hz.1⟩

/-- On one measurable starting set, before any level choice, P1 yields all
finite-iteration caps at the finest radius `32*K`. A coarse selector
upper bound `F` on the same start gives `min F (32*K)` instead.
The only exceptional probability is that of the genuine source moment. -/
theorem exists_picardStartingCaps_good_set {s δ : ℝ} (hδ : 0 < δ)
    (hs : s ≤ -Real.log δ / 2) (p : ℝ) :
    let K := max 1 (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)
    ∃ S : Set E, MeasurableSet S ∧ 1 - Real.exp (-p) ≤ (Channel.outputLaw prior s).real S ∧
      ∀ z ∈ S, PicardStartingCaps prior s z (1/32) (32*K) (32*K) (160*K) ∧
        ∀ F, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F →
          PicardStartingCaps prior s z (1/32) (32*K) (min F (32*K)) (160*K) := by
  let K := max 1 (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨S, hS, hmass, hgood⟩ := Channel.exists_posteriorTheta_exponential_good_set
    prior hδ hs p
  refine ⟨S, hS, hmass, ?_⟩
  intro z hz
  obtain ⟨hi, hbound⟩ := hgood z hz
  have hP1 : (∫ x, Real.exp ((1/32 : ℝ) * channelComplexTiltStatistic prior s z x)
      ∂Channel.posterior prior s z) ≤ Real.exp K :=
    hbound.trans (Real.exp_le_exp.mpr (le_max_right _ _))
  have hFine : K / (1/32 : ℝ) ≤ 32*K := by apply le_of_eq; ring
  have hLog : K ≤ 32*K := by linarith
  have hFourth : 5 * (K / (1/32 : ℝ)) ≤ 160*K := by apply le_of_eq; ring
  have hcap := picardStartingCaps_of_sourceMoment_fine prior s z (by norm_num) hK hi hP1
    hFine hLog hFine hFourth
  refine ⟨hcap, ?_⟩
  intro F hF
  exact picardStartingCaps_of_sourceMoment prior s z (by norm_num) hK hi hP1
    (le_min hF hcap.frob) hLog hFine hFourth

end SqrtDiffusion.Predictor.NovemberCausal
