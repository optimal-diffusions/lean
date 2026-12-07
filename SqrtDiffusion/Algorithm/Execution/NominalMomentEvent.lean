import SqrtDiffusion.Channel.PosteriorThetaConditional
import SqrtDiffusion.Posterior.HullInterpolation

/-! # Genuine nominal posterior exponential-moment events

This bridge reuses the every-point integrability already proved by the channel
analysis. Its bad event is the literal failure of `PosteriorExpMoment`, including
the integrability conjunct; equality at the threshold is good. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem channelExpMomentStatistic_eq_theta (u : ℝ) (x y : EuclideanSpace ℝ ι) :
    Posterior.channelExpMomentStatistic prior u x y = Channel.posteriorTheta prior u x y := rfl

theorem integrable_nominalMomentExp (u : ℝ) (x : EuclideanSpace ℝ ι) :
    Integrable (fun y => Real.exp ((1 / 32 : ℝ) *
      Posterior.channelExpMomentStatistic prior u x y)) (Channel.posterior prior u x) :=
  Channel.integrable_posterior_theta_exp prior u x

theorem posteriorExpMoment_iff_conditional_le (u : ℝ) (x : EuclideanSpace ℝ ι) (D : ℝ) :
    Posterior.PosteriorExpMoment prior u x (1 / 32) D ↔
      Channel.posteriorThetaExponentialMoment prior u x ≤ Real.exp D := by
  change (Integrable _ _ ∧ _ ≤ _) ↔ _
  exact and_iff_right (integrable_nominalMomentExp prior u x)

/-- Literal failure of the existing integrability-bearing posterior certificate. -/
def NominalMomentBad (u : ℝ) (x : EuclideanSpace ℝ ι) (D : ℝ) : Prop :=
  ¬ Posterior.PosteriorExpMoment prior u x (1 / 32) D

theorem nominalMomentBad_iff (u : ℝ) (x : EuclideanSpace ℝ ι) (D : ℝ) :
    NominalMomentBad prior u x D ↔
      Real.exp D < Channel.posteriorThetaExponentialMoment prior u x := by
  rw [NominalMomentBad, posteriorExpMoment_iff_conditional_le, not_le]

theorem nominalMoment_lintegral (u : ℝ) (x : EuclideanSpace ℝ ι) :
    (∫⁻ y, ENNReal.ofReal (Real.exp ((1 / 32 : ℝ) *
      Posterior.channelExpMomentStatistic prior u x y)) ∂Channel.posterior prior u x) =
      ENNReal.ofReal (Channel.posteriorThetaExponentialMoment prior u x) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_nominalMomentExp prior u x)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm

theorem nominalMoment_lintegral_ne_top (u : ℝ) (x : EuclideanSpace ℝ ι) :
    (∫⁻ y, ENNReal.ofReal (Real.exp ((1 / 32 : ℝ) *
      Posterior.channelExpMomentStatistic prior u x y)) ∂Channel.posterior prior u x) ≠ ∞ := by
  rw [nominalMoment_lintegral]
  exact ENNReal.ofReal_ne_top

theorem measurableSet_nominalMomentBad :
    MeasurableSet {q : (ℝ × EuclideanSpace ℝ ι) × ℝ |
      NominalMomentBad prior q.1.1 q.1.2 q.2} := by
  simp_rw [nominalMomentBad_iff]
  exact measurableSet_lt measurable_snd.exp
    ((Channel.measurable_posteriorThetaExponentialMoment prior).comp measurable_fst)

theorem measurableSet_nominalMomentBad_history {H : Type*} [MeasurableSpace H]
    (u : H → ℝ) (x : H → EuclideanSpace ℝ ι) (D : H → ℝ)
    (hu : Measurable u) (hx : Measurable x) (hD : Measurable D) :
    MeasurableSet {h | NominalMomentBad prior (u h) (x h) (D h)} :=
  (hu.prodMk hx |>.prodMk hD) (measurableSet_nominalMomentBad prior)

theorem measurableSet_nominalMomentBad_fixed (u D : ℝ) :
    MeasurableSet {x | NominalMomentBad prior u x D} :=
  measurableSet_nominalMomentBad_history prior (fun _ => u) id (fun _ => D)
    measurable_const measurable_id measurable_const

theorem nominalMomentBad_antitone {u D D' : ℝ} {x : EuclideanSpace ℝ ι}
    (hD : D ≤ D') (h : NominalMomentBad prior u x D') : NominalMomentBad prior u x D := by
  rw [nominalMomentBad_iff] at h ⊢
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr hD) h

theorem nominalMoment_not_bad_of_eq {u D : ℝ} {x : EuclideanSpace ℝ ι}
    (h : Channel.posteriorThetaExponentialMoment prior u x = Real.exp D) :
    ¬ NominalMomentBad prior u x D := by
  rw [nominalMomentBad_iff, h]
  exact lt_irrefl _

theorem nominalMoment_good_iff (u D : ℝ) (x : EuclideanSpace ℝ ι) :
    x ∈ {x | NominalMomentBad prior u x D}ᶜ ↔
      Posterior.PosteriorExpMoment prior u x (1 / 32) D := by
  simp [NominalMomentBad]

theorem one_le_nominalMoment (u : ℝ) (x : EuclideanSpace ℝ ι) :
    1 ≤ Channel.posteriorThetaExponentialMoment prior u x := by
  have h := integral_mono (integrable_const (1 : ℝ))
    (Channel.integrable_posterior_theta_exp prior u x) (fun y =>
      Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)
        (Channel.posteriorTheta_nonneg prior u x y)))
  simpa only [Channel.posteriorThetaExponentialMoment, integral_const, probReal_univ, one_smul] using h

theorem nominalMomentBad_of_neg {u D : ℝ} (x : EuclideanSpace ℝ ι) (hD : D < 0) :
    NominalMomentBad prior u x D := by
  rw [nominalMomentBad_iff]
  exact (Real.exp_lt_one_iff.mpr hD).trans_le (one_le_nominalMoment prior u x)

end SqrtDiffusion.Algorithm.Execution
