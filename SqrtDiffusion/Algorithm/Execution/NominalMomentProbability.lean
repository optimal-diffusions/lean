import SqrtDiffusion.Algorithm.Execution.NominalMomentEvent

/-! # Fixed-time nominal-moment failure probability

The analytical Markov estimate is reused from `PosteriorThetaConditional`.
The event here is the strict failure of the genuine posterior certificate. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem nominalMoment_bad_real_le {u δ : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2) (p : ℝ) :
    (Channel.outputLaw prior u).real {x | NominalMomentBad prior u x
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)} ≤
      Real.exp (-p) := by
  refine (measureReal_mono ?_).trans (Channel.posteriorThetaExponentialMoment_markov prior hδ hu p)
  intro x hx
  exact (nominalMomentBad_iff prior _ _ _ |>.mp hx).le

theorem nominalMoment_bad_measure_le {u δ : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2) (p : ℝ) :
    Channel.outputLaw prior u {x | NominalMomentBad prior u x
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  have h := ENNReal.ofReal_le_ofReal (nominalMoment_bad_real_le prior hδ hu p)
  rw [ofReal_measureReal (measure_ne_top _ _)] at h
  exact h

theorem nominalMoment_bad_measure_le_min {u δ : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2) (p : ℝ) :
    Channel.outputLaw prior u {x | NominalMomentBad prior u x
      (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)} ≤
      min 1 (ENNReal.ofReal (Real.exp (-p))) :=
  le_min (prob_le_one) (nominalMoment_bad_measure_le prior hδ hu p)

theorem nominalMoment_source_bad_measure_le {u δ dstar p : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar)
    (hp : 0 ≤ p) :
    Channel.outputLaw prior u {x | NominalMomentBad prior u x (16 * (dstar + p))} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  refine (measure_mono ?_).trans (nominalMoment_bad_measure_le prior hδ hu p)
  intro x hx
  exact nominalMomentBad_antitone prior (by linarith) hx

theorem nominalMoment_source_bad_real_le {u δ dstar p : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2)
    (hd : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ dstar)
    (hp : 0 ≤ p) :
    (Channel.outputLaw prior u).real {x | NominalMomentBad prior u x (16 * (dstar + p))} ≤
      Real.exp (-p) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (nominalMoment_source_bad_measure_le prior hδ hu hd hp)
  simpa only [Measure.real, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

theorem nominalMoment_good_set {u δ : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ / 2) (p : ℝ) :
    ∃ S : Set (EuclideanSpace ℝ ι), MeasurableSet S ∧
      Sᶜ = {x | NominalMomentBad prior u x
        (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p)} ∧
      1 - Real.exp (-p) ≤ (Channel.outputLaw prior u).real S ∧
      ∀ x ∈ S, Posterior.PosteriorExpMoment prior u x (1 / 32)
        (16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p) := by
  let D := 16 * Channel.intrinsicDimension (Fintype.card ι) δ prior.support + p
  let B := {x | NominalMomentBad prior u x D}
  have hB : MeasurableSet B := measurableSet_nominalMomentBad_fixed prior u D
  refine ⟨Bᶜ, hB.compl, compl_compl B, ?_, ?_⟩
  · have he := measureReal_add_measureReal_compl (μ := Channel.outputLaw prior u) hB
    have hb := nominalMoment_bad_real_le prior hδ hu p
    rw [probReal_univ] at he
    change (Channel.outputLaw prior u).real B ≤ Real.exp (-p) at hb
    linarith
  · intro x hx
    exact (nominalMoment_good_iff prior u D x).mp hx

end SqrtDiffusion.Algorithm.Execution
