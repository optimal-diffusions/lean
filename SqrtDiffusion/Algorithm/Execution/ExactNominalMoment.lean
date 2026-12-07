import SqrtDiffusion.Algorithm.Execution.NominalMomentHistory
import SqrtDiffusion.Parameters.Schedules

/-! # Source-parameter nominal posterior moment certificates

These fixed-time certificates retain the explicit support-intrinsic-dimension
hypothesis. Applying them to executed later nominal points still requires their
unnormalized pushforward domination; no full first-exception claim is made. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal

theorem nominalMoment_common_time (s : Parameters.Common) {u : ℝ} (hu : u ≤ s.uMax) :
    u ≤ -Real.log s.problem.delta / 2 := by
  calc
    u ≤ s.uMax := hu
    _ = -Real.log s.problem.delta / 2 := by unfold Parameters.Common.uMax; ring

variable (s : Parameters.Common)
variable (prior : Measure (EuclideanSpace ℝ (Fin s.problem.d))) [IsProbabilityMeasure prior]

theorem exactNominalMoment_measure_le {u p : ℝ} (hu : u ≤ s.uMax)
    (hd : Channel.intrinsicDimension s.problem.d s.problem.delta prior.support ≤ s.problem.dstar)
    (hp : 0 ≤ p) :
    Channel.outputLaw prior u {x | NominalMomentBad prior u x (16 * (s.problem.dstar + p))} ≤
      ENNReal.ofReal (Real.exp (-p)) := by
  apply nominalMoment_source_bad_measure_le prior s.problem.delta_pos
    (nominalMoment_common_time s hu) _ hp
  simpa only [Fintype.card_fin] using hd

theorem exactNominalMoment_certificate {u p : ℝ} (hu : u ≤ s.uMax)
    (hd : Channel.intrinsicDimension s.problem.d s.problem.delta prior.support ≤ s.problem.dstar)
    (hp : 0 ≤ p) :
    MeasurableSet {x | NominalMomentBad prior u x (16 * (s.problem.dstar + p))} ∧
      Channel.outputLaw prior u {x | NominalMomentBad prior u x (16 * (s.problem.dstar + p))} ≤
        ENNReal.ofReal (Real.exp (-p)) ∧
      ∀ x ∉ {x | NominalMomentBad prior u x (16 * (s.problem.dstar + p))},
        Posterior.PosteriorExpMoment prior u x (1 / 32) (16 * (s.problem.dstar + p)) := by
  refine ⟨measurableSet_nominalMomentBad_fixed prior u _,
    exactNominalMoment_measure_le s prior hu hd hp, ?_⟩
  intro x hx
  exact (nominalMoment_good_iff prior u _ x).mp hx

variable {H : Type*} [MeasurableSpace H]
variable (μ : Measure H) (z : H → EuclideanSpace ℝ (Fin s.problem.d)) (hz : Measurable z)
include hz

theorem exactNominalMoment_history_measure_le {u p K : ℝ} (hu : u ≤ s.uMax)
    (hd : Channel.intrinsicDimension s.problem.d s.problem.delta prior.support ≤ s.problem.dstar)
    (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) :
    μ {h | NominalMomentBad prior u (z h) (16 * (s.problem.dstar + p))} ≤
      min (μ Set.univ) (ENNReal.ofReal (K * Real.exp (-p))) := by
  apply nominalMoment_history_source_measure_le prior μ z hz s.problem.delta_pos
    (nominalMoment_common_time s hu) _ hp hK hdom
  simpa only [Fintype.card_fin] using hd

theorem exactNominalMoment_history_real_le [IsFiniteMeasure μ] {u p K : ℝ}
    (hu : u ≤ s.uMax)
    (hd : Channel.intrinsicDimension s.problem.d s.problem.delta prior.support ≤ s.problem.dstar)
    (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) :
    μ.real {h | NominalMomentBad prior u (z h) (16 * (s.problem.dstar + p))} ≤
      min (μ.real Set.univ) (K * Real.exp (-p)) := by
  apply nominalMoment_history_source_real_le prior μ z hz s.problem.delta_pos
    (nominalMoment_common_time s hu) _ hp hK hdom
  simpa only [Fintype.card_fin] using hd

theorem exactNominalMoment_history_certificate {u p K : ℝ} (hu : u ≤ s.uMax)
    (hd : Channel.intrinsicDimension s.problem.d s.problem.delta prior.support ≤ s.problem.dstar)
    (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hdom : μ.map z ≤ ENNReal.ofReal K • Channel.outputLaw prior u) :
    MeasurableSet {h | NominalMomentBad prior u (z h) (16 * (s.problem.dstar + p))} ∧
      μ {h | NominalMomentBad prior u (z h) (16 * (s.problem.dstar + p))} ≤
        min (μ Set.univ) (ENNReal.ofReal (K * Real.exp (-p))) ∧
      ∀ h ∉ {h | NominalMomentBad prior u (z h) (16 * (s.problem.dstar + p))},
        Posterior.PosteriorExpMoment prior u (z h) (1 / 32) (16 * (s.problem.dstar + p)) := by
  refine ⟨measurableSet_nominalMomentBad_history prior (fun _ => u) z (fun _ => _)
      measurable_const hz measurable_const,
    exactNominalMoment_history_measure_le s prior μ z hz hu hd hp hK hdom, ?_⟩
  intro h hh
  exact (nominalMoment_good_iff prior u _ (z h)).mp hh

end SqrtDiffusion.Algorithm.Execution
