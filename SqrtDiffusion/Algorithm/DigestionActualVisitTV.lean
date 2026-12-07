import SqrtDiffusion.Algorithm.DigestionActualVisitError
import SqrtDiffusion.Algorithm.DigestionOneCoinTVScalar

/-! Appendix E.3's first error, for the literal masked-row sampler: TV to
the independently constructed clipped physical SDE before comparison
with the auxiliary reverse diffusion. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime

namespace SqrtDiffusion.Algorithm.Digestion

variable {d r : ℕ} {L : Type} [MeasurableSpace L]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Seed" => SqrtDiffusion.Simulation.OneCoin.Seed
local notation "seedLaw" => SqrtDiffusion.Simulation.OneCoin.seedLaw

def ReadyVisit.paidReadout (x : ReadyVisit d r L) (n : ℕ) (score : ℝ → V → V)
    (η R h : ℝ) (hh : 0 ≤ h) (v : L × Seed d n) : V :=
  (run score (visitAfterCache x.mesh x.weights x.cells (x.s v.1) (x.precision v.1)
    (x.z v.1) (x.cache v.1) (x.noise v.1) η R h hh v.2)).1

theorem ReadyVisit.paidReadout_measurable (x : ReadyVisit d r L) (n : ℕ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (η R h : ℝ) (hh : 0 ≤ h) :
    Measurable (x.paidReadout n score η R h hh) := by
  obtain ⟨hg,hf⟩ := x.guide_and_drift_measurable score hs η R h hh
  have heq := funext (fun v : L × Seed d n =>
    x.run_error_target_eq score η R h hh v.1 v.2)
  change x.paidReadout n score η R h hh =
      (fun v : L × Seed d n =>
        (run score (executeOracle d n (x.drift score η R v.1) η η h
          (x.gamma score η h hh v.1) v.2)).1.2.1) at heq
  rw [heq]
  exact measurable_oneCoinEndpoint n (x.drift score η R) score η η h
    (x.gamma score η h hh) hf hg

def ReadyVisit.paidKernel (x : ReadyVisit d r L) (n : ℕ)
    (score : ℝ → V → V) (η R h : ℝ) (hh : 0 ≤ h) : Kernel L V :=
  (Kernel.prod Kernel.id (Kernel.const L (seedLaw d n))).map
    (x.paidReadout n score η R h hh)

theorem ReadyVisit.paidKernel_isMarkov (x : ReadyVisit d r L) (n : ℕ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (η R h : ℝ) (hh : 0 ≤ h) : IsMarkovKernel (x.paidKernel n score η R h hh) := by
  unfold ReadyVisit.paidKernel
  exact Kernel.IsMarkovKernel.map _ (x.paidReadout_measurable n score hs η R h hh)

theorem ReadyVisit.paidKernel_apply (x : ReadyVisit d r L) (n : ℕ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (η R h : ℝ) (hh : 0 ≤ h) (l : L) :
    x.paidKernel n score η R h hh l =
      (seedLaw d n).map (fun w => x.paidReadout n score η R h hh (l,w)) := by
  have hf := x.paidReadout_measurable n score hs η R h hh
  rw [ReadyVisit.paidKernel, Kernel.map_apply _ hf, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left]
  rfl

variable [StandardBorelSpace L] [Nonempty L]

set_option maxHeartbeats 1600000 in
/-- Actual prescribed one-coin sampler with depth n ≥ 2ℓ, any genuine
measurable law of previous retained label, and no change to its tape. -/
theorem ReadyVisit.actual_endpoint_tv (x : ReadyVisit d r L) (n : ℕ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (η R h ell : ℝ) (hη : 0 < η) (hh : 0 < h) (hR : 0 ≤ R)
    (hℓ : 2 ≤ ell) (hn : 2*ell ≤ (n:ℝ))
    (μ : Measure L) [IsProbabilityMeasure μ]
    (hbudget : R^2*h/η*((n:ℝ)+1) ≤ 1/128) :
    let gamma := x.gamma score η h hh.le
    let f := fun l u y => (run score (x.drift score η R l u y)).1
    let hg := (x.guide_and_drift_measurable score hs η R h hh.le).1
    let hf := (x.guide_and_drift_measurable score hs η R h hh.le).2
    let hfb := fun l u y (_ : u ∈ Icc 0 h) => x.drift_bound score η R hR l u y
    let Q := genTilt η (bdClock η h) R (reducedDrift η h gamma f)
      (bdClock_nonneg hη.le hh.le) hR (measurable_reducedDrift η h gamma f hg hf)
      (norm_reducedDrift_le hη.le hR gamma f hfb) μ
    let : IsProbabilityMeasure Q := isProbabilityMeasure_genTilt η (bdClock η h) R
      (reducedDrift η h gamma f) (bdClock_nonneg hη.le hh.le) hR
      (measurable_reducedDrift η h gamma f hg hf) (norm_reducedDrift_le hη.le hR gamma f hfb) μ
    let P := Q.map (fun v => PhysicalBlock.bdPhysState hη.le hh.le le_rfl gamma η v h)
    let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
      (PhysicalBlock.measurable_bdPhysState hη.le hh.le le_rfl hg η h).aemeasurable).mpr inferInstance
    let S := (μ.prod (seedLaw d n)).map (x.paidReadout n score η R h hh.le)
    let : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff
      (x.paidReadout_measurable n score hs η R h hh.le).aemeasurable).mpr inferInstance
    totalVariationDistance P S ≤ (2:ℝ)^(-ell) := by
  intro gamma f hg hf hfb Q hQ P hP S hS
  have hn2R : (2:ℝ) ≤ n := by linarith only [hℓ,hn]
  have hn2 : 2 ≤ n := by exact_mod_cast hn2R
  obtain ⟨hac,hi,hlog⟩ := x.actual_endpoint_renyi n (by omega) score hs η R h hη hh hR μ hbudget
  exact (oneCoin_totalVariation_of_renyi P S hn2 hac hi hlog).trans (oneCoin_depth_absorbs hℓ hn)

end SqrtDiffusion.Algorithm.Digestion
