import SqrtDiffusion.Probability.ConditionalRenyiCoarsening
import SqrtDiffusion.Algorithm.Execution.CorrectorPrefixOneCoinRenyi
import SqrtDiffusion.Simulation.NestedOneCoinKernel
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Diffusion
open Brownian
variable {a b : ℝ} {H : Type*} [MeasurableSpace H] {d n : ℕ}
/-- Finite observations retain the complete original label, including the cache. -/
def scaledPrefixSummary (cut : Icc a b) (σ : ℝ) (times : Fin n → Icc a cut.val)
    (v : H × VectorPath a cut.val (Fin d)) : H × (Fin n → EuclideanSpace ℝ (Fin d)) :=
  (v.1,fun i => σ • v.2 (times i))
theorem measurable_scaledPrefixSummary (cut : Icc a b) (σ : ℝ)
    (times : Fin n → Icc a cut.val) :
    Measurable (scaledPrefixSummary (H := H) (d := d) cut σ times) := by
  exact measurable_fst.prodMk (Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval (times i)).comp measurable_snd).const_smul σ)
omit [MeasurableSpace H] in
theorem scaledPrefixSummary_comp (cut : Icc a b) (σ : ℝ)
    (times : Fin n → Icc a cut.val) :
    scaledPrefixSummary (H := H) (d := d) cut σ times ∘ prefixObservation cut =
      fun v : H × VectorPath a b (Fin d) =>
        (v.1,fun i => σ • v.2 ⟨(times i).val,(times i).property.1,
          (times i).property.2.trans cut.property.2⟩) := rfl
end SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
variable (cut : Icc 0 (correctorClock eta h))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) (Fin d)) (prefixObservation cut) Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := (Fin d)) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

/-- The true endpoint conditioned on finitely many observed states satisfies the
local bound against the literal parameterized one-coin kernel. -/
theorem finiteObservedEndpoint_oneCoin_renyi_bound
    {n : ℕ} (times : Fin n → Icc 0 cut.val) (j : Fin n)
    (hj : (times j).val = cut.val)
    (t : Icc cut.val (correctorClock eta h)) (ht : cut.val < t.val)
    (p : ℝ) (hporder : 2 ≤ p)
    (hrp : R^2*(t.val-cut.val)/eta*p ≤ 1/50)
    (hsmall : (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128) (M : ℕ) :
    let summary := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
    let obs := summary ∘ prefixObservation cut
    let endpoint := fun v : Ω => Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t)
    let K := correctorKernel d M hJ s h eta R z m stored score
      (Prod.fst : H × (Fin n → E) → H) (fun _ => cut.val)
      (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        8*((1/2:ℝ)^M)^2+8*(2:ℝ)^(-p-2) := by
  let summary := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
  let endpoint := fun v : Ω => Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t)
  let K := correctorKernel d M hJ s h eta R z m stored score
    (Prod.fst : H × (Fin n → E) → H) (fun _ => cut.val)
    (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
  have hx : Measurable (fun v : H × (Fin n → E) => v.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  let : IsMarkovKernel K := correctorKernel_isMarkov d M hJ s h eta R z m stored score
    Prod.fst (fun _ => cut.val) (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
    hz hm hp hscore measurable_fst measurable_const measurable_const hx
  have heval : Measurable (fun path : VectorPath 0 (correctorClock eta h) (Fin d) =>
      Real.sqrt (2*eta) • path (prefixFutureTime cut t)) :=
    (ContinuousMap.measurable_eval (prefixFutureTime cut t)).const_smul (Real.sqrt (2*eta))
  apply condDistrib_coarsen_renyi_le Q (prefixObservation cut) endpoint summary
    (measurable_prefixObservation cut) (heval.comp measurable_snd)
    (measurable_scaledPrefixSummary cut (Real.sqrt (2*eta)) times) K _
  filter_upwards [prefixEndpoint_oneCoin_renyi_bound hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ cut,
    condDistrib_comp (μ := Q) (measurable_prefixObservation cut).aemeasurable
      measurable_snd.aemeasurable heval] with label hlocal he
  have hb := hlocal t ht p hporder hrp hsmall M
  have htime : times j = ⟨cut.val,cut.property.1,le_rfl⟩ := Subtype.ext hj
  have hKrow := correctorKernel_apply d M hJ s h eta R z m stored score
    Prod.fst (fun _ => cut.val) (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
    hz hm hp hscore measurable_fst measurable_const measurable_const hx (summary label)
  change K (summary label) = _ at hKrow
  change (condDistrib endpoint (prefixObservation cut) Q) label = _ at he
  rw [hKrow,he,Kernel.map_apply _ heval]
  unfold cutStateDrift at hb
  simpa only [summary,scaledPrefixSummary,htime] using hb
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
