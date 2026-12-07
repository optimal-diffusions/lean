import SqrtDiffusion.Algorithm.Execution.CorrectorPrefixSignedDensity
import SqrtDiffusion.Simulation.NestedOneCoinRenyi

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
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

set_option maxHeartbeats 800000 in
/-- Local simulator divergence under the actual prefix law. Every retained
prefix uses its observed current state and its literal shifted state drift. -/
theorem prefixEndpoint_oneCoin_renyi_bound :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (correctorClock eta h),
      cut.val < t.val → ∀ p : ℝ, 2 ≤ p →
      R^2*(t.val-cut.val)/eta*p ≤ 1/50 →
      (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128 → ∀ M : ℕ,
      let P := (κ label).map (fun path => Real.sqrt (2*eta) • path (prefixFutureTime cut t))
      let K := outputLaw d M (cutStateDrift hJ s h eta R z m stored score cut.val label.1)
        eta (t.val-cut.val) (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩)
      P ≪ K ∧ Integrable (fun y => ((P.rnDeriv K y).toReal)^2) K ∧
        Real.log (∫ y, ((P.rnDeriv K y).toReal)^2 ∂K) ≤
          8*((1/2:ℝ)^M)^2+8*(2:ℝ)^(-p-2) := by
  filter_upwards [prefixSignedStateDensity_properties hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut]
    with label hlabel
  intro t ht p hporder hrp hsmall M
  let P := (κ label).map (fun path => Real.sqrt (2*eta) • path (prefixFutureTime cut t))
  have hPmeas : Measurable (fun path : VectorPath 0 (correctorClock eta h) (Fin d) =>
      Real.sqrt (2*eta) • path (prefixFutureTime cut t)) :=
    (ContinuousMap.measurable_eval (prefixFutureTime cut t)).const_smul (Real.sqrt (2*eta))
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hPmeas.aemeasurable).mpr inferInstance
  let D' := cutStateDrift hJ s h eta R z m stored score cut.val label.1
  have hmD : Measurable (Function.uncurry D') :=
    (measurable_cutStateDrift hJ s h eta R z m stored score hz hm hp hscore).comp
      (((measurable_const.prodMk measurable_const).prodMk measurable_fst).prodMk measurable_snd)
  have hg : Measurable (fun q : Icc (0:ℝ) (eta*(t.val-cut.val)) × E =>
      eta⁻¹ • D' (q.1.val/eta) q.2) :=
    Measurable.comp (g := Function.uncurry (cutForwardDrift hJ s h eta R z m stored score cut.val label.1))
      (f := fun q : Icc (0:ℝ) (eta*(t.val-cut.val)) × E => (q.1.val,q.2))
      ((measurable_cutForwardDrift hJ s h eta R z m stored score hz hm hp hscore).comp
        (((measurable_const.prodMk measurable_const).prodMk measurable_fst).prodMk measurable_snd))
      (measurable_fst.subtype_val.prodMk measurable_snd)
  have hρ := hlabel t ht hsmall
  exact signedDensity_to_output_renyi_bound d D' hmD eta (t.val-cut.val) p R heta (sub_pos.mpr ht) hporder hR
    (fun u _ y => norm_cutStateDrift_le hJ s h eta R z m stored score heta hR cut.val label.1 u y)
    hrp hsmall (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) M hg
    (fun u _ y => norm_cutForwardDrift_le hJ s h eta R z m stored score heta hR cut.val label.1 u y)
    P hρ.2.2.1 hρ.2.1 hρ.2.2.2.symm
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
