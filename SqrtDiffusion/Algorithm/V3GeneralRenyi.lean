import SqrtDiffusion.Algorithm.V3GeneralPrefixDensity
import SqrtDiffusion.Algorithm.Execution.CorrectorTypedEndpointRenyi

/-! # Order-two Renyi bounds between the tilt and the one-coin subdivision sampler

For an arbitrary bounded jointly measurable drift `D` and horizon `Hc`: the local bound of
the one-coin kernel against the prefix-conditional law of the tilt, its coarsening to finitely
many observations, and the composition along the equal-step grid.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
variable (cut : Icc 0 (Hc))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (Hc) (Fin d)) (prefixObservation cut) Q
local notation "Y" => genBaseline (H := H) (ι := (Fin d)) eta Hc
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

set_option maxHeartbeats 800000 in
/-- Local simulator divergence under the actual prefix law. Every retained
prefix uses its observed current state and its literal shifted state drift. -/
theorem prefixEndpoint_oneCoin_renyi_bound :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (Hc),
      cut.val < t.val → ∀ p : ℝ, 2 ≤ p →
      R^2*(t.val-cut.val)/eta*p ≤ 1/50 →
      (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128 → ∀ M : ℕ,
      let P := (κ label).map (fun path => Real.sqrt (2*eta) • path (prefixFutureTime cut t))
      let K := outputLaw d M (cutStateDrift D cut.val label.1)
        eta (t.val-cut.val) (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩)
      P ≪ K ∧ Integrable (fun y => ((P.rnDeriv K y).toReal)^2) K ∧
        Real.log (∫ y, ((P.rnDeriv K y).toReal)^2 ∂K) ≤
          8*((1/2:ℝ)^M)^2+8*(2:ℝ)^(-p-2) := by
  filter_upwards [prefixSignedStateDensity_properties eta Hc R D heta hHc hR hDm hDb μ cut]
    with label hlabel
  intro t ht p hporder hrp hsmall M
  let P := (κ label).map (fun path => Real.sqrt (2*eta) • path (prefixFutureTime cut t))
  have hPmeas : Measurable (fun path : VectorPath 0 (Hc) (Fin d) =>
      Real.sqrt (2*eta) • path (prefixFutureTime cut t)) :=
    (ContinuousMap.measurable_eval (prefixFutureTime cut t)).const_smul (Real.sqrt (2*eta))
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hPmeas.aemeasurable).mpr inferInstance
  let D' := cutStateDrift D cut.val label.1
  have hmD : Measurable (Function.uncurry D') :=
    (measurable_cutStateDrift D hDm).comp
      (((measurable_const.prodMk measurable_const).prodMk measurable_fst).prodMk measurable_snd)
  have hg : Measurable (fun q : Icc (0:ℝ) (eta*(t.val-cut.val)) × E =>
      eta⁻¹ • D' (q.1.val/eta) q.2) :=
    Measurable.comp (g := Function.uncurry (cutForwardDrift eta D cut.val label.1))
      (f := fun q : Icc (0:ℝ) (eta*(t.val-cut.val)) × E => (q.1.val,q.2))
      ((measurable_cutForwardDrift eta D hDm).comp
        (((measurable_const.prodMk measurable_const).prodMk measurable_fst).prodMk measurable_snd))
      (measurable_fst.subtype_val.prodMk measurable_snd)
  have hρ := hlabel t ht hsmall
  exact signedDensity_to_output_renyi_bound d D' hmD eta (t.val-cut.val) p R heta (sub_pos.mpr ht) hporder hR
    (fun u _ y => norm_cutStateDrift_le R D hDb cut.val label.1 u y)
    hrp hsmall (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) M hg
    (fun u _ y => norm_cutForwardDrift_le eta R D heta hDb cut.val label.1 u y)
    P hρ.2.2.1 hρ.2.1 hρ.2.2.2.symm
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
variable (cut : Icc 0 (Hc))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (Hc) (Fin d)) (prefixObservation cut) Q
local notation "Y" => genBaseline (H := H) (ι := (Fin d)) eta Hc
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

/-- The true endpoint conditioned on finitely many observed states satisfies the
local bound against the literal parameterized one-coin kernel. -/
theorem finiteObservedEndpoint_oneCoin_renyi_bound
    {n : ℕ} (times : Fin n → Icc 0 cut.val) (j : Fin n)
    (hj : (times j).val = cut.val)
    (t : Icc cut.val (Hc)) (ht : cut.val < t.val)
    (p : ℝ) (hporder : 2 ≤ p)
    (hrp : R^2*(t.val-cut.val)/eta*p ≤ 1/50)
    (hsmall : (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128) (M : ℕ) :
    let summary := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
    let obs := summary ∘ prefixObservation cut
    let endpoint := fun v : Ω => Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t)
    let K := parameterizedKernel d M D eta
      (Prod.fst : H × (Fin n → E) → H) (fun _ => cut.val)
      (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        8*((1/2:ℝ)^M)^2+8*(2:ℝ)^(-p-2) := by
  let summary := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
  let endpoint := fun v : Ω => Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t)
  let K := parameterizedKernel d M D eta
    (Prod.fst : H × (Fin n → E) → H) (fun _ => cut.val)
    (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
  have hx : Measurable (fun v : H × (Fin n → E) => v.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  let : IsMarkovKernel K := parameterizedKernel_isMarkov d M D eta
    Prod.fst (fun _ => cut.val) (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
    hDm measurable_fst measurable_const measurable_const hx
  have heval : Measurable (fun path : VectorPath 0 (Hc) (Fin d) =>
      Real.sqrt (2*eta) • path (prefixFutureTime cut t)) :=
    (ContinuousMap.measurable_eval (prefixFutureTime cut t)).const_smul (Real.sqrt (2*eta))
  apply condDistrib_coarsen_renyi_le Q (prefixObservation cut) endpoint summary
    (measurable_prefixObservation cut) (heval.comp measurable_snd)
    (measurable_scaledPrefixSummary cut (Real.sqrt (2*eta)) times) K _
  filter_upwards [prefixEndpoint_oneCoin_renyi_bound eta Hc R D heta hHc hR hDm hDb μ cut,
    condDistrib_comp (μ := Q) (measurable_prefixObservation cut).aemeasurable
      measurable_snd.aemeasurable heval] with label hlocal he
  have hb := hlocal t ht p hporder hrp hsmall M
  have htime : times j = ⟨cut.val,cut.property.1,le_rfl⟩ := Subtype.ext hj
  have hKrow := parameterizedKernel_apply d M D eta
    Prod.fst (fun _ => cut.val) (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
    hDm measurable_fst measurable_const measurable_const hx (summary label)
  change K (summary label) = _ at hKrow
  change (condDistrib endpoint (prefixObservation cut) Q) label = _ at he
  rw [hKrow,he,Kernel.map_apply _ heval]
  unfold cutStateDrift at hb
  simpa only [summary,scaledPrefixSummary,htime] using hb
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
variable (cut : Icc 0 (Hc))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (Hc) (Fin d)) (prefixObservation cut) Q
local notation "Y" => genBaseline (H := H) (ι := (Fin d)) eta Hc
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

theorem finiteObservedState_stepKernel_renyi_bound
    {n : ℕ} (times : Fin n → Icc 0 cut.val) (j : Fin n)
    (hj : (times j).val = cut.val)
    (t : Icc cut.val (Hc)) (ht : cut.val < t.val)
    (p : ℝ) (hporder : 2 ≤ p)
    (hrp : R^2*(t.val-cut.val)/eta*p ≤ 1/50)
    (hsmall : (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128) (M : ℕ) :
    let summary := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
    let obs := summary ∘ prefixObservation cut
    let endpoint := fun v : Ω => ((v.1,t.val),Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t))
    let K := fun a : H × (Fin n → E) =>
      subdivisionStepKernel d M D eta (fun _ => t.val-cut.val) ((a.1,cut.val),a.2 j)
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        8*((1/2:ℝ)^M)^2+8*(2:ℝ)^(-p-2) := by
  let summary := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
  let obs := summary ∘ prefixObservation cut
  let endpoint := fun v : Ω => Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t)
  let g := fun a : H × (Fin n → E) => (a.1,t.val)
  let K := parameterizedKernel d M D eta
    (Prod.fst : H × (Fin n → E) → H) (fun _ => cut.val)
    (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
  have hx : Measurable (fun v : H × (Fin n → E) => v.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  let : IsMarkovKernel K := parameterizedKernel_isMarkov d M D eta
    Prod.fst (fun _ => cut.val) (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
    hDm measurable_fst measurable_const measurable_const hx
  have hobs : Measurable obs := (measurable_scaledPrefixSummary cut (Real.sqrt (2*eta)) times).comp
    (measurable_prefixObservation cut)
  have hend : Measurable endpoint :=
    ((ContinuousMap.measurable_eval (prefixFutureTime cut t)).comp measurable_snd).const_smul (Real.sqrt (2*eta))
  have hg : Measurable g := measurable_fst.prodMk measurable_const
  have hret := condDistrib_retained_renyi_le Q obs endpoint g hobs hend hg K _
    (finiteObservedEndpoint_oneCoin_renyi_bound eta Hc R D heta hHc hR hDm hDb μ cut times j hj t ht p hporder hrp hsmall M)
  filter_upwards [hret] with a ha
  have he : subdivisionStepKernel d M D eta (fun _ => t.val-cut.val) ((a.1,cut.val),a.2 j) =
      (Kernel.prod (Kernel.deterministic g hg) K) a := by
    rw [subdivisionStepKernel_apply_output d M D eta (fun _ => t.val-cut.val)
      (hDm) measurable_const,
      Kernel.prod_apply,Kernel.deterministic_apply,Measure.dirac_prod]
    change _ = (K a).map (Prod.mk (g a))
    rw [show K a = _ from parameterizedKernel_apply d M D eta
      Prod.fst (fun _ => cut.val) (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
      hDm measurable_fst measurable_const measurable_const hx a]
    have hclock : cut.val + (t.val-cut.val) = t.val := by ring
    simp only [g,hclock]
  dsimp only at ha ⊢
  rw [← he] at ha
  simpa only [obs,summary,endpoint,g,scaledPrefixSummary,prefixObservation,Function.comp_def] using ha
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
/-- Law-side prescribed-grid instantiation, retaining the full label and all
observed states through the current cut. -/
theorem prescribedGridState_stepKernel_renyi_bound
    (C T p : ℝ) (hC : 128 ≤ C) (hT : 0 < T)
    (hTB : T ≤ Hc) (hporder : 2 ≤ p)
    (n : ℕ) (hn : n < subdivisionCount C R eta T p) :
    let k := subdivisionCount C R eta T p
    let hk : 0 < k := by
      have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
      exact_mod_cast H
    let cut := equalStepCut T (Hc) k n hk hn.le hT.le hTB
    let t := equalStepFuture T (Hc) k n hk hn hT.le hTB
    let times := equalStepPastTimes T (Hc) k n hk hn.le hT.le hTB
    let obs := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times ∘ prefixObservation cut
    let endpoint := fun v : Ω => ((v.1,t.val),Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t))
    let K := fun a : H × (Fin (n+1) → E) =>
      subdivisionStepKernel d (truncationDepth C p) (D)
        eta (fun _ => t.val-cut.val) ((a.1,cut.val),a.2 (Fin.last n))
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        8*((1/2:ℝ)^(truncationDepth C p))^2+8*(2:ℝ)^(-p-2) := by
  let k := subdivisionCount C R eta T p
  have hk : 0 < k := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
    exact_mod_cast H
  let cut := equalStepCut T (Hc) k n hk hn.le hT.le hTB
  let t := equalStepFuture T (Hc) k n hk hn hT.le hTB
  let times := equalStepPastTimes T (Hc) k n hk hn.le hT.le hTB
  have hgap : t.val-cut.val = T/(k:ℝ) := equalStepFuture_gap _ _ _ _ _ _ _ _
  have hg := subdivision_local_gates C R eta T p hC heta hT hporder
  have ht : cut.val < t.val := sub_pos.mp (by rw [hgap]; exact hg.1)
  exact finiteObservedState_stepKernel_renyi_bound eta Hc R D heta hHc hR hDm hDb μ cut times (Fin.last n) rfl t ht p hporder
    (by rw [hgap]; exact hg.2.1) (by rw [hgap]; exact hg.2.2) (truncationDepth C p)
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
theorem sourceGridState_stepKernel_renyi_bound
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T)
    (hTB : T ≤ Hc) (hε : 0 < ε) (hεhi : ε < 1/4)
    (n : ℕ) (hn : n < subdivisionCount C R eta T (sourceMomentOrder C R eta T ε)) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let hk : 0 < k := by
      have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
      exact_mod_cast H
    let cut := equalStepCut T (Hc) k n hk hn.le hT.le hTB
    let t := equalStepFuture T (Hc) k n hk hn hT.le hTB
    let times := equalStepPastTimes T (Hc) k n hk hn.le hT.le hTB
    let obs := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times ∘ prefixObservation cut
    let endpoint := fun v : Ω => ((v.1,t.val),Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t))
    let K := fun a : H × (Fin (n+1) → E) =>
      subdivisionStepKernel d (truncationDepth C p) (D)
        eta (fun _ => t.val-cut.val) ((a.1,cut.val),a.2 (Fin.last n))
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        ε^2/(k:ℝ) := by
  let p := sourceMomentOrder C R eta T ε
  let k := subdivisionCount C R eta T p
  have hporder : 2 ≤ p := sourceMomentOrder_two_le C R eta T ε hC heta hT hε hεhi
  have hk : 0 < (k:ℝ) := SqrtDiffusion.Simulation.driftSubdivisionCount_pos _ _ _ _
  have hbudget := source_accumulated_error C R eta T ε hC heta hT hε hεhi
  have hlocal := prescribedGridState_stepKernel_renyi_bound eta Hc R D heta hHc hR hDm hDb μ C T p (by linarith) hT hTB hporder n hn
  filter_upwards [hlocal] with v hv
  refine ⟨hv.1,hv.2.1,hv.2.2.trans ?_⟩
  apply (le_div_iff₀ hk).mpr
  simpa only [mul_comm] using hbudget
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
/-- The actual normalized bounded corrector retained grid law satisfies the full
prescribed error budget against its literal one-coin history law. -/
theorem sourceGridHistory_stepKernel_renyi_bound
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T)
    (hTB : T ≤ Hc) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let hk : 0 < k := by
      have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
      exact_mod_cast H
    let state := equalStepPathState (H := H) (d := d) (Real.sqrt (2*eta)) T
      (Hc) k hk hT.le hTB
    let Y := fun n (v : Ω) => ((v.1,equalStepTime T k n),state n v)
    let P := (Q).map (SqrtDiffusion.observedHistory Y k)
    let μ₀ := (Q).map (SqrtDiffusion.observedHistory Y 0)
    let K := subdivisionStepKernel d (truncationDepth C p)
      (D) eta (fun _ => T/(k:ℝ))
    let rows := fun (n : ℕ) => K.comap
      (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
    let S := SqrtDiffusion.finiteHistoryLaw (X := fun _ => (H × ℝ) × E) μ₀ rows k
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 := by
  let p := sourceMomentOrder C R eta T ε
  let k := subdivisionCount C R eta T p
  have hk : 0 < k := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
    exact_mod_cast H
  let state := equalStepPathState (H := H) (d := d) (Real.sqrt (2*eta)) T
    (Hc) k hk hT.le hTB
  let K := subdivisionStepKernel d (truncationDepth C p)
    (D) eta (fun _ => T/(k:ℝ))
  let : IsMarkovKernel K := subdivisionStepKernel_isMarkov d (truncationDepth C p)
    _ eta _ (hDm) measurable_const
  have hb := actualRetainedHistory_renyi_le Q (Prod.fst : Ω → H) state (equalStepTime T k)
    measurable_fst (fun n => measurable_equalStepPathState _ _ _ _ _ _ _ n) K
    (fun _ => ε^2/(k:ℝ)) k (fun n hn => by
      have ha := sourceGridState_stepKernel_renyi_bound eta Hc R D heta hHc hR hDm hDb μ C T ε hC hT hTB hε hεhi n hn
      have hobs := equalStep_summary_eq (H := H) (d := d) (Real.sqrt (2*eta)) T
        (Hc) k n hk hn.le hT.le hTB
      have hend := equalStep_endpoint_eq (H := H) (d := d) (Real.sqrt (2*eta)) T
        (Hc) k n hk hn hT.le hTB
      dsimp only at ha
      rw [hobs,hend] at ha
      rw [equalStepFuture_gap T (Hc) k n hk hn hT.le hTB] at ha
      exact ha)
  refine ⟨hb.1,hb.2.1,hb.2.2.trans ?_⟩
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  field_simp [hk0]
  norm_num
end SqrtDiffusion.Algorithm.V3General
