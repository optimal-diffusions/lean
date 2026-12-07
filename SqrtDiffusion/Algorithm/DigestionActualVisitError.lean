import SqrtDiffusion.Algorithm.DigestionOneCoinError
import SqrtDiffusion.Corrector.NovemberParameterizedComputedGuide

/-!
# Error of the actual paid masked-predictor visit against its clipped path

The measure compared is the whole interval bounded perturbation of the
native physical reference. Its guide and residual are computed using the
actual zero-startup predictor. This theorem deliberately does not identify
that bounded perturbation with the original unclipped reverse diffusion.
-/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November

namespace SqrtDiffusion.Algorithm.Digestion

variable {d r : ℕ} {L : Type} [MeasurableSpace L]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Seed" => SqrtDiffusion.Simulation.OneCoin.Seed
local notation "seedLaw" => SqrtDiffusion.Simulation.OneCoin.seedLaw

/-- Data needed to describe one addressed row before drawing its fresh
corrector seed. The label law may depend on other previous paid decisions. -/
structure ReadyVisit (d r : ℕ) (L : Type) [MeasurableSpace L] where
  mesh : NodalMesh r
  weights : CellWeights mesh
  cells : ℕ
  z : L → EuclideanSpace ℝ (Fin d)
  cache : L → EuclideanSpace ℝ (Fin d)
  s : L → ℝ
  precision : L → ℝ
  noise : L → ℕ → EuclideanSpace ℝ (Fin d)
  mz : Measurable z
  mc : Measurable cache
  ms : Measurable s
  ma : Measurable precision
  mnoise : ∀ i, Measurable (fun l => noise l i)
  mweight : ∀ j, Continuous (weights.weight j)

def ReadyVisit.node (x : ReadyVisit d r L) (score : ℝ → V → V) (l : L) (i : ℕ) (y : V) : V :=
  (run score (zeroStartupOracle x.mesh (x.cache l)
    (paidGaussianNode x.mesh (x.s l) (x.precision l) (x.cache l) (x.noise l)) i y)).1

def ReadyVisit.gamma (x : ReadyVisit d r L) (score : ℝ → V → V) (η h : ℝ) (hh : 0 ≤ h)
    (l : L) (u : ℝ) : V :=
  computedGuideMean x.mesh x.weights (x.z l) (x.cache l) (x.node score l) x.cells η
     (projIcc 0 h hh u)

def ReadyVisit.force (x : ReadyVisit d r L) (score : ℝ → V → V) (η : ℝ)
    (l : L) : ℝ → V :=
  computedGuideForce x.mesh x.weights (x.z l) (x.cache l) (x.node score l) x.cells η

def ReadyVisit.drift (x : ReadyVisit d r L) (score : ℝ → V → V) (η R : ℝ) (l : L)
    (u : ℝ) (y : V) : ScoreProgram (Fin d) V :=
  physicalLearnedResidualProgram (x.s l) η R (x.force score η l) u y

theorem ReadyVisit.node_measurable (x : ReadyVisit d r L) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (i : ℕ) :
    Measurable (fun p : L × V => x.node score p.1 i p.2) := by
  by_cases hi : i < x.mesh.startup
  · simp only [ReadyVisit.node,zeroStartupOracle,hi,ite_true,ScoreProgram.run]
    have hc : Measurable (fun p : L × V => x.cache p.1) := x.mc.comp measurable_fst
    change Measurable (fun p : L × V => Real.exp (x.mesh.time i) • x.cache p.1)
    exact (show Measurable (fun _ : L × V => Real.exp (x.mesh.time i)) from measurable_const).smul hc
  · simpa [ReadyVisit.node,zeroStartupOracle,hi] using
      measurable_paidGaussianNode x.mesh x.s x.precision x.cache x.noise score
        x.ms x.ma x.mc x.mnoise hs i

set_option maxHeartbeats 1200000 in
theorem ReadyVisit.guide_and_drift_measurable (x : ReadyVisit d r L) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (η R h : ℝ) (hh : 0 ≤ h) :
    Measurable (fun p : L × ℝ => x.gamma score η h hh p.1 p.2) ∧
      Measurable (fun p : (L × ℝ) × V => (run score (x.drift score η R p.1.1 p.1.2 p.2)).1) := by
  obtain ⟨hm,hf⟩ := measurable_computedGuideFields x.mesh x.z x.cache (x.node score)
    x.mz x.mc (x.node_measurable score hs) x.weights x.mweight x.cells η
  constructor
  · let pr : ℝ → ℝ := fun u => (projIcc 0 h hh u : ℝ)
    have hpr : Measurable pr := continuous_subtype_val.measurable.comp
      (continuous_projIcc (h := hh)).measurable
    have hmap : Measurable (fun p : L × ℝ => (p.1, pr p.2)) :=
      measurable_fst.prodMk (hpr.comp measurable_snd)
    change Measurable ((fun p : L × ℝ =>
      computedGuideMean x.mesh x.weights (x.z p.1) (x.cache p.1) (x.node score p.1)
        x.cells η p.2) ∘ (fun p : L × ℝ => (p.1, pr p.2)))
    exact hm.comp hmap
  · have hu : Measurable (fun p : (L × ℝ) × V => x.s p.1.1+p.1.2) :=
      (x.ms.comp measurable_fst.fst).add measurable_fst.snd
    have hval : Measurable (fun p : (L × ℝ) × V =>
        Oracle.normalizedField score (x.s p.1.1+p.1.2) p.2) :=
      (Oracle.measurable_normalizedField hs).comp (hu.prodMk measurable_snd)
    have hscale : Measurable (fun p : (L × ℝ) × V =>
        (1+η) • Oracle.normalizedField score (x.s p.1.1+p.1.2) p.2) :=
      (show Measurable (fun _ : (L × ℝ) × V => 1+η) from measurable_const).smul hval
    have hforce : Measurable (fun p : (L × ℝ) × V => x.force score η p.1.1 p.1.2) :=
      hf.comp measurable_fst
    have hres : Measurable (fun p : (L × ℝ) × V =>
        (1+η) • Oracle.normalizedField score (x.s p.1.1+p.1.2) p.2 -
          x.force score η p.1.1 p.1.2) := hscale.sub hforce
    simpa only [ReadyVisit.drift,physicalLearnedResidualProgram_run,clipField,scoreResidual] using
      measurable_radialClip measurable_const hres

theorem ReadyVisit.run_error_target_eq (x : ReadyVisit d r L) (score : ℝ → V → V)
    (η R h : ℝ) (hh : 0 ≤ h) {n : ℕ} (l : L) (tape : Seed d n) :
    (run score (visitAfterCache x.mesh x.weights x.cells (x.s l) (x.precision l) (x.z l)
      (x.cache l) (x.noise l) η R h hh tape)).1 =
    (run score (executeOracle d n (x.drift score η R l) η η h (x.gamma score η h hh l)
      tape)).1.2.1 := by
  rw [run_executeOracle]
  exact visitAfterCache_run x.mesh x.weights x.cells (x.s l) (x.precision l) (x.z l)
    (x.cache l) (x.noise l) η R h hh tape score

theorem ReadyVisit.drift_bound (x : ReadyVisit d r L) (score : ℝ → V → V)
    (η R : ℝ) (hR : 0 ≤ R) (l : L) (u : ℝ) (y : V) :
    ‖(run score (x.drift score η R l u y)).1‖ ≤ R :=
  physicalLearnedResidualProgram_bound (x.s l) η hR (x.force score η l) score u y

variable [StandardBorelSpace L] [Nonempty L]

set_option maxHeartbeats 1500000 in
/-- The actual paid program's endpoint, under a fresh original E.2 tape,
has quantitative forward order-two Rényi comparison to its true bounded
path-law endpoint. The size assumption is exactly one E.2 window. -/
theorem ReadyVisit.actual_endpoint_renyi (x : ReadyVisit d r L) (n : ℕ) (hn : 1 ≤ n)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (η R h : ℝ) (hη : 0 < η) (hh : 0 < h) (hR : 0 ≤ R)
    (μ : Measure L) [IsProbabilityMeasure μ]
    (hbudget : R^2*h/η*((n:ℝ)+1) ≤ 1/128) :
    let gamma := x.gamma score η h hh.le
    let drift := x.drift score η R
    let f := fun l u y => (run score (drift l u y)).1
    let hg := (x.guide_and_drift_measurable score hs η R h hh.le).1
    let hf := (x.guide_and_drift_measurable score hs η R h hh.le).2
    let hfb := fun l u y (_ : u ∈ Icc 0 h) => x.drift_bound score η R hR l u y
    let Q := genTilt η (bdClock η h) R (reducedDrift η h gamma f)
      (bdClock_nonneg hη.le hh.le) hR (measurable_reducedDrift η h gamma f hg hf)
      (norm_reducedDrift_le hη.le hR gamma f hfb) μ
    let P := Q.map (fun v => PhysicalBlock.bdPhysState hη.le hh.le le_rfl gamma η v h)
    let S := ((μ.prod (seedLaw d n)).map (fun v =>
      (run score (visitAfterCache x.mesh x.weights x.cells (x.s v.1) (x.precision v.1)
        (x.z v.1) (x.cache v.1) (x.noise v.1) η R h hh.le v.2)).1))
    P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal)^2) S ∧
      Real.log (∫ y, ((P.rnDeriv S y).toReal)^2 ∂S) ≤
        8*(1/4:ℝ)^n+8*(2:ℝ)^(-(2*((n:ℝ)+1))-2) := by
  intro gamma drift f hg hf hfb Q P S
  have hr := singleCoin_renyi_of_digest_budget n hn drift score η η h R gamma hη hη.le
    hh hR hf hg hfb μ hbudget
  have heq : S = ((μ.prod (seedLaw d n)).map (fun v =>
      (run score (executeOracle d n (drift v.1) η η h (gamma v.1) v.2)).1.2.1)) := by
    unfold S
    congr 1
    funext v
    exact x.run_error_target_eq score η R h hh.le v.1 v.2
  rw [heq]
  exact hr

end SqrtDiffusion.Algorithm.Digestion
