import SqrtDiffusion.Corrector.NovemberGaussianQueryLaw
import SqrtDiffusion.Oracle.RandomAnchor
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SqrtDiffusion.Predictor.NovemberRemainingDriftFullRange

/-! The actual posterior at the Gaussian reference point gives an exact
remaining-drift decomposition at the lagged point. The tilt error is
exactly the already proved Gaussian likelihood-mean error. -/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Oracle

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def referencePosteriorError (s η τ : ℝ) (x cache noise : E) : E :=
  let v := lag η τ
  let u := s+v
  let a := referenceTilt η τ
  let β := Real.exp v • cache
  exactEstimateAtAnchor prior u a x β noise - Channel.posteriorMean prior u x

theorem referenceQuery_time (s η τ : ℝ) :
    s+lag η τ+Real.log (queryScale (referenceTilt η τ)) = s+τ := by
  rw [referenceTilt_scale,Real.log_exp]
  unfold lag
  ring

theorem posteriorMean_at_referenceQuery (s η τ : ℝ) (x cache noise : E) :
    let v := lag η τ
    let a := referenceTilt η τ
    let β := Real.exp v • cache
    Channel.posteriorMean prior (s+τ) (estimateQuery a x β noise) =
      representedMean η τ cache
        (Channel.posteriorMean prior (s+v) x-β) (referencePosteriorError prior s η τ x cache noise) := by
  dsimp only
  unfold representedMean referencePosteriorError exactEstimateAtAnchor
  dsimp only
  rw [referenceQuery_time,referenceTilt_scale]
  unfold scale
  have hh (m β q : E) : β+(m-β)+((Real.exp (η*τ))⁻¹ • q-m) =
      (Real.exp (η*τ))⁻¹ • q := by abel
  rw [hh,smul_smul,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul]

/-- The manuscript's exact covariance/tilt/defect split at a truly sampled
reference point, with the endpoint defect factor retained. -/
theorem exact_drift_magnitude_at_referenceQuery (s η τ : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (x cache noise vel : E) :
    let v := lag η τ
    let β := Real.exp v • cache
    let d := Channel.posteriorMean prior (s+v) x-β
    let q := estimateQuery (referenceTilt η τ) x β noise
    ‖(1+η) • Channel.posteriorMean prior (s+τ) q -
      forcing η τ cache (vel-β)‖ ≤
      (2*Real.exp 1)*‖referencePosteriorError prior s η τ x cache noise‖
      +(4*Real.exp 1*η)*‖d‖+(1-η)*‖Channel.posteriorMean prior (s+v) x-vel‖ := by
  dsimp only
  exact norm_residual_le_full_range hη0 hη1 hτ0 hτ1 cache
    _ _ _ _ _ (posteriorMean_at_referenceQuery prior s η τ x cache noise) (by abel)

def referenceResidual (s η τ : ℝ) (x cache vel noise : E) : E :=
  let v := lag η τ
  let β := Real.exp v • cache
  (1+η) • Channel.posteriorMean prior (s+τ)
    (estimateQuery (referenceTilt η τ) x β noise) - forcing η τ cache (vel-β)

def remainingDriftBudget (s η τ p c₁ R : ℝ) (x cache vel : E) : ℝ :=
  let v := lag η τ
  let u := s+v
  let a := referenceTilt η τ
  (2*Real.exp 1)*likelihoodErrorScale prior u a p c₁ R x +
    ((4*Real.exp 1*η)*‖Channel.posteriorMean prior u x-Real.exp v • cache‖ +
      (1-η)*‖Channel.posteriorMean prior u x-vel‖)

set_option maxHeartbeats 1500000 in
/-- The actual real-order remaining-drift moment under the Gaussian
reference query, including the positive-time posterior tilt budget. -/
theorem referenceResidual_memLp
    (s η τ p c₁ K R : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hp : 2 ≤ p) (hc : 0 < c₁) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hsmall : referenceTilt η τ*p*R^2 ≤ 1/4) (hcut : 8*K/c₁ ≤ R^2)
    (x cache vel : E)
    (hAnchor : ‖Real.exp (lag η τ) • cache -
      Channel.posteriorMean prior (s+lag η τ) x‖ ≤ R)
    (hexp : Integrable (fun y => Real.exp (c₁*‖Channel.posteriorFluctuation prior
      (s+lag η τ) x y‖^2)) (Channel.posterior prior (s+lag η τ) x))
    (hmom : (∫ y, Real.exp (c₁*‖Channel.posteriorFluctuation prior (s+lag η τ) x y‖^2)
      ∂Channel.posterior prior (s+lag η τ) x) ≤ Real.exp K) :
    MemLp (referenceResidual prior s η τ x cache vel) (ENNReal.ofReal p) (stdGaussian E) ∧
    lpNorm (referenceResidual prior s η τ x cache vel) (ENNReal.ofReal p) (stdGaussian E) ≤
      remainingDriftBudget prior s η τ p c₁ R x cache vel := by
  let μ := stdGaussian E
  let q := ENNReal.ofReal p
  let u := s+lag η τ
  let a := referenceTilt η τ
  let tilt := referencePosteriorError prior s η τ x cache
  let r := referenceResidual prior s η τ x cache vel
  let amp := 2*Real.exp 1
  let d := (4*Real.exp 1*η)*‖Channel.posteriorMean prior u x-Real.exp (lag η τ) • cache‖ +
    (1-η)*‖Channel.posteriorMean prior u x-vel‖
  let major := fun y => amp*‖tilt y‖+d
  have ha : 0 < a := by
    unfold a referenceTilt
    exact sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (show 0 < 2*η*τ by positivity))
  have hp0 : 0 < p := by linarith
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hB0 : 0 ≤ likelihoodErrorScale prior u a p c₁ R x :=
    (likelihoodErrorScale_pos prior u a p c₁ R x ha hp hc).le
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hamp : 0 ≤ amp := by dsimp [amp]; positivity
  have hT : MemLp tilt q μ ∧ eLpNorm tilt q μ ≤
      ENNReal.ofReal (likelihoodErrorScale prior u a p c₁ R x) :=
    exactEstimateAtAnchor_memLp_bound prior u a p c₁ K R ha hp hc hK hR
      hsmall hcut x (Real.exp (lag η τ) • cache) hAnchor hexp hmom
  have hM : MemLp major q μ := (hT.1.norm.const_smul amp).add (memLp_const d)
  have hpoint : ∀ y, ‖r y‖ ≤ major y := by
    intro y
    simpa only [r,referenceResidual,major,amp,d,u,tilt,add_assoc] using
      exact_drift_magnitude_at_referenceQuery prior s η τ hη.le hη1 hτ.le hτ1 x cache y vel
  have hMeas : Measurable r := by
    unfold r referenceResidual
    dsimp only
    have hQuery : Measurable (fun y => estimateQuery a x (Real.exp (lag η τ) • cache) y) := by
      unfold estimateQuery
      fun_prop
    have hMean : Measurable (fun y => Channel.posteriorMean prior (s+τ)
      (estimateQuery a x (Real.exp (lag η τ) • cache) y)) :=
      (SqrtDiffusion.Oracle.measurable_posteriorMean prior).comp
        (measurable_const.prodMk hQuery)
    exact (hMean.const_smul (1+η)).sub measurable_const
  have hrM : MemLp r q μ := hM.mono' hMeas.aestronglyMeasurable (.of_forall hpoint)
  have hTlp : lpNorm tilt q μ ≤ likelihoodErrorScale prior u a p c₁ R x := by
    rw [← toReal_eLpNorm,← ENNReal.toReal_ofReal hB0]
    exact (ENNReal.toReal_le_toReal hT.1.eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr hT.2
  have hscale : lpNorm (fun y => amp*‖tilt y‖) q μ = amp*lpNorm tilt q μ := by
    change lpNorm (amp • (fun y => ‖tilt y‖)) q μ = _
    rw [lpNorm_const_smul,lpNorm_norm hT.1.aestronglyMeasurable]
    simp [Real.norm_eq_abs,abs_of_nonneg hamp]
  have hconst : lpNorm (fun _ : E => d) q μ = d := by
    rw [lpNorm_const hq0 (NeZero.ne μ) d]
    simp [Real.norm_eq_abs,abs_of_nonneg hd0]
  have hmaj := lpNorm_add_le (g := fun _ : E => d) (hT.1.norm.const_smul amp) hq1
  change lpNorm major q μ ≤ lpNorm (fun y => amp*‖tilt y‖) q μ + lpNorm (fun _ : E => d) q μ at hmaj
  rw [hscale,hconst] at hmaj
  exact ⟨hrM,(lpNorm_mono_real hM hpoint).trans
    (hmaj.trans (add_le_add (mul_le_mul_of_nonneg_left hTlp hamp) le_rfl))⟩

/-- Convert a checked real Lp norm bound to the integrable power moment
needed for the overflow estimate. -/
theorem moment_of_lpNorm_le {A V : Type*} [MeasurableSpace A]
    [NormedAddCommGroup V] (μ : Measure A) [IsFiniteMeasure μ]
    {p R : ℝ} (hp : 0 < p) (f : A → V)
    (hf : MemLp f (ENNReal.ofReal p) μ)
    (hR : lpNorm f (ENNReal.ofReal p) μ ≤ R) :
    Integrable (fun x => ‖f x‖^p) μ ∧ (∫ x, ‖f x‖^p ∂μ) ≤ R^p := by
  have hf0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hi := hf.integrable_norm_rpow'
  have h0 : 0 ≤ ∫ x, ‖f x‖^p ∂μ := integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  rw [lpNorm_eq_integral_norm_rpow_toReal hf0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at hR
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hR hp.le
  rw [← Real.rpow_mul h0,inv_mul_cancel₀ hp.ne',Real.rpow_one] at hh
  exact ⟨by simpa only [ENNReal.toReal_ofReal hp.le] using hi, hh⟩

end SqrtDiffusion.Corrector.November
