import SqrtDiffusion.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.ActualHullMoments

/-! # Dimension-free norm control for the genuine complex hull mean -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]

/-- Test the real vector against itself; no coordinate-cardinality loss occurs. -/
theorem sum_sq_le_of_pairing_sq_le (w : ι → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ v : EuclideanSpace ℝ ι, (∑ i, v i * w i)^2 ≤ A * ‖v‖^2) :
    ∑ i, w i ^ 2 ≤ A := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  have hnorm : ‖v‖^2 = ∑ i, w i ^ 2 := EuclideanSpace.real_norm_sq_eq v
  have hb := h v
  change (∑ i, w i * w i)^2 ≤ A * ‖v‖^2 at hb
  simp only [← pow_two, hnorm] at hb
  have hn : 0 ≤ ∑ i, w i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hz : ∑ i, w i^2 = 0
  · simpa only [hz] using hA
  · have hp : 0 < ∑ i, w i^2 := lt_of_le_of_ne hn (Ne.symm hz)
    nlinarith

/-- Real and imaginary directional estimates give a factor two, independent of dimension. -/
theorem complex_norm_sq_le_of_directional (w : EuclideanSpace ℂ ι) {A : ℝ} (hA : 0 ≤ A)
    (hre : ∀ v : EuclideanSpace ℝ ι, (∑ i, v i * (w i).re)^2 ≤ A * ‖v‖^2)
    (him : ∀ v : EuclideanSpace ℝ ι, (∑ i, v i * (w i).im)^2 ≤ A * ‖v‖^2) :
    ‖w‖^2 ≤ 2*A := by
  have hr := sum_sq_le_of_pairing_sq_le (fun i => (w i).re) hA hre
  have hi := sum_sq_le_of_pairing_sq_le (fun i => (w i).im) hA him
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  rw [Finset.sum_add_distrib]
  simp only [pow_two] at hr hi
  linarith

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]

/-- Literal L2 budget produced by the normalized interpolation and Euler tilt. -/
def positiveHullL2Budget (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ) (Dbar : ℝ) : ℝ :=
  32 * interpolationRemainderConstant 2 * (∑ i, (σ i).re) *
    (∑ i, (InformationTheory.klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal) + 3584 * (‖c‖ * Dbar / (1/80))^2

/-- The actual complex centered mean has squared norm at most twice L times its L2 budget. -/
theorem positiveTrajectory_mean_norm_sq {s : ℝ} {z : EuclideanSpace ℝ ι}
    {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80)
    (ha : trajCoeff σ c ∈ trajectoryCoefficientSlab) :
    ‖normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
      (trajStat prior s z u x) (trajCoeff σ c)‖^2 ≤
      2 * positiveHullL2Budget prior s z u x σ c (positiveTrajectoryBudget L D Q δ) * L := by
  let M := positiveHullL2Budget prior s z u x σ c (positiveTrajectoryBudget L D Q δ)
  have hcontrol := positiveTrajectory_hull_control hT hσ hc
  have hM : 0 ≤ M := (integral_nonneg (fun y => sq_nonneg
    ‖hullLikelihood prior s z u x σ c y - 1‖)).trans hcontrol.2.1.2
  have he := actualHullMoment_apply prior s z u x hT.exp_start ha
  have hbound (v : EuclideanSpace ℝ ι) :=
    integral_sq_inner_fluctuation_le_covariance prior s z v hT.cov_start
  have hmean := hcontrol.2.2.2.2
  have hb := complex_norm_sq_le_of_directional
    (normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
      (trajStat prior s z u x) (trajCoeff σ c)) (mul_nonneg hM hT.scale_pos.le)
    (fun v => by
      simp_rw [he]
      exact ((hmean v).2.1).trans ((mul_le_mul_of_nonneg_left (hbound v) hM).trans_eq (by ring)))
    (fun v => by
      simp_rw [he]
      exact ((hmean v).2.2).trans ((mul_le_mul_of_nonneg_left (hbound v) hM).trans_eq (by ring)))
  exact hb.trans_eq (by dsimp only [M]; ring)
end SqrtDiffusion.Posterior
