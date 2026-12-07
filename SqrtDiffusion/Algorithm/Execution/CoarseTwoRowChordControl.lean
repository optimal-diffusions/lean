import SqrtDiffusion.Algorithm.Execution.CoarseTwoRowChordIdentity
import SqrtDiffusion.Posterior.WeightedCovarianceControl
import SqrtDiffusion.Posterior.AbsoluteWeightedMoment
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullBounds
import SqrtDiffusion.Posterior.ChannelComplexTiltObservables

/-! # Genuine normalization and moments of the actual two-row chord

No strict positivity of split coefficients is used, so both real chord endpoints
are included. Polynomial moments are derived by weighted exponential domination.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q delta : ℝ}

/-- Genuine moments at nonnegative split weights, including zero weights at either endpoint. -/
theorem positiveTrajectory_hull_weightedCovarianceControl
    (hT : PositiveTrajectoryTested prior s z u x L D Q delta)
    {sigma : κ → ℂ} {c : ℂ} {cbar : ℝ} (hsigma : HullCoefficients sigma c cbar)
    (hc : 64*‖c‖*(positiveTrajectoryBudget L D Q delta+
      Real.log (16/((1/80)*min 1 L)))≤1/80) :
    WeightedCovarianceControl (Channel.posterior prior s z)
      (hullLikelihood prior s z u x sigma c) (fun y => Real.exp s • y)
      (4*Real.exp (positiveTrajectoryBudget L D Q delta)) (158*L) := by
  let H := hullLikelihood prior s z u x sigma c
  let U := Channel.posteriorFluctuation prior s z
  have hcontrol := positiveTrajectory_hull_control hT hsigma hc
  have hden : 0<(1/80:ℝ)*min 1 L := mul_pos (by norm_num) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : (1/80:ℝ)*min 1 L≤1/80 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L) (by norm_num : (0:ℝ)≤1/80)
  have hlog : 0≤Real.log (16/((1/80)*min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have htheta : (1/160:ℝ)+‖c‖≤1/80 := by
    nlinarith [hT.one_le_budget,norm_nonneg c]
  have he := hcontrol.2.2.1 (1/160) htheta
  have hzero := hcontrol.2.2.1 0 (by linarith : (0:ℝ)+‖c‖≤1/80)
  simp only [zero_mul,Real.exp_zero,mul_one] at hzero
  have hHm : Measurable H := by
    exact (Complex.continuous_exp.measurable.comp
      (measurable_hullExponent (measurable_trajStat prior s z u x) _)).div_const _
  have hThetaI := integrable_weighted_statistic_of_exp hHm.norm
    (measurable_channelExpMomentStatistic s z) (fun _ => norm_nonneg _)
    (channelExpMomentStatistic_nonneg s z) (by norm_num : (0:ℝ)<1/160) he.1
  have hsecond (i j : ι) : Integrable (fun y => ‖H y‖*(U y i*U y j))
      (Channel.posterior prior s z) := by
    apply (hzero.1.add hThetaI).mono' ?_ ?_
    · exact (hHm.norm.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (measurable_posteriorFluctuation (prior := prior) s z) |>.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
          (measurable_posteriorFluctuation (prior := prior) s z)))).aestronglyMeasurable
    · filter_upwards [] with y
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      have hb := norm_fluctuation_product_le_one_add_statistic prior s z y i j
      rw [Complex.norm_real] at hb
      exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by dsimp [H,U]; ring)
  have hcov := hcontrol.2.2.2.1.1
  have hresult := weightedCovarianceControl_add_const H U hHm
    (measurable_posteriorFluctuation (prior := prior) s z) hzero.1 hcontrol.1.1 hzero.2
    hsecond hcov (Channel.posteriorMean prior s z)
  simpa only [U,Channel.posteriorFluctuation,sub_add_cancel] using hresult

end SqrtDiffusion.Posterior

namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (rows : Bool → ℕ) (hrows : ∀ side,rows side≤m)
variable (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) (u : ℂ)
variable (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (26/25))
include hg p h3 hC heps hepsL hm hrows hlam hu

/-- All covariance and integrability inputs are derived from the actual previous prefix. -/
theorem coarseTwoRow_chord_covariance :
    WeightedCovarianceControl (Channel.posterior prior s (z w))
      (channelComplexTiltDensity prior s (z w) (coarseTwoRowChordParameter prior hJ s h (z w) rows q lam u))
      (fun y => Real.exp s • y) (4*Real.exp (coarseTrajectoryDbar J b d1 h L Cstar)) (1896*L) := by
  have hT := coarseTrajectory_twoRow_family prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm rows hrows
  obtain ⟨_,hweight,_,hcoeff⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
  have hsigma := twoRowHullWeight_coefficients hcoeff hlam
  have hf := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm (rows false) (hrows false)
  have htilt := coarseHull_point_tilt_small prior J s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) (rows false)) q (by omega) p.step_pos h3 hC hf p.tilt_guard hu
  have hh := positiveTrajectory_hull_weightedCovarianceControl hT hsigma htilt
  rw [coarseTwoRow_chord_density_eq prior hJ s h (z w) Cstar p.step_pos (by linarith) rows q lam u hweight] at hh
  convert hh using 1 <;> try rfl
  ring

/-- The true raw exponential is integrable and its actual partition is nonzero. -/
theorem coarseTwoRow_chord_raw_normalization :
    Integrable (fun y => Complex.exp (channelComplexTiltExponent prior s (z w)
      (coarseTwoRowChordParameter prior hJ s h (z w) rows q lam u) y))
      (Channel.posterior prior s (z w)) ∧
    channelComplexTiltPartition prior s (z w)
      (coarseTwoRowChordParameter prior hJ s h (z w) rows q lam u)≠0 := by
  have hcov := coarseTwoRow_chord_covariance prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm rows hrows q lam hlam u hu
  let param := coarseTwoRowChordParameter prior hJ s h (z w) rows q lam u
  have hz : channelComplexTiltPartition prior s (z w) param≠0 := by
    intro hz
    have hh := hcov.normalized
    change (∫ y, Complex.exp (channelComplexTiltExponent prior s (z w) param y)/
      channelComplexTiltPartition prior s (z w) param ∂Channel.posterior prior s (z w))=1 at hh
    simp only [hz,div_zero,integral_zero] at hh
    exact zero_ne_one hh
  refine ⟨?_,hz⟩
  apply (hcov.integrable.const_mul (channelComplexTiltPartition prior s (z w) param)).congr
  filter_upwards [] with y
  change channelComplexTiltPartition prior s (z w) param *
    (Complex.exp (channelComplexTiltExponent prior s (z w) param y)/
      channelComplexTiltPartition prior s (z w) param)=_
  exact mul_div_cancel₀ _ hz

/-- A positive weighted exponential margin is derived at every real chord point. -/
theorem coarseTwoRow_chord_weighted_exp_integrable :
    Integrable (fun y => ‖channelComplexTiltDensity prior s (z w)
      (coarseTwoRowChordParameter prior hJ s h (z w) rows q lam u) y‖ *
        Real.exp ((1/160)*channelExpMomentStatistic prior s (z w) y))
      (Channel.posterior prior s (z w)) := by
  have hT := coarseTrajectory_twoRow_family prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm rows hrows
  obtain ⟨_,hweight,_,hcoeff⟩ := hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
  have hsigma := twoRowHullWeight_coefficients hcoeff hlam
  have hf := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm (rows false) (hrows false)
  have htilt := coarseHull_point_tilt_small prior J s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) (rows false)) q (by omega) p.step_pos h3 hC hf p.tilt_guard hu
  have hcontrol := positiveTrajectory_hull_control hT hsigma htilt
  have hden : 0<(1/80:ℝ)*min 1 (12*L) :=
    mul_pos (by norm_num) (lt_min (by norm_num) hT.scale_pos)
  have hden1 : (1/80:ℝ)*min 1 (12*L)≤1/80 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 (12*L)) (by norm_num : (0:ℝ)≤1/80)
  have hlog : 0≤Real.log (16/((1/80)*min 1 (12*L))) := Real.log_nonneg (by
    rw [le_div_iff₀ hden]; linarith)
  have htheta : (1/160:ℝ)+‖hullEulerOffset s h u‖≤1/80 := by
    nlinarith [hT.one_le_budget,norm_nonneg (hullEulerOffset s h u)]
  have he := (hcontrol.2.2.1 (1/160) htheta).1
  rw [coarseTwoRow_chord_density_eq prior hJ s h (z w) Cstar p.step_pos (by linarith) rows q lam u hweight] at he
  exact he

end SqrtDiffusion.Algorithm.Execution
