import SqrtDiffusion.CurrentUpper.PosteriorShift
import SqrtDiffusion.Oracle.AnchorAccuracy

/-! Actual posterior-shift error at one fresh Gaussian source node. The
current arbitrary-law shift lemma supplies genuine Lp membership and the
Frobenius scale without a separate truncation radius. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory SqrtDiffusion.Posterior SqrtDiffusion.Oracle
open scoped ENNReal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem source_node_shift_memLp (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x anchor : E) {c C D a p L : ℝ} (hc : 0<c) (hC : 0≤C) (hD : 1≤D)
    (ha : 0<a) (hp : 2≤p) (hL : 1≤L)
    (hexp : Integrable (fun y => Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u x y‖^2))
      (SqrtDiffusion.Channel.posterior prior u x))
    (hbudget : (∫ y,Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u x y‖^2)
      ∂SqrtDiffusion.Channel.posterior prior u x)≤Real.exp (C*D))
    (hsmall : a≤posteriorShiftPrecisionConstant c C/(p*D))
    (hanchor : ‖anchor-SqrtDiffusion.Channel.posteriorMean prior u x‖≤C*Real.sqrt D)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x))≤L) :
    MemLp (fun g => exactEstimateAtAnchor prior u a x anchor g-SqrtDiffusion.Channel.posteriorMean prior u x)
      (ENNReal.ofReal p) (stdGaussian E) ∧
    eLpNorm (fun g => exactEstimateAtAnchor prior u a x anchor g-SqrtDiffusion.Channel.posteriorMean prior u x)
      (ENNReal.ofReal p) (stdGaussian E)≤
      ENNReal.ofReal ((posteriorShiftErrorConstant c C+1)*Real.sqrt (a*p)*L) := by
  have h := posterior_shift_mean (SqrtDiffusion.Channel.posteriorFluctuation prior u x)
    (by unfold SqrtDiffusion.Channel.posteriorFluctuation; fun_prop) hc hC hD ha.le hp
    hexp hbudget (SqrtDiffusion.Channel.integral_posteriorFluctuation prior u x) hsmall
    (anchor-SqrtDiffusion.Channel.posteriorMean prior u x) hanchor
  dsimp only at h
  have he : (fun g => exactEstimateAtAnchor prior u a x anchor g-SqrtDiffusion.Channel.posteriorMean prior u x)=
      gaussianTiltMean (SqrtDiffusion.Channel.posterior prior u x) a (Real.sqrt a)
        (anchor-SqrtDiffusion.Channel.posteriorMean prior u x) (SqrtDiffusion.Channel.posteriorFluctuation prior u x) :=
    funext (exactEstimateAtAnchor_sub_eq_gaussianTiltMean prior u a ha x anchor)
  rw [← he,← channelCovarianceMatrix_eq_secondMomentMatrix] at h
  refine ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hmax : max 1 (Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)))≤L := max_le hL hcov
  apply mul_le_mul_of_nonneg_left hmax
  exact mul_nonneg (by linarith only [posteriorShiftErrorConstant_pos (C:=C) hc]) (Real.sqrt_nonneg _)

theorem source_node_shift_tail (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x anchor : E) {c C D a p L threshold : ℝ} (hc : 0<c) (hC : 0≤C) (hD : 1≤D)
    (ha : 0<a) (hp : 2≤p) (hL : 1≤L) (hthreshold : 0<threshold)
    (hexp : Integrable (fun y => Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u x y‖^2))
      (SqrtDiffusion.Channel.posterior prior u x))
    (hbudget : (∫ y,Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u x y‖^2)
      ∂SqrtDiffusion.Channel.posterior prior u x)≤Real.exp (C*D))
    (hsmall : a≤posteriorShiftPrecisionConstant c C/(p*D))
    (hanchor : ‖anchor-SqrtDiffusion.Channel.posteriorMean prior u x‖≤C*Real.sqrt D)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x))≤L)
    (hscale : (posteriorShiftErrorConstant c C+1)*Real.sqrt (a*p)*L≤threshold/3) :
    (stdGaussian E) {g | threshold<‖exactEstimateAtAnchor prior u a x anchor g-
      SqrtDiffusion.Channel.posteriorMean prior u x‖}≤ENNReal.ofReal (3:ℝ)^(-p) := by
  have hm := source_node_shift_memLp prior u x anchor hc hC hD ha hp hL hexp hbudget hsmall hanchor hcov
  have ht := real_order_norm_tail (stdGaussian E)
    (fun g => exactEstimateAtAnchor prior u a x anchor g-SqrtDiffusion.Channel.posteriorMean prior u x)
    p (threshold/3) 3 (by linarith only [hp]) (by positivity) (by norm_num)
    (hm.2.trans (ENNReal.ofReal_le_ofReal hscale))
  simpa only [show 3*(threshold/3)=threshold by ring] using ht

end SqrtDiffusion.CurrentUpper
