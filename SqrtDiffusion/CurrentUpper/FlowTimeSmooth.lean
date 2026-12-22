import SqrtDiffusion.CurrentUpper.Regularity
import SqrtDiffusion.Diffusion.PosteriorJointRegularity

/-! Time smoothness of every genuine probability-flow trajectory follows
from its ODE and the actual jointly smooth posterior mean, without a good set. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal ContDiff
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D s h : ℝ} (hD : 0≤D)
variable (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable (hh : 0<h) (z : EuclideanSpace ℝ ι)

include hh in
theorem exactElapsed_hasDerivWithinAt {t : ℝ} (ht : t∈Icc (0:ℝ) h) :
    HasDerivWithinAt (exactElapsed prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z)
      (exactElapsedVelocity prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z t) (Icc (0:ℝ) h) t := by
  let y:=exactElapsed prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z
  let v:=exactElapsedVelocity prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z
  have hy : Continuous y:=(forcingExtension _ _).continuous.comp (continuous_const.add continuous_id)
  have hv : Continuous v:=(continuous_posteriorMean_joint prior (memLp_prior_of_nn_moment prior hmom)).comp
    ((continuous_const.add continuous_id).prodMk hy)
  have hd:=((intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add z).hasDerivWithinAt (s:=Icc (0:ℝ) h)
  have he (u : ℝ) (hu : u∈Icc (0:ℝ) h) : z+∫ r in (0:ℝ)..u,v r=y u := by
    have H:=(exactElapsed_integral prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z
      (show u∈Icc (0:ℝ) (s+h-s) by constructor <;> linarith [hu.1,hu.2])).2
    change (∫ r in (0:ℝ)..u,v r)=y u-z at H
    rw [H]
    abel
  exact hd.congr (fun u hu => (he u hu).symm) (he t ht).symm

theorem contDiffOn_exactElapsed_all (n : ℕ) :
    ContDiffOn ℝ n (exactElapsed prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z) (Icc (0:ℝ) h) := by
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (((forcingExtension _ _).continuous.comp
      (continuous_const.add continuous_id)).continuousOn)
  | succ n ih =>
    have hder (t : ℝ) (ht : t∈Icc (0:ℝ) h):=exactElapsed_hasDerivWithinAt prior (s:=s) hD hmom hh z ht
    have hv : ContDiffOn ℝ n (exactElapsedVelocity prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z)
        (Icc (0:ℝ) h):=
      ((Channel.contDiff_posteriorMean_joint prior).of_le (by simp)).comp_contDiffOn
        (((contDiff_const.add contDiff_id).contDiffOn).prodMk ih)
    have hv' : ContDiffOn ℝ n
        (derivWithin (exactElapsed prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z) (Icc (0:ℝ) h))
        (Icc (0:ℝ) h):=hv.congr (fun t ht => (hder t ht).derivWithin (uniqueDiffOn_Icc hh t ht))
    exact (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hh)).mpr
      ⟨fun t ht => (hder t ht).differentiableWithinAt,by simp,hv'⟩

theorem contDiffOn_exactCenteredVelocity_all (n : ℕ) :
    ContDiffOn ℝ n (exactCenteredVelocity prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z)
      (Icc (0:ℝ) h) := by
  have hv : ContDiffOn ℝ n (exactElapsedVelocity prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z)
      (Icc (0:ℝ) h):=
    ((Channel.contDiff_posteriorMean_joint prior).of_le (by simp)).comp_contDiffOn
      (((contDiff_const.add contDiff_id).contDiffOn).prodMk (contDiffOn_exactElapsed_all prior hD hmom hh z n))
  exact hv.sub (Real.contDiff_exp.contDiffOn.smul contDiffOn_const)

end SqrtDiffusion.CurrentUpper
