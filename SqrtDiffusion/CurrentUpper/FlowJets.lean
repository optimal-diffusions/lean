import SqrtDiffusion.CurrentUpper.FlowTimeSmooth

/-! Smooth state/time jets identify the literal within derivatives along
every exact trajectory. Their dependence on the initial state is continuous. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal ContDiff
variable {ι : Type} [Fintype ι]

def posteriorTimeJet (prior : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure prior] :
    ℕ → ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  | 0 => fun p => Channel.posteriorMean prior p.1 p.2
  | k+1 => fun p => fderiv ℝ (posteriorTimeJet prior k) p (1,Channel.posteriorMean prior p.1 p.2)

theorem contDiff_posteriorTimeJet (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (k : ℕ) :
    ContDiff ℝ ∞ (posteriorTimeJet prior k) := by
  induction k with
  | zero => exact Channel.contDiff_posteriorMean_joint prior
  | succ k ih =>
    exact (ih.contDiff_fderiv_apply (by simp)).comp
      (contDiff_id.prodMk ((contDiff_const (c:=(1:ℝ))).prodMk (Channel.contDiff_posteriorMean_joint prior)))

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D s h : ℝ} (hD : 0≤D)
variable (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable (hh : 0<h)

def flowCenteredJet (k : ℕ) (z : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  posteriorTimeJet prior k (s+t,exactElapsed prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z t)-
    Real.exp t • Channel.posteriorMean prior s z

theorem flowCenteredJet_hasDerivWithinAt (k : ℕ) (z : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t∈Icc (0:ℝ) h) :
    HasDerivWithinAt (flowCenteredJet prior (s:=s) hD hmom hh k z)
      (flowCenteredJet prior (s:=s) hD hmom hh (k+1) z t) (Icc (0:ℝ) h) t := by
  have hc:=((hasDerivAt_id t).const_add s).hasDerivWithinAt.prodMk
    (exactElapsed_hasDerivWithinAt prior (s:=s) hD hmom hh z ht)
  have hd:=((contDiff_posteriorTimeJet prior k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t hc
  exact hd.sub (((Real.hasDerivAt_exp t).smul_const (Channel.posteriorMean prior s z)).hasDerivWithinAt)

theorem exactCenteredVelocity_iterated_eq_jet (k : ℕ) (z : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t∈Icc (0:ℝ) h) :
    iteratedDerivWithin k (exactCenteredVelocity prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z)
      (Icc (0:ℝ) h) t=flowCenteredJet prior (s:=s) hD hmom hh k z t := by
  induction k generalizing t with
  | zero => simp only [iteratedDerivWithin_zero,flowCenteredJet,posteriorTimeJet,exactCenteredVelocity,exactElapsedVelocity]
  | succ k ih =>
    rw [iteratedDerivWithin_succ,derivWithin_congr (fun u hu => ih hu) (ih ht)]
    exact (flowCenteredJet_hasDerivWithinAt prior hD hmom hh k z ht).derivWithin (uniqueDiffOn_Icc hh t ht)

theorem continuous_exactElapsed_joint :
    Continuous (fun p : EuclideanSpace ℝ ι × ℝ =>
      exactElapsed prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) p.1 p.2) := by
  have hf : Continuous (fun p : EuclideanSpace ℝ ι × ℝ =>
      exactFlow prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) p.1):=
    (continuous_reverseSolutionPath prior hD hmom (eta:=0) (by norm_num) _).comp
      (continuous_fst.prodMk continuous_const)
  have ht : Continuous (fun p : EuclideanSpace ℝ ι × ℝ =>
      projIcc s (s+h) (le_add_of_nonneg_right hh.le) (s+p.2)):=
    continuous_projIcc.comp (continuous_const.add continuous_snd)
  exact continuous_eval.comp (hf.prodMk ht)

theorem continuous_flowCenteredJet (k : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ ι × ℝ => flowCenteredJet prior (s:=s) hD hmom hh k p.1 p.2) :=
  ((contDiff_posteriorTimeJet prior k).continuous.comp
    ((continuous_const.add continuous_snd).prodMk (continuous_exactElapsed_joint prior hD hmom hh))).sub
      ((Real.continuous_exp.comp continuous_snd).smul
        ((Channel.contDiff_posteriorMean_joint prior).continuous.comp (continuous_const.prodMk continuous_fst)))

theorem continuous_initial_iterated_velocity (k : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) h) :
    Continuous (fun z : EuclideanSpace ℝ ι =>
      iteratedDerivWithin k (exactCenteredVelocity prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z)
        (Icc (0:ℝ) h) t) := by
  have he : (fun z : EuclideanSpace ℝ ι =>
      iteratedDerivWithin k (exactCenteredVelocity prior hD hmom (le_add_of_nonneg_right (a:=s) hh.le) z)
        (Icc (0:ℝ) h) t)=(fun z => flowCenteredJet prior (s:=s) hD hmom hh k z t):=
    funext (fun z => exactCenteredVelocity_iterated_eq_jet prior hD hmom hh k z ht)
  rw [he]
  exact (continuous_flowCenteredJet prior (s:=s) hD hmom hh k).comp (continuous_id.prodMk continuous_const)

end SqrtDiffusion.CurrentUpper
