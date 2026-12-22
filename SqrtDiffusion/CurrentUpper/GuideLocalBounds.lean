import SqrtDiffusion.CurrentUpper.DriftCoefficients
import SqrtDiffusion.CurrentUpper.GuideMean
import SqrtDiffusion.Corrector.NovemberComputedOverflow

/-! The retained Borel velocity bound supplies the actual reference forcing
bound and local bounds for both the Gaussian and true residual drifts. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Simulation.OneCoin SqrtDiffusion.Diffusion
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open scoped ENNReal

theorem boundedGuideForce_bound {d : ℕ} {eta h M : ℝ} (he0 : 0≤eta) (he1 : eta≤1)
    (hh : h≤1/8) (cache : E d) (v : ℝ → E d) (hb : ∀ t,‖v t‖≤M)
    {t : ℝ} (ht : t∈Icc (0:ℝ) h) :
    ‖boundedGuideForce eta cache v t‖≤M+3*Real.exp h*‖cache‖ := by
  have hlag : lag eta t≤h := by
    have H:=mul_le_mul_of_nonneg_right (by linarith only [he0] : 1-eta≤1) ht.1
    dsimp only [lag]
    nlinarith only [H,ht.2]
  have hc1 : |(1+eta)*Real.exp t|≤2*Real.exp h := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith only [he1] : 1+eta≤2) (Real.exp_le_exp.mpr ht.2)
      (Real.exp_pos _).le (by norm_num : (0:ℝ)≤2)
  have hc2 : |(1-eta)*(scale eta t)⁻¹|≤1:=
    (drift_coefficient_bounds he0 he1 ht.1 (ht.2.trans hh)).2.2.trans (by linarith only [he0])
  have hd : ‖v (lag eta t)-Real.exp (lag eta t) • cache‖≤M+Real.exp h*‖cache‖ := by
    refine (norm_sub_le _ _).trans (add_le_add (hb _) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlag) (norm_nonneg _)
  unfold boundedGuideForce forcing
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have H1:=mul_le_mul_of_nonneg_right hc1 (norm_nonneg cache)
  have H2:=mul_le_mul hc2 hd (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  nlinarith only [H1,H2]

theorem reference_and_residual_local_bounds {d : ℕ} {h eta : ℝ}
    (prior : Measure (E d)) [IsProbabilityMeasure prior] {Dprior : ℝ}
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (s : ℝ) (force : ℝ → E d) (hf : Measurable force)
    (hbound : ∃ C : ℝ,0≤C ∧ ∀ t∈Icc (0:ℝ) h,‖force t‖≤C) :
    Measurable (fun p : Icc (0:ℝ) h × E d => force p.1-eta • p.2) ∧
      IsLocallyBoundedDrift h (fun t y => force t-eta • y) ∧
      Measurable (fun p : Icc (0:ℝ) h × E d =>
        (1+eta) • Channel.posteriorMean prior (s+p.1) p.2-force p.1) ∧
      IsLocallyBoundedDrift h (fun t y => (1+eta) • Channel.posteriorMean prior (s+t) y-force t) := by
  have hF : Measurable (fun p : Icc (0:ℝ) h × E d => force p.1):=
    hf.comp (measurable_subtype_coe.comp measurable_fst)
  have hpost : Continuous (fun p : ℝ × E d => (1+eta) • Channel.posteriorMean prior (s+p.1) p.2) := by
    have hpair : Continuous (fun p : ℝ × E d => (s+p.1,p.2)):=by fun_prop
    exact ((continuous_posteriorMean_joint prior (memLp_prior_of_nn_moment prior hm)).comp hpair).const_smul (1+eta)
  have hpairR : Continuous (fun p : Icc (0:ℝ) h × E d => ((p.1:ℝ),p.2)):=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hpostR := hpost.comp hpairR
  refine ⟨hF.sub (measurable_snd.const_smul eta),?_,hpostR.measurable.sub hF,?_⟩
  · have H:=locallyBounded_add_bounded_time force (fun _ y => -(eta • y))
      ((continuous_snd.const_smul eta).neg) hbound
    simpa only [sub_eq_add_neg,add_comm] using H
  · have H:=locallyBounded_add_bounded_time (fun t => -force t)
      (fun t y => (1+eta) • Channel.posteriorMean prior (s+t) y) hpost
      (by obtain ⟨C,hC,hb⟩:=hbound; exact ⟨C,hC,fun t ht => by simpa only [norm_neg] using hb t ht⟩)
    simpa only [sub_eq_add_neg] using H

end SqrtDiffusion.CurrentUpper
