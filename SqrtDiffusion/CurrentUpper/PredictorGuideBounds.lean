import SqrtDiffusion.CurrentUpper.GuideLocalBounds
import SqrtDiffusion.CurrentUpper.PredictorAC

/-! Borel and bounded forcing for the literal implemented right-cell speed. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Simulation.OneCoin SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal

theorem measurable_sourceRightGlue {d : ℕ} (clock : ℕ → ℝ) (cell : ℕ → ℝ → E d)
    (hc : ∀ i,Measurable (cell i)) (initial : E d) (N : ℕ) :
    Measurable (sourceRightGlue clock cell initial N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih => exact ih.ite (measurableSet_lt measurable_id measurable_const) (hc N)

theorem source_predictor_measurable {d : ℕ} {h : ℝ} (hh : 0<h)
    {m J r : ℕ} (hm : 0<m) (hr : 2*r^2≤m) (z cache : E d)
    (oracle : ℕ → E d → E d) :
    let mesh:=squareMesh h m J r hm hr
    let W:=squareWeights h m J r hm hr
    let raw:=sourceOracle mesh cache oracle
    let N:=(J+1)*m
    Measurable (sourceRightGlue mesh.time (causalPoint mesh W z cache raw) z N) ∧
      Measurable (sourceRightGlue mesh.time (causalVelocity mesh W z cache raw) 0 N) := by
  intro mesh W raw N
  constructor
  · apply measurable_sourceRightGlue
    intro i
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hasDerivAt_causalPoint mesh W z cache raw i t (ne_of_gt (elapsedTime_lt_succ hh hm J i))).continuousAt
  · apply measurable_sourceRightGlue
    intro i
    exact (continuous_causalVelocity mesh W z cache raw i (fun j => by
      unfold W squareWeights lagrangeWeight
      fun_prop)).measurable

theorem guideForce_bound_on_panel {d : ℕ} {eta h M : ℝ} (he0 : 0≤eta) (he1 : eta≤1)
    (hh : h≤1/8) (hM : 0≤M) (cache : E d) (speed : ℝ → E d)
    (hb : ∀ t∈Icc (0:ℝ) h,‖speed t‖≤M) {t : ℝ} (ht : t∈Icc (0:ℝ) h) :
    ‖boundedGuideForce eta cache speed t‖≤M+3*Real.exp h*‖cache‖ := by
  let v:=(Icc (0:ℝ) h).indicator speed
  have hv (u : ℝ) : ‖v u‖≤M := by
    by_cases hu : u∈Icc (0:ℝ) h
    · simpa only [v,indicator_of_mem hu] using hb u hu
    · simpa only [v,indicator_of_notMem hu,norm_zero] using hM
  have hlag : lag eta t∈Icc (0:ℝ) h := by
    unfold lag
    constructor
    · exact mul_nonneg (sub_nonneg.mpr he1) ht.1
    · have H:=mul_le_mul_of_nonneg_right (by linarith only [he0] : 1-eta≤1) ht.1
      nlinarith only [H,ht.2]
  have H:=boundedGuideForce_bound he0 he1 hh cache v hv ht
  simpa only [boundedGuideForce,v,indicator_of_mem hlag] using H

theorem source_speed_bound {d : ℕ} {h eps K : ℝ}
    (mean speed : ℝ → E d) (cache : E d)
    (hm : ∀ t∈Icc (0:ℝ) h,‖mean t-Real.exp t • cache‖≤K)
    (hv : ∀ t∈Icc (0:ℝ) h,‖mean t-speed t‖≤eps) :
    ∀ t∈Icc (0:ℝ) h,‖speed t‖≤eps+K+Real.exp h*‖cache‖ := by
  intro t ht
  have h1:=norm_le_norm_sub_add (speed t) (mean t)
  have h2:=norm_le_norm_sub_add (mean t) (Real.exp t • cache)
  rw [norm_sub_rev] at h1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at h2
  have he:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (norm_nonneg cache)
  linarith only [h1,h2,hm t ht,hv t ht,he]

end SqrtDiffusion.CurrentUpper
