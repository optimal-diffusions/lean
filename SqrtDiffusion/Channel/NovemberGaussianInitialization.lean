import SqrtDiffusion.Channel.Posterior
import SqrtDiffusion.Posterior.GaussianTranslationDensity
import SqrtDiffusion.Probability.AdaptiveHellingerSharedRecording
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic.Linarith

/-! The literal November initialization error for arbitrary, possibly
singular priors. Direct Gaussian affinity and data processing give the
unhalved Hellinger estimate without a KL or density assumption on the prior.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Channel
open SqrtDiffusion.Posterior SqrtDiffusion.Probability

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- The exact unhalved Hellinger square of a deterministic translation. -/
theorem squaredHellinger_translate_stdGaussian (m : E) :
    squaredHellinger ((stdGaussian E).map (fun g => m+g)) γ = 2-2*Real.exp (-‖m‖^2/8) := by
  rw [squaredHellinger_comm, squaredHellinger_eq_two_sub_integral_sqrtDensity]
  have hd : Measurable (fun g : E => ENNReal.ofReal (gaussianExponential 1 g m)) := by
    unfold gaussianExponential
    fun_prop
  have hr : sqrtDensity ((stdGaussian E).map (fun g => m+g)) γ =ᵐ[γ]
      fun g => gaussianExponential (1/2) g m * Real.exp (-‖m‖^2/8) := by
    rw [map_add_stdGaussian_eq_withDensity]
    filter_upwards [Measure.rnDeriv_withDensity γ hd] with g hg
    unfold sqrtDensity
    rw [hg, ENNReal.toReal_ofReal (by unfold gaussianExponential; positivity)]
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by unfold gaussianExponential; positivity)).mpr
    simp only [gaussianExponential, ← Real.exp_add, one_mul, one_pow]
    congr 1
    ring
  rw [integral_congr_ae hr, integral_mul_const, integral_gaussianExponential, one_mul]

private def gaussianShiftKernel (a : ℝ) : Kernel E E :=
  ((Kernel.id : Kernel E E) ×ₖ Kernel.const E γ).map (fun p : E × E => a • p.1+p.2)

private instance gaussianShiftKernel_isMarkov (a : ℝ) :
    IsMarkovKernel (gaussianShiftKernel (ι := ι) a) := by
  unfold gaussianShiftKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

private theorem gaussianShiftKernel_apply (a : ℝ) (x : E) :
    gaussianShiftKernel a x = (stdGaussian E).map (fun g => a • x+g) := by
  unfold gaussianShiftKernel
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem gaussianShiftKernel_output (prior : Measure E) [IsProbabilityMeasure prior] (a : ℝ) :
    ((prior ⊗ₘ gaussianShiftKernel a).map Prod.snd) = scaledOutput prior a := by
  change (prior ⊗ₘ gaussianShiftKernel a).snd = _
  rw [Measure.snd_compProd]
  ext s hs
  have hmap : Measurable (fun p : E × E => a • p.1+p.2) := by fun_prop
  rw [Measure.bind_apply hs (gaussianShiftKernel a).aemeasurable, scaledOutput,
    Measure.map_apply hmap hs, Measure.prod_apply (hmap hs)]
  apply lintegral_congr
  intro x
  rw [gaussianShiftKernel_apply, Measure.map_apply (by fun_prop) hs]
  rfl

private instance scaledOutput_isProbability (prior : Measure E) [IsProbabilityMeasure prior]
    (a : ℝ) : IsProbabilityMeasure (scaledOutput prior a) := by
  unfold scaledOutput
  infer_instance

/-- Lift to a common prior marginal and drop the signal coordinate.
The right side averages the exact translation losses; the prior need not
have a density or any moments at this step. -/
theorem squaredHellinger_scaledOutput_stdGaussian_le_average (prior : Measure E)
    [IsProbabilityMeasure prior] (a : ℝ) :
    squaredHellinger (scaledOutput prior a) γ ≤
      ∫ x, (2-2*Real.exp (-‖a • x‖^2/8)) ∂prior := by
  let K : Kernel E E := gaussianShiftKernel a
  let K0 : Kernel E E := Kernel.const E γ
  let : IsMarkovKernel K := gaussianShiftKernel_isMarkov a
  let : IsMarkovKernel K0 := by unfold K0; infer_instance
  have h0 : (prior ⊗ₘ K0).map Prod.snd = γ := by
    change (prior ⊗ₘ K0).snd = _
    rw [Measure.snd_compProd]
    simp [K0, Measure.const_comp]
  calc
    _ ≤ squaredHellinger (prior ⊗ₘ K) (prior ⊗ₘ K0) := by
      simpa only [K, gaussianShiftKernel_output prior a, h0] using
        squaredHellinger_map_le (prior ⊗ₘ K) (prior ⊗ₘ K0) Prod.snd measurable_snd
    _ = ∫ x, squaredHellinger (K x) (K0 x) ∂prior :=
      squaredHellinger_compProd_shared_marginal prior K K0
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simpa only [K,K0,gaussianShiftKernel_apply,Kernel.const_apply] using
          squaredHellinger_translate_stdGaussian (a • x)

/-- Exact coefficient `1/4` in the second-moment bound. The input matches
the finite `lintegral` budget of the actual analytic reverse grid, and does
not treat undefined Bochner integrals as moment bounds. -/
theorem squaredHellinger_scaledOutput_stdGaussian_le_moment (prior : Measure E)
    [IsProbabilityMeasure prior] (a : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal d) :
    squaredHellinger (scaledOutput prior a) γ ≤ a^2*d/4 := by
  have hn : 0 ≤ᵐ[prior] (fun x : E => ‖x‖^2) := Filter.Eventually.of_forall fun x => sq_nonneg ‖x‖
  have hI : Integrable (fun x : E => ‖x‖^2) prior :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hn).mp
      (ne_of_lt (hm.trans_lt ENNReal.ofReal_lt_top))
  have hM : (∫ x : E, ‖x‖^2 ∂prior) ≤ d := (ENNReal.ofReal_le_ofReal_iff hd).mp (by
    rw [ofReal_integral_eq_lintegral_ofReal hI hn]; exact hm)
  have hrow (x : E) : 2-2*Real.exp (-‖a • x‖^2/8) ≤ (a^2/4)*‖x‖^2 := by
    have h := Real.add_one_le_exp (-‖a • x‖^2/8)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h ⊢
    nlinarith only [h]
  have hIntRows : Integrable (fun x : E => 2-2*Real.exp (-‖a • x‖^2/8)) prior := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    exact Filter.Eventually.of_forall fun x => by
      have he : Real.exp (-‖a • x‖^2/8) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
      have hs : 0 ≤ 2-2*Real.exp (-‖a • x‖^2/8) := by linarith only [he]
      rw [Real.norm_eq_abs, abs_of_nonneg hs]
      linarith only [(Real.exp_pos (-‖a • x‖^2/8)).le]
  calc
    _ ≤ ∫ x, (2-2*Real.exp (-‖a • x‖^2/8)) ∂prior :=
      squaredHellinger_scaledOutput_stdGaussian_le_average prior a
    _ ≤ ∫ x : E, (a^2/4)*‖x‖^2 ∂prior := integral_mono hIntRows (hI.const_mul _) hrow
    _ = (a^2/4)*(∫ x : E, ‖x‖^2 ∂prior) := integral_const_mul _ _
    _ ≤ (a^2/4)*d := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = _ := by ring

/-- The normalized starting channel at variance `T`. -/
theorem squaredHellinger_initial_variance_stdGaussian_le (prior : Measure E)
    [IsProbabilityMeasure prior] {d T : ℝ} (hd : 0 ≤ d) (hT : 0 < T)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal d) :
    squaredHellinger (outputLaw prior (-(1/2:ℝ)*Real.log T)) γ ≤ d/(4*T) := by
  have h := squaredHellinger_scaledOutput_stdGaussian_le_moment prior
    (Real.exp (-(1/2:ℝ)*Real.log T)) hd hm
  have he : (Real.exp (-(1/2:ℝ)*Real.log T))^2 = T⁻¹ := by
    rw [sq,← Real.exp_add,show -(1/2:ℝ)*Real.log T+(-(1/2:ℝ)*Real.log T) = -Real.log T by ring,
      Real.exp_neg,Real.exp_log hT]
  rw [he] at h
  change squaredHellinger (scaledOutput prior (Real.exp (-(1/2:ℝ)*Real.log T))) γ ≤ _
  exact h.trans_eq (by field_simp)

/-- The actual manuscript choice `T=C_T d/ξ²`, `u_min=−log(T)/2`.
This is stronger than the manuscript's `ξ²/(2 C_T)` KL-based H² budget. -/
theorem squaredHellinger_paper_initial_stdGaussian_le (prior : Measure E)
    [IsProbabilityMeasure prior] {d Cₜ ξ : ℝ} (hd : 0 < d) (hCₜ : 0 < Cₜ) (hξ : 0 < ξ)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal d) :
    let T := Cₜ*d/ξ^2
    let umin := -(1/2:ℝ)*Real.log T
    squaredHellinger (outputLaw prior umin) γ ≤ ξ^2/(4*Cₜ) := by
  dsimp only
  have h := squaredHellinger_initial_variance_stdGaussian_le prior hd.le
    (show 0 < Cₜ*d/ξ^2 by positivity) hm
  exact h.trans_eq (by field_simp)

end SqrtDiffusion.Channel
