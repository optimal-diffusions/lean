import SqrtDiffusion.Algorithm.NovemberFORSGaussianPathTape
import SqrtDiffusion.Channel.GaussianLinearMGF
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Exponential estimate for the physical FORS path direction

Conditioning on the interpolated point makes the direction a centered
one-dimensional Gaussian of variance `(8π²/27)τ‖F(p)‖²`. In particular the
one-sided Laplace transform is exact and the absolute-value version costs at
most a factor two. Tonelli gives the statements even if the field has no
integrable exponential moment. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion.Simulation
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The numerical variance coefficient in Lemma F.1 is strictly below three. -/
theorem pathVelocity_constant_lt_three : 8*Real.pi^2/27 < 3 := by
  nlinarith [Real.pi_lt_d2, mul_pos (sub_pos.mpr Real.pi_lt_d2)
    (show 0 < (3.15:ℝ)+Real.pi by positivity)]

theorem forsGaussian_lintegral_exp_inner (u : V) {σ : ℝ} (hσ : 0 ≤ σ) (s : ℝ) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (s*⟪v,u⟫)) ∂CCDR.forsGaussian 0 σ) =
      ENNReal.ofReal (Real.exp (s^2/2*σ*‖u‖^2)) := by
  unfold CCDR.forsGaussian
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  simp only [zero_add,real_inner_smul_left]
  have he (y : V) : s*(Real.sqrt σ * ⟪y,u⟫) = (s*Real.sqrt σ)*⟪u,y⟫ := by
    rw [real_inner_comm y u, mul_assoc]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (Channel.integrable_stdGaussian_exp_inner u (s*Real.sqrt σ))
    (.of_forall fun _ => (Real.exp_pos _).le), Channel.integral_stdGaussian_exp_inner,
    mul_pow, Real.sq_sqrt hσ]
  congr 2
  ring

/-- The exact signed directional Laplace transform under a product Gaussian
velocity law, even when either side is infinite. -/
theorem jointGaussian_path_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Measure V} {Y : Ω → V × V} {σ : ℝ} (hσ : 0 ≤ σ)
    (hY : HasLaw Y (G.prod (CCDR.forsGaussian 0 σ)) P)
    (s : ℝ) (F : V → V) (hF : Measurable F) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (s*⟪(Y w).2,F (Y w).1⟫)) ∂P) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (s^2/2*σ*‖F x‖^2)) ∂G := by
  let f := fun w : V × V => ENNReal.ofReal (Real.exp (s*⟪w.2,F w.1⟫))
  have hf : Measurable f := by dsimp [f]; fun_prop
  rw [hY.lintegral_comp hf.aemeasurable, lintegral_prod f hf.aemeasurable]
  exact lintegral_congr fun x => forsGaussian_lintegral_exp_inner (F x) hσ s

theorem jointGaussian_path_exp_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Measure V} {Y : Ω → V × V} {σ : ℝ} (hσ : 0 ≤ σ)
    (hY : HasLaw Y (G.prod (CCDR.forsGaussian 0 σ)) P)
    (s : ℝ) (F : V → V) (hF : Measurable F) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (s*|⟪(Y w).2,F (Y w).1⟫|)) ∂P) ≤
      2*∫⁻ x, ENNReal.ofReal (Real.exp (s^2/2*σ*‖F x‖^2)) ∂G := by
  let U := fun w : Ω => ⟪(Y w).2, F (Y w).1⟫
  have hU : AEMeasurable U P := (show Measurable (fun w : V × V => ⟪w.2,F w.1⟫) by fun_prop).comp_aemeasurable hY.aemeasurable
  have ha (z : ℝ) : Real.exp (s*|z|) ≤ Real.exp (s*z)+Real.exp ((-s)*z) := by
    simpa only [zero_add,zero_sub,neg_mul] using Channel.exp_add_abs_le 0 z s
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (s*U w)) + ENNReal.ofReal (Real.exp ((-s)*U w)) ∂P := by
      apply lintegral_mono
      intro w
      exact (ENNReal.ofReal_le_ofReal (ha (U w))).trans_eq (ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := by
      rw [lintegral_add_left' (by fun_prop), jointGaussian_path_exp hσ hY s F hF,
        jointGaussian_path_exp hσ hY (-s) F hF, neg_sq, two_mul]

/-- Fixed-time physical-draw estimate in CCDR Appendix F. -/
theorem factorPathPair_exp_abs_score_le (g : V) (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (s : ℝ) (F : V → V) (hF : Measurable F) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (s*|⟪(factorPathPair r w).2,F (factorPathPair r w).1⟫|))
      ∂(CCDR.forsGaussian g τ).prod ((CCDR.forsGaussian 0 (τ/2)).prod (CCDR.forsGaussian g (τ/2)))) ≤
      2*∫⁻ x, ENNReal.ofReal (Real.exp (s^2/2*(8*Real.pi^2/27*τ)*‖F x‖^2)) ∂CCDR.forsGaussian g τ :=
  jointGaussian_path_exp_abs_le (by positivity) (factorPathPair_hasLaw g r hτ) s F hF

/-- Independent physical proposal and actual random-time factor mark, in the
order of the step potential. Integrating out the marks does not cost a
dimension or any mesh factor. -/
theorem candidateTapePathPair_exp_abs_score_le (g : V) {τ : ℝ} (hτ : 0 ≤ τ)
    (s : ℝ) (F : V → V) (hF : Measurable F) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (s*|⟪(candidateTapePathPair g τ w).2,F (candidateTapePathPair g τ w).1⟫|))
      ∂(CCDR.forsGaussian g τ).prod (factorLaw d)) ≤
      2*∫⁻ x, ENNReal.ofReal (Real.exp (s^2/2*(8*Real.pi^2/27*τ)*‖F x‖^2)) ∂CCDR.forsGaussian g τ :=
  jointGaussian_path_exp_abs_le (by positivity)
    (measurePreserving_snd.fun_comp_hasLaw (candidateTapePathPair_joint_hasLaw g hτ)) s F hF

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
