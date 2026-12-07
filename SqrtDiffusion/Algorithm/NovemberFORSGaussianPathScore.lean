import SqrtDiffusion.Algorithm.NovemberFORSGaussianPath
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferCore

/-! # Directional score error in the FORS path

The point and velocity product law removes any ambient dimension from the
directional second moment. The bounded version additionally allows the
score error field to be unbounded and need not assume any integrability of it. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion.Simulation
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem std_var_inner (u : V) :
    (∫ v, ⟪v,u⟫ ^ 2 ∂stdGaussian V) = ‖u‖ ^ 2 := by
  have h := variance_dual_stdGaussian (innerSL ℝ u)
  rw [variance_of_integral_eq_zero (by fun_prop) (integral_strongDual_stdGaussian _),
    innerSL_apply_norm] at h
  simpa only [innerSL_apply_apply, real_inner_comm u] using h

private theorem std_mem_inner (u : V) :
    MemLp (fun v : V => ⟪v,u⟫) 2 (stdGaussian V) := by
  have h := ((IsGaussian.hasGaussianLaw_id (μ := stdGaussian V)).map_fun (innerSL ℝ u)).memLp_two
  simpa only [id_eq,innerSL_apply_apply,real_inner_comm u] using h

theorem forsGaussian_integrable_inner_sq (u : V) (σ : ℝ) :
    Integrable (fun v : V => ⟪v,u⟫ ^ 2) (CCDR.forsGaussian 0 σ) := by
  unfold CCDR.forsGaussian
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, zero_add, real_inner_smul_left, mul_pow] using
    (std_mem_inner u).integrable_sq.const_mul (Real.sqrt σ ^ 2)

theorem forsGaussian_integral_inner_sq (u : V) {σ : ℝ} (hσ : 0 ≤ σ) :
    (∫ v, ⟪v,u⟫ ^ 2 ∂CCDR.forsGaussian 0 σ) = σ * ‖u‖^2 := by
  rw [CCDR.forsGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp only [zero_add, real_inner_smul_left, mul_pow, Real.sq_sqrt hσ, integral_const_mul,
    std_var_inner]

private theorem path_clip_le (x : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (max (-B) (min B x))^2 ≤ x^2 ∧ (max (-B) (min B x))^2 ≤ B^2 := by
  by_cases h1 : x ≤ -B
  · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1]
    exact ⟨by nlinarith [sq_nonneg (x+B), mul_nonneg hB (show 0 ≤ -x-B by linarith)], by simp⟩
  by_cases h2 : x ≤ B
  · rw [min_eq_right h2, max_eq_right (le_of_not_ge h1)]
    exact ⟨le_rfl, by nlinarith [mul_nonneg (show 0 ≤ x+B by linarith) (show 0 ≤ B-x by linarith)]⟩
  · rw [min_eq_left (le_of_not_ge h2), max_eq_right (by linarith)]
    exact ⟨by nlinarith [mul_nonneg (show 0 ≤ x+B by linarith) (show 0 ≤ x-B by linarith)], le_rfl⟩

private theorem integrable_path_clip {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : Measurable F) {B : ℝ} (hB : 0 ≤ B) :
    Integrable (fun w => (max (-B) (min B (F w)))^2) μ :=
  CCDR.fors_integrable_of_bound μ (by fun_prop) (b:=B^2) fun w => by
    rw [abs_of_nonneg (sq_nonneg (max (-B) (min B (F w))))]
    exact (path_clip_le (F w) hB).2

/-- Dimension-free conditional second moment. The extended integral gives
the identity without any a priori square-integrability assumption on `F`. -/
theorem factorPathPair_directional_sq (g : V) (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (F : V → V) (hF : Measurable F) :
    (∫⁻ w, ENNReal.ofReal (⟪(factorPathPair r w).2,F (factorPathPair r w).1⟫^2)
      ∂(CCDR.forsGaussian g τ).prod ((CCDR.forsGaussian 0 (τ/2)).prod (CCDR.forsGaussian g (τ/2)))) =
      ENNReal.ofReal (8*Real.pi^2/27*τ) * ∫⁻ p, ENNReal.ofReal (‖F p‖^2) ∂CCDR.forsGaussian g τ := by
  let σ := 8*Real.pi^2/27*τ
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hi (p : V) : (∫⁻ v, ENNReal.ofReal (⟪v,F p⟫^2) ∂CCDR.forsGaussian 0 σ) =
      ENNReal.ofReal σ * ENNReal.ofReal (‖F p‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (forsGaussian_integrable_inner_sq (F p) σ)
      (.of_forall fun _ => sq_nonneg _), forsGaussian_integral_inner_sq _ hσ, ENNReal.ofReal_mul hσ]
  let f := fun w : V × V => ENNReal.ofReal (⟪w.2,F w.1⟫^2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have h := (factorPathPair_hasLaw g r hτ).lintegral_comp hf.aemeasurable
  rw [h, lintegral_prod f hf.aemeasurable]
  change (∫⁻ p, ∫⁻ v, ENNReal.ofReal (⟪v,F p⟫^2) ∂CCDR.forsGaussian 0 σ ∂CCDR.forsGaussian g τ) = _
  simp_rw [hi]
  exact lintegral_const_mul _ (by fun_prop)

/-- Clipping before taking expectation gives the pointwise-truncated
score error used in CCDR Proposition F.2. The factor `8π²/27` is exact. -/
theorem factorPathPair_clipped_score_sq_le (g : V) (r : ℝ) {τ B : ℝ}
    (hτ : 0 ≤ τ) (hB : 0 ≤ B) (F : V → V) (hF : Measurable F) :
    (∫ w, (max (-B) (min B ⟪(factorPathPair r w).2,F (factorPathPair r w).1⟫))^2
      ∂(CCDR.forsGaussian g τ).prod ((CCDR.forsGaussian 0 (τ/2)).prod (CCDR.forsGaussian g (τ/2)))) ≤
      ∫ p, min (8*Real.pi^2/27*τ*‖F p‖^2) (B^2) ∂CCDR.forsGaussian g τ := by
  let σ := 8*Real.pi^2/27*τ
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  let G := CCDR.forsGaussian g τ
  let Z : Measure V := CCDR.forsGaussian 0 σ
  let f := fun w : V × V => (max (-B) (min B ⟪w.2,F w.1⟫))^2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hfi : Integrable f (G.prod Z) := integrable_path_clip _ (by fun_prop) hB
  have hi (p : V) : (∫ v, f (p,v) ∂Z) ≤ min (σ*‖F p‖^2) (B^2) := by
    have hfi' : Integrable (fun v : V => f (p,v)) Z := integrable_path_clip _ (by fun_prop) hB
    apply le_min
    · rw [← forsGaussian_integral_inner_sq (F p) hσ]
      exact integral_mono hfi' (forsGaussian_integrable_inner_sq (F p) σ)
        (fun v => (path_clip_le ⟪v,F p⟫ hB).1)
    · calc
        _ ≤ ∫ _ : V, B^2 ∂Z := integral_mono hfi' (integrable_const (B^2))
          (fun v => (path_clip_le ⟪v,F p⟫ hB).2)
        _ = _ := by simp
  have h := (factorPathPair_hasLaw g r hτ).integral_comp hf.aestronglyMeasurable
  change (∫ w, (f ∘ factorPathPair r) w ∂_) ≤ _
  rw [h, integral_prod f hfi]
  apply integral_mono hfi.integral_prod_left _ hi
  exact CCDR.fors_integrable_of_bound G (by fun_prop) (b:=B^2) fun p => by
    rw [abs_of_nonneg (le_min (by positivity) (sq_nonneg _))]
    exact min_le_right _ _

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
