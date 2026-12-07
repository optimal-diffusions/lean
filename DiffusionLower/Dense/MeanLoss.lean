import DiffusionLower.Dense.Bias
import DiffusionLower.Dense.VarianceLoss

/-!
# Actual dense mean loss

The fluctuation, bias, covariance, and observation moments all concern the
literal constructed measures. Finite-book domination proves true joint
integrability before exchanging book and observation integrals.
-/

namespace DiffusionLower.Dense

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace BigOperators

/-- The fixed absolute mean-loss constant, chosen from the actual cutoff bias. -/
noncomputable def meanLossConstant : ℝ := 8+2*biasConstant

theorem meanLossConstant_pos : 0 < meanLossConstant := by
  unfold meanLossConstant
  linarith [biasConstant_nonneg]

/-- The actual posterior covariance trace, obtained by summing exact coordinate
variances. This dimension sum is in the fluctuation term, never in the bias. -/
theorem posterior_residual_energy_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    (∫ y, ‖y-referenceMean m t x‖^2 ∂PhysicalChannel.posterior (Cloud.reference m) t x) ≤
      (m : ℝ)*t/(1+t) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.reference m) t x
  let P := PhysicalChannel.posterior (Cloud.reference m) t x
  have hY := memLp_id_referencePosterior hm t x
  have hmean (j : Fin m) : referenceMean m t x j = ∫ y, y j ∂P :=
    eval_integral_piLp (hY.integrable (by norm_num)).eval_piLp j
  have he : (∫ y, ‖y-referenceMean m t x‖^2 ∂P) =
      ∑ j : Fin m, variance (fun y => y j) P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, hmean]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      exact (variance_eq_integral (hY.eval_piLp j).aemeasurable).symm
    · intro j _
      exact ((hY.eval_piLp j).sub (memLp_const _)).integrable_sq
  rw [he]
  calc
    _ ≤ ∑ _j : Fin m, t/(1+t) := by
      apply Finset.sum_le_sum
      intro j _
      have h := covariance_le_referencePosterior hm ht x (EuclideanSpace.basisFun (Fin m) ℝ j)
      simp only [EuclideanSpace.basisFun_inner] at h
      simpa [P] using h
    _ = _ := by simp; ring

/-- Actual fluctuation plus actual bias controls the book numerator energy. -/
theorem book_numerator_energy_le {m : ℕ} (hm : 1 ≤ m) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc m) :
    (∫ C : Book m, ‖removedNumerator C K t x‖^2 ∂bookLaw m) ≤
      4*K*((m : ℝ)*t/(1+t))+‖removedNumeratorMean m K t x‖^2 := by
  rw [removedNumerator_energy_eq_centered_add_bias hm hK ht x]
  apply add_le_add ((removedNumerator_centered_energy_le hm hK ht x).trans ?_) le_rfl
  exact mul_le_mul_of_nonneg_left (posterior_residual_energy_le hm ht x) (by positivity)

private theorem integrable_book_observation_of_bound {m : ℕ} (hm : 1 ≤ m)
    {t B : ℝ} (ht : 0 < t) {F : Book m × Euc m → ℝ} (hF : Measurable F)
    (hbound : ∀ C x, |F (C,x)| ≤ B*referenceDensity m t x) :
    Integrable F ((bookLaw m).prod volume) := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := isProbabilityMeasure_bookLaw hm
  have hi := ((PhysicalChannel.integrable_smoothedDensity (Cloud.reference m) ht).const_mul B).comp_snd
    (bookLaw m)
  apply hi.mono' hF.aestronglyMeasurable
  exact .of_forall (fun p => by simpa only [Real.norm_eq_abs, referenceDensity] using hbound p.1 p.2)

/-- Genuine joint integrability of the actual density-weighted numerator energy. -/
theorem integrable_book_numerator_energy {m : ℕ} (hm : 1 ≤ m) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) :
    Integrable (fun p : Book m × Euc m =>
      referenceDensity m t p.2*‖removedNumerator p.1 K t p.2‖^2) ((bookLaw m).prod volume) := by
  let B : ℝ := Fintype.card (WordIndex m)*(2*K)*(6*Real.sqrt m)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply integrable_book_observation_of_bound hm ht (B := B^2) ?_ ?_
  · exact (((measurable_referenceDensity hm).comp
      (show Measurable (fun p : Book m × Euc m => (t,p.2)) from by fun_prop)).mul
      (((measurable_removedNumerator hm K).comp
        (show Measurable (fun p : Book m × Euc m => (p.1,(t,p.2))) from by fun_prop)).norm.pow_const 2))
  · intro C x
    rw [abs_of_nonneg (mul_nonneg (referenceDensity_pos hm ht x).le (sq_nonneg _))]
    have hsq : ‖removedNumerator C K t x‖^2 ≤ B^2 :=
      (sq_le_sq₀ (norm_nonneg _) hB).mpr (norm_removedNumerator_le hm C hK ht x)
    nlinarith [mul_le_mul_of_nonneg_left hsq (referenceDensity_pos hm ht x).le]

/-- Genuine joint integrability of the literal loss integrand. -/
theorem integrable_book_lossIntegrand {m : ℕ} (hm : 1 ≤ m) {beta K t : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K) (ht : 0 < t) :
    Integrable (fun p : Book m × Euc m => lossIntegrand p.1 beta K t p.2)
      ((bookLaw m).prod volume) := by
  apply integrable_book_observation_of_bound hm ht
    (B := 2*(Fintype.card (WordIndex m)*(2*K)*(6*Real.sqrt m))^2) ?_ ?_
  · exact (measurable_lossIntegrand hm beta K).comp
      (show Measurable (fun p : Book m × Euc m => (p.1,(t,p.2))) from by fun_prop)
  · intro C x
    rw [abs_of_nonneg (lossIntegrand_nonneg hm C hbeta hbeta' K ht x)]
    exact lossIntegrand_le hm C hbeta hbeta' hK ht x

/-- The denominator certificate compares the literal loss integrand with the
actual density-weighted numerator energy. -/
theorem lossIntegrand_le_two_numerator_energy {m : ℕ} (hm : 1 ≤ m) (C : Book m)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (K : ℝ) (ht : 0 < t) (x : Euc m) :
    lossIntegrand C beta K t x ≤ 2*(referenceDensity m t x*‖removedNumerator C K t x‖^2) := by
  have hΛ := half_le_likelihoodRatio hm C hbeta hbeta' ht x
  have hΛ0 : 0 < likelihoodRatio C beta t x := lt_of_lt_of_le (by norm_num) hΛ
  unfold lossIntegrand
  apply (div_le_iff₀ hΛ0).2
  have hnonneg : 0 ≤ referenceDensity m t x*‖removedNumerator C K t x‖^2 :=
    mul_nonneg (referenceDensity_pos hm ht x).le (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hΛ hnonneg]

/-- Integrating the exact fluctuation/bias splitting against the observation
density gives the actual numerator-energy estimate. -/
theorem integrated_book_numerator_energy_le {m : ℕ} (hm : 1 ≤ m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    (∫ p : Book m × Euc m,
      referenceDensity m t p.2*‖removedNumerator p.1 K t p.2‖^2 ∂(bookLaw m).prod volume) ≤
      4*K*((m : ℝ)*t/(1+t))+biasConstant*(m : ℝ)*t/(1+t)^2 := by
  have := Cloud.isProbabilityMeasure_reference hm
  have := isProbabilityMeasure_bookLaw hm
  have hJ := integrable_book_numerator_energy hm hK ht
  have hBias := integrable_referenceDensity_mul_bias hm hK ht
  have hconst := (PhysicalChannel.integrable_smoothedDensity (Cloud.reference m) ht).const_mul
    (4*K*((m : ℝ)*t/(1+t)))
  have hbound := integral_mono hJ.integral_prod_right (hconst.add hBias) (fun x => by
    simp only [Pi.add_apply]
    rw [integral_const_mul]
    have h := mul_le_mul_of_nonneg_left (book_numerator_energy_le hm hK ht x)
      (referenceDensity_pos hm ht x).le
    simpa only [referenceDensity, mul_add, mul_comm, mul_left_comm, mul_assoc] using h)
  rw [integral_prod_symm _ hJ]
  apply hbound.trans
  simp only [Pi.add_apply]
  rw [integral_add hconst hBias, integral_const_mul,
    PhysicalChannel.integral_smoothedDensity _ ht, mul_one]
  exact add_le_add le_rfl (integrated_bias_le hm hK ht)

/-- Genuine book integrability of the actual loss follows from its true joint
integrability before the defining observation integrals are exchanged. -/
theorem integrable_loss_book {m : ℕ} (hm : 1 ≤ m)
    {beta K t0 t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 0 < K) (ht : 0 < t) :
    Integrable (fun C : Book m => loss C beta K t0 t) (bookLaw m) :=
  (integrable_book_lossIntegrand hm hbeta hbeta' hK ht).integral_prod_left.const_mul _

/-- The exact intermediate source bound, before scalar parameter simplification. -/
theorem mean_loss_le_intermediate {m : ℕ} (hm : 1 ≤ m)
    {beta K t0 t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 0 < K) (ht0 : 0 < t0) (ht : 0 < t) :
    (∫ C : Book m, loss C beta K t0 t ∂bookLaw m) ≤
      2*(beta/(m : ℝ))^2/(t+t0)*
        (4*K*((m : ℝ)*t/(1+t))+biasConstant*(m : ℝ)*t/(1+t)^2) := by
  have := isProbabilityMeasure_bookLaw hm
  have hJ := integrable_book_lossIntegrand hm hbeta hbeta' hK ht
  have hV := integrable_book_numerator_energy hm hK ht
  have hbound := integral_mono hJ (hV.const_mul 2)
    (fun p => lossIntegrand_le_two_numerator_energy hm p.1 hbeta hbeta' K ht p.2)
  have he : (∫ C : Book m, loss C beta K t0 t ∂bookLaw m) =
      (omega m beta)^2/(t+t0) *
        ∫ p : Book m × Euc m, lossIntegrand p.1 beta K t p.2 ∂(bookLaw m).prod volume := by
    rw [integral_prod _ hJ]
    exact integral_const_mul _ _
  rw [he]
  apply (mul_le_mul_of_nonneg_left hbound (by positivity)).trans
  rw [integral_const_mul]
  have henergy := integrated_book_numerator_energy_le hm hK ht
  have h := mul_le_mul_of_nonneg_left henergy
    (show 0 ≤ 2*(omega m beta)^2/(t+t0) by positivity)
  convert h using 1 <;> unfold omega <;> ring

/-- Mean half of `lem:dense-loss`, for the literal physical loss under the
actual independent book law, with one absolute parameter-free constant. -/
theorem mean_loss_le {m : ℕ} (hm : 1 ≤ m)
    {beta K t0 t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 1 ≤ K) (ht0 : 0 < t0) (ht : 0 < t) :
    (∫ C : Book m, loss C beta K t0 t ∂bookLaw m) ≤
      meanLossConstant*beta^2*K/(m : ℝ) := by
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num) hK
  apply (mean_loss_le_intermediate hm hbeta hbeta' hK0 ht0 ht).trans
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have htp : 0 < 1+t := by positivity
  have hd : 0 < t+t0 := by positivity
  have htime : t/(t+t0) ≤ 1 := (div_le_one hd).2 (by linarith)
  have htone : 1/(1+t) ≤ 1 := (div_le_one htp).2 (by linarith)
  have htone2 : 1/(1+t)^2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos htp)).2
    nlinarith
  have hmain : (4*K/(1+t)+biasConstant/(1+t)^2) ≤ (4+biasConstant)*K := by
    have h1 := mul_le_mul_of_nonneg_left htone (show 0 ≤ 4*K by positivity)
    have h2 := mul_le_mul_of_nonneg_left htone2 biasConstant_nonneg
    have h3 := mul_le_mul_of_nonneg_left hK biasConstant_nonneg
    simp only [mul_one, mul_one_div] at h1 h2 h3
    nlinarith
  have hfactor : 0 ≤ 2*beta^2/(m : ℝ) := by positivity
  have hsum0 : 0 ≤ 4*K/(1+t)+biasConstant/(1+t)^2 := by
    exact add_nonneg (by positivity) (div_nonneg biasConstant_nonneg (sq_nonneg _))
  have hscale := mul_le_mul_of_nonneg_left
    (mul_le_mul htime hmain hsum0 (by norm_num : (0 : ℝ) ≤ 1)) hfactor
  unfold meanLossConstant
  convert hscale using 1 <;> field_simp
  ring

end DiffusionLower.Dense
