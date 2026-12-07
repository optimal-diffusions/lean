import DiffusionLower.Dense.RevisedBias

/-!
# Expected actual loss of the revised dense book

This is Lemma 4.6 before replacing the exact cloud multiplicity M by its
absolute linear floor in the distinct ambient dimension d.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense (omega)

noncomputable def meanLossConstant : ℝ := 8+2*biasConstant

theorem meanLossConstant_pos : 0 < meanLossConstant := by
  unfold meanLossConstant
  linarith [biasConstant_nonneg]

/-- The actual posterior covariance trace, obtained by summing exact coordinate
variances. This dimension sum is in the fluctuation term, never in the bias. -/
theorem posterior_residual_energy_le {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : 0 < t) (x : Euc d) :
    (∫ y, ‖y-referenceMean d t x‖^2 ∂PhysicalChannel.posterior (Cloud.Revised.reference d) t x) ≤
      (d : ℝ)*t/(1+t) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  have := PhysicalChannel.isProbabilityMeasure_posterior (Cloud.Revised.reference d) t x
  let P := PhysicalChannel.posterior (Cloud.Revised.reference d) t x
  have hb := (PhysicalChannel.posterior_absolutelyContinuous (Cloud.Revised.reference d) t x).ae_le
    (Cloud.Revised.ae_norm_reference_le d)
  have hY : MemLp (id : Euc d → Euc d) 2 P := MemLp.of_bound (by fun_prop) _ hb
  have hmean (j : Fin d) : referenceMean d t x j = ∫ y, y j ∂P :=
    eval_integral_piLp (hY.integrable (by norm_num)).eval_piLp j
  have he : (∫ y, ‖y-referenceMean d t x‖^2 ∂P) =
      ∑ j : Fin d, variance (fun y => y j) P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, hmean]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      exact (variance_eq_integral (hY.eval_piLp j).aemeasurable).symm
    · intro j _
      exact ((hY.eval_piLp j).sub (memLp_const _)).integrable_sq
  rw [he]
  calc
    _ ≤ ∑ _j : Fin d, t/(1+t) := by
      apply Finset.sum_le_sum
      intro j _
      have h := Cloud.Revised.covariance_le_posterior (by omega : 1 ≤ d) ht x (EuclideanSpace.basisFun (Fin d) ℝ j)
      simp only [EuclideanSpace.basisFun_inner] at h
      rw [← Cloud.Revised.physicalPosterior_eq_posterior ht x] at h
      simpa [P] using h
    _ = _ := by simp; ring

/-- Actual fluctuation plus actual bias controls the book numerator energy. -/
theorem book_numerator_energy_le {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) (x : Euc d) :
    (∫ C : Book d M, ‖removedNumerator C K t x‖^2 ∂bookLaw d M) ≤
      (4*K+biasConstant)*((d : ℝ)*t/(1+t)) := by
  rw [removedNumerator_energy_eq_centered_add_bias hd hK ht x]
  rw [add_mul]
  exact add_le_add ((removedNumerator_centered_energy_le hd hK ht x).trans
    (mul_le_mul_of_nonneg_left (posterior_residual_energy_le hd ht x) (by positivity)))
    (norm_removedNumeratorMean_sq_le hd hK ht x)

private theorem integrable_book_observation_of_bound {d M : ℕ} (hd : 0 < d)
    {t B : ℝ} (ht : 0 < t) {F : Book d M × Euc d → ℝ} (hF : Measurable F)
    (hbound : ∀ C x, |F (C,x)| ≤ B*referenceDensity d t x) :
    Integrable F ((bookLaw d M).prod volume) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  let _ := isProbabilityMeasure_bookLaw hd M
  have hi := ((PhysicalChannel.integrable_smoothedDensity (Cloud.Revised.reference d) ht).const_mul B).comp_snd
    (bookLaw d M)
  apply hi.mono' hF.aestronglyMeasurable
  exact .of_forall (fun p => by simpa only [Real.norm_eq_abs, referenceDensity] using hbound p.1 p.2)

/-- Genuine joint integrability of the actual density-weighted numerator energy. -/
theorem integrable_book_numerator_energy {d M : ℕ} (hd : 0 < d) {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) :
    Integrable (fun p : Book d M × Euc d =>
      referenceDensity d t p.2*‖removedNumerator p.1 K t p.2‖^2) ((bookLaw d M).prod volume) := by
  let B : ℝ := Fintype.card (WordIndex M)*(2*K)*(2*Real.sqrt d)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply integrable_book_observation_of_bound hd ht (B := B^2) ?_ ?_
  · exact (((measurable_referenceDensity hd).comp
      (show Measurable (fun p : Book d M × Euc d => (t,p.2)) from by fun_prop)).mul
      (((measurable_removedNumerator hd K).comp
        (show Measurable (fun p : Book d M × Euc d => (p.1,(t,p.2))) from by fun_prop)).norm.pow_const 2))
  · intro C x
    rw [abs_of_nonneg (mul_nonneg (referenceDensity_pos hd ht x).le (sq_nonneg _))]
    have hsq : ‖removedNumerator C K t x‖^2 ≤ B^2 :=
      (sq_le_sq₀ (norm_nonneg _) hB).mpr (norm_removedNumerator_le hd C hK ht x)
    nlinarith [mul_le_mul_of_nonneg_left hsq (referenceDensity_pos hd ht x).le]

/-- Genuine joint integrability of the literal loss integrand. -/
theorem integrable_book_lossIntegrand {d M : ℕ} (hd : 0 < d) {beta K t : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K) (ht : 0 < t) :
    Integrable (fun p : Book d M × Euc d => lossIntegrand p.1 beta K t p.2)
      ((bookLaw d M).prod volume) := by
  apply integrable_book_observation_of_bound hd ht
    (B := 2*(Fintype.card (WordIndex M)*(2*K)*(2*Real.sqrt d))^2) ?_ ?_
  · exact (measurable_lossIntegrand hd beta K).comp
      (show Measurable (fun p : Book d M × Euc d => (p.1,(t,p.2))) from by fun_prop)
  · intro C x
    rw [abs_of_nonneg (lossIntegrand_nonneg hd C hbeta hbeta' K ht x)]
    exact lossIntegrand_le hd C hbeta hbeta' hK ht x

/-- The denominator certificate compares the literal loss integrand with the
actual density-weighted numerator energy. -/
theorem lossIntegrand_le_two_numerator_energy {d M : ℕ} (hd : 0 < d) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (K : ℝ) (ht : 0 < t) (x : Euc d) :
    lossIntegrand C beta K t x ≤ 2*(referenceDensity d t x*‖removedNumerator C K t x‖^2) := by
  have hΛ := half_le_likelihoodRatio hd C hbeta hbeta' ht x
  have hΛ0 : 0 < likelihoodRatio C beta t x := lt_of_lt_of_le (by norm_num) hΛ
  unfold lossIntegrand
  apply (div_le_iff₀ hΛ0).2
  have hnonneg : 0 ≤ referenceDensity d t x*‖removedNumerator C K t x‖^2 :=
    mul_nonneg (referenceDensity_pos hd ht x).le (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hΛ hnonneg]


/-- Integrate the actual numerator energy under the true observation density. -/
theorem integrated_book_numerator_energy_le {d M : ℕ} (hd : 0 < d)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    (∫ p : Book d M × Euc d,
      referenceDensity d t p.2*‖removedNumerator p.1 K t p.2‖^2 ∂(bookLaw d M).prod volume) ≤
      (4*K+biasConstant)*((d : ℝ)*t/(1+t)) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  let _ := isProbabilityMeasure_bookLaw hd M
  let b := (4*K+biasConstant)*((d : ℝ)*t/(1+t))
  have hJ := integrable_book_numerator_energy (M:=M) hd hK ht
  have hconst := (PhysicalChannel.integrable_smoothedDensity (Cloud.Revised.reference d) ht).const_mul b
  have hbound := integral_mono hJ.integral_prod_right hconst (fun x => by
    change (∫ C : Book d M, referenceDensity d t x*‖removedNumerator C K t x‖^2
      ∂bookLaw d M) ≤ b*referenceDensity d t x
    rw [integral_const_mul]
    have h := mul_le_mul_of_nonneg_left (book_numerator_energy_le (M:=M) hd hK ht x)
      (referenceDensity_pos hd ht x).le
    simpa only [b, referenceDensity, mul_comm] using h)
  rw [integral_prod_symm _ hJ]
  refine hbound.trans_eq ?_
  rw [integral_const_mul, PhysicalChannel.integral_smoothedDensity _ ht, mul_one]


/-- Genuine book integrability of the actual loss follows from its true joint
integrability before the defining observation integrals are exchanged. -/
theorem integrable_loss_book {d M : ℕ} (hd : 0 < d)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 0 < K) (ht : 0 < t) :
    Integrable (fun C : Book d M => loss C beta K t) (bookLaw d M) :=
  (integrable_book_lossIntegrand hd hbeta hbeta' hK ht).integral_prod_left.const_mul _

/-- The exact intermediate source bound, before scalar parameter simplification. -/
theorem mean_loss_le_intermediate {d M : ℕ} (hd : 0 < d)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 0 < K) (ht : 0 < t) :
    (∫ C : Book d M, loss C beta K t ∂bookLaw d M) ≤
      2*(beta/(M : ℝ))^2/(t+1)*
        ( (4*K+biasConstant)*((d : ℝ)*t/(1+t)) ) := by
  let _ := isProbabilityMeasure_bookLaw hd M
  have hJ := integrable_book_lossIntegrand (M:=M) hd hbeta hbeta' hK ht
  have hV := integrable_book_numerator_energy (M:=M) hd hK ht
  have hbound := integral_mono hJ (hV.const_mul 2)
    (fun p => lossIntegrand_le_two_numerator_energy hd p.1 hbeta hbeta' K ht p.2)
  have he : (∫ C : Book d M, loss C beta K t ∂bookLaw d M) =
      (omega M beta)^2/(t+1) *
        ∫ p : Book d M × Euc d, lossIntegrand p.1 beta K t p.2 ∂(bookLaw d M).prod volume := by
    rw [integral_prod _ hJ]
    exact integral_const_mul _ _
  rw [he]
  apply (mul_le_mul_of_nonneg_left hbound (by positivity)).trans
  rw [integral_const_mul]
  have henergy := integrated_book_numerator_energy_le (M:=M) hd hK ht
  have h := mul_le_mul_of_nonneg_left henergy
    (show 0 ≤ 2*(omega M beta)^2/(t+1) by positivity)
  convert h using 1 <;> unfold omega <;> ring


/-- Source order with distinct ambient dimension d and cloud count M. The
dimension-to-cloud ratio is accounted for by a separate deterministic floor. -/
theorem mean_loss_le {d M : ℕ} (hd : 0 < d)
    {beta K t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1/2)
    (hK : 1 ≤ K) (ht : 0 < t) :
    (∫ C : Book d M, loss C beta K t ∂bookLaw d M) ≤
      meanLossConstant*(beta/(M : ℝ))^2*K*(d : ℝ) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hT : 0 < 1+t := by positivity
  have hb := biasConstant_nonneg
  have hA : 4*K+biasConstant ≤ (4+biasConstant)*K := by nlinarith
  have ht1 : t/(1+t) ≤ 1 := (div_le_one hT).2 (by linarith)
  have hdT : (d:ℝ)*t/(1+t) ≤ d := by
    simpa only [mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left ht1 (show (0:ℝ) ≤ d by positivity)
  have hinv : 1/(t+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hc : 2*(beta/(M:ℝ))^2/(t+1) ≤ 2*(beta/(M:ℝ))^2 := by
    simpa only [mul_one, mul_one_div] using
      mul_le_mul_of_nonneg_left hinv (show 0 ≤ 2*(beta/(M:ℝ))^2 by positivity)
  have hh := mul_le_mul hA hdT (by positivity : 0 ≤ (d:ℝ)*t/(1+t))
    (by positivity : 0 ≤ (4+biasConstant)*K)
  have h := mul_le_mul hc hh (by positivity : 0 ≤ (4*K+biasConstant)*((d:ℝ)*t/(1+t)))
    (by positivity : 0 ≤ 2*(beta/(M:ℝ))^2)
  have hmean := mean_loss_le_intermediate (M:=M) hd hbeta hbeta' hK0 ht
  exact hmean.trans (h.trans_eq (by unfold meanLossConstant; ring))

end
end DiffusionLower.Dense.Revised
