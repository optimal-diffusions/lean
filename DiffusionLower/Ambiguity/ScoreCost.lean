import DiffusionLower.Ambiguity.Oracle
import DiffusionLower.Ambiguity.MixtureDensity
import DiffusionLower.Ambiguity.WithinPairEnergy
import DiffusionLower.Ambiguity.LargeNoise

/-! # The actual common-score loss from posterior covariance energy -/

open MeasureTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Ambiguity
noncomputable section

def scoreEnergyConstant : ℝ := 4 * (64 + 32 * (24 * 64 ^ 4) + 8 / 3)

theorem scoreEnergyConstant_pos : 0 < scoreEnergyConstant := by norm_num [scoreEnergyConstant]

def rarePairScoreField {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (A δ β : ℝ)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) : Field d :=
  (pairMixture hd hn (centerSpacing A n δ β) (fun j => pairRadius δ j.val) β hβ hβ1).scoreField

def singlePairScoreField {d : ℕ} (hd : 0 < d) (δ : ℝ) : Field d :=
  (pairMixture hd (show 0 < 1 by decide) 0 (fun _ => Real.sqrt δ) 1 (by norm_num) (by norm_num)).scoreField

theorem measurable_rarePairScoreField {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (A δ β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    Measurable (rarePairScoreField hd hn A δ β hβ hβ1).onQueries :=
  FiniteMixture.measurable_scoreField _

theorem measurable_singlePairScoreField {d : ℕ} (hd : 0 < d) (δ : ℝ) :
    Measurable (singlePairScoreField hd δ).onQueries := FiniteMixture.measurable_scoreField _

theorem rarePairScoreField_eq_exactScore {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (A δ β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    rarePairScoreField hd hn A δ β hβ hβ1 t x =
      exactScore (prior hd (centerSpacing A n δ β) (fun j : Fin n => pairRadius δ j.val) β 0) t x :=
  FiniteMixture.scoreField_eq_exactScore _ ht x

theorem singlePairScoreField_eq_exactScore {d : ℕ} (hd : 0 < d) (δ : ℝ)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    singlePairScoreField hd δ t x = exactScore (singlePairPrior hd δ 0) t x :=
  FiniteMixture.scoreField_eq_exactScore _ ht x

/-- The integrated physical score-loss inequality, including infinite energies.
No covariance-energy estimate or score promise is assumed here. -/
theorem score_loss_le_covariance {ι : Type*} [Fintype ι] {d : ℕ}
    {P : FiniteMixture ι d} (L : LabelTilt P) {t : ℝ} (ht : 0 < t)
    (α : ℝ) (hα : |α| ≤ 1 / 2) :
    ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal
      (‖P.scoreField t x - exactScore (L.tilted α hα).prior t x‖ ^ 2)
        ∂smoothed (L.tilted α hα).prior t ≤
      ENNReal.ofReal (2 * α ^ 2 / t) *
        ∫⁻ x, ENNReal.ofReal (‖L.covariance t x‖ ^ 2) ∂smoothed P.prior t := by
  rw [(L.tilted α hα).smoothed_eq_withDensity ht, P.smoothed_eq_withDensity ht,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by unfold FiniteMixture.density gaussianKernel; fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by unfold FiniteMixture.density gaussianKernel; fun_prop)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono
  intro x
  simp only [Pi.mul_apply]
  rw [P.scoreField_eq_exactScore ht x, norm_sub_rev]
  have h := ENNReal.ofReal_le_ofReal (L.pointwise_score_loss_le ht x α hα)
  rw [ENNReal.ofReal_mul (mul_nonneg ht.le (sq_nonneg _)),
    ENNReal.ofReal_mul ht.le,
    ENNReal.ofReal_mul (mul_nonneg (by positivity) (sq_nonneg _)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * α ^ 2 / t)] at h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

theorem score_loss_le_of_covariance_energy {ι : Type*} [Fintype ι] {d : ℕ}
    {P : FiniteMixture ι d} (L : LabelTilt P) {t C : ℝ} (ht : 0 < t)
    (α : ℝ) (hα : |α| ≤ 1 / 2)
    (hI : Integrable (fun x => ‖L.covariance t x‖ ^ 2) (smoothed P.prior t))
    (hE : (∫ x, ‖L.covariance t x‖ ^ 2 ∂smoothed P.prior t) / t ≤ C) :
    ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal
      (‖P.scoreField t x - exactScore (L.tilted α hα).prior t x‖ ^ 2)
        ∂smoothed (L.tilted α hα).prior t ≤ ENNReal.ofReal (2 * α ^ 2 * C) := by
  have h := score_loss_le_covariance L ht α hα
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * α ^ 2 / t)] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2 * α ^ 2) * ((∫ x, ‖L.covariance t x‖ ^ 2 ∂smoothed P.prior t) / t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)

theorem actual_covariance_norm_sq {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (R : ℝ) (radii : Fin n → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    let P := pairMixture hd hn R radii β hβ hβ1
    ‖(pairLabel hd hn R radii β hβ hβ1).covariance t x‖ ^ 2 =
      (withinCovariance (P.posteriorWeight t x) radii + labelCovariance (P.posteriorWeight t x) R radii) ^ 2 := by
  dsimp only
  rw [actual_covariance_decomposition hd hn R radii β hβ hβ1 ht x, norm_smul, norm_line]
  norm_num [Real.norm_eq_abs, sq_abs]

theorem source_covariance_energy {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {A δ β t : ℝ} (hA : 128 ≤ A) (hδ : 0 < δ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) :
    let R := centerSpacing A n δ β
    let radii : Fin n → ℝ := fun j => pairRadius δ j.val
    let P := pairMixture hd hn R radii β hβ.le hβ1
    let L := pairLabel hd hn R radii β hβ.le hβ1
    Integrable (fun x => ‖L.covariance t x‖ ^ 2) (smoothed P.prior t) ∧
      (∫ x, ‖L.covariance t x‖ ^ 2 ∂smoothed P.prior t) / t ≤
        (2 * (64 + 32 * 24 * (64 : ℝ) ^ 4 + 8 / 3)) * β / n := by
  intro R radii P L
  have hr : 0 < largestRadius δ n := pairRadius_pos hδ (n - 1)
  have hR : 0 < R := lt_of_lt_of_le (mul_pos (by linarith : 0 < A) hr)
    (spacing_ge_mul_radius (by linarith) hn hβ hβ1)
  have hsep : 4 * largestRadius δ n ≤ R :=
    (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ A) hr.le).trans
      (spacing_ge_mul_radius (by linarith) hn hβ hβ1)
  have hUI := integrable_withinCovariance_sq P ht radii
  have hVI := integrable_actual_labelCovariance_sq hd hn radii hβ.le hβ1 hr.le hR.le ht
    (fun j => pairRadius_nonneg δ j.val) pairRadius_le_largest hsep
  have hDI := (hUI.const_mul 2).add (hVI.const_mul 2)
  have hpoint (x : Euc d) : ‖L.covariance t x‖ ^ 2 ≤
      2 * withinCovariance (P.posteriorWeight t x) radii ^ 2 +
        2 * labelCovariance (P.posteriorWeight t x) R radii ^ 2 := by
    rw [actual_covariance_norm_sq hd hn R radii β hβ.le hβ1 ht x]
    nlinarith only [sq_nonneg (withinCovariance (P.posteriorWeight t x) radii -
      labelCovariance (P.posteriorWeight t x) R radii)]
  have hCI : Integrable (fun x => ‖L.covariance t x‖ ^ 2) (smoothed P.prior t) := by
    apply hDI.mono'
    · have hm : Measurable (fun x => ‖L.covariance t x‖ ^ 2) := by
        unfold L LabelTilt.covariance LabelTilt.labelMean FiniteMixture.posteriorMean
          FiniteMixture.posteriorWeight FiniteMixture.density gaussianKernel
        fun_prop
      exact hm.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖L.covariance t x‖), Pi.add_apply]
      exact hpoint x
  refine ⟨hCI, ?_⟩
  have hU := within_pair_energy_le hd hn R hδ hβ.le hβ1 ht
  have hV : (∫ x, labelCovariance (P.posteriorWeight t x) R radii ^ 2 ∂smoothed P.prior t) / t ≤
      (32 * 24 * (64 : ℝ) ^ 4 + 8 / 3) * β / n := by
    by_cases htM : t ≤ atomBound A n δ β * largestRadius δ n
    · have hs := source_small_noise_label_energy hd hn hA hδ hβ hβ1 ht htM
      apply hs.trans
      gcongr
      norm_num
    · have hs := source_large_noise_label_energy hd hn hA hδ hβ hβ1 ht (le_of_not_ge htM)
      apply hs.trans
      gcongr
      norm_num
  have hmono := integral_mono hCI hDI hpoint
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hUI.const_mul 2) (hVI.const_mul 2), integral_const_mul, integral_const_mul] at hmono
  have hdv := div_le_div_of_nonneg_right hmono ht.le
  calc
    _ ≤ 2 * ((∫ x, withinCovariance (P.posteriorWeight t x) radii ^ 2 ∂smoothed P.prior t) / t) +
        2 * ((∫ x, labelCovariance (P.posteriorWeight t x) R radii ^ 2 ∂smoothed P.prior t) / t) := by
      convert hdv using 1
      ring
    _ ≤ 2 * (64 * β / n) + 2 * ((32 * 24 * (64 : ℝ) ^ 4 + 8 / 3) * β / n) := by linarith
    _ = _ := by ring

/-- Actual source score loss at every positive physical variance. -/
theorem rare_pair_score_loss_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {A δ β t : ℝ} (hA : 128 ≤ A) (hδ : 0 < δ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (ht : 0 < t) (α : ℝ) (hα : |α| ≤ 1 / 2) :
    ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal
      (‖rarePairScoreField hd hn A δ β hβ.le hβ1 t x -
        exactScore (prior hd (centerSpacing A n δ β) (fun j : Fin n => pairRadius δ j.val) β α) t x‖ ^ 2)
      ∂smoothed (prior hd (centerSpacing A n δ β) (fun j : Fin n => pairRadius δ j.val) β α) t ≤
      ENNReal.ofReal (scoreEnergyConstant * α ^ 2 * β / n) := by
  have hE := source_covariance_energy hd hn hA hδ hβ hβ1 ht
  have h := score_loss_le_of_covariance_energy
    (pairLabel hd hn (centerSpacing A n δ β) (fun j => pairRadius δ j.val) β hβ.le hβ1)
    ht α hα hE.1 hE.2
  rw [pairLabel_tilted_prior] at h
  convert h using 1
  congr 1
  unfold scoreEnergyConstant
  ring

theorem single_pair_covariance_energy {d : ℕ} (hd : 0 < d) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) :
    let radii : Fin 1 → ℝ := fun _ => Real.sqrt δ
    let P := pairMixture hd (show 0 < 1 by decide) 0 radii 1 (by norm_num) (by norm_num)
    let L := pairLabel hd (show 0 < 1 by decide) 0 radii 1 (by norm_num) (by norm_num)
    Integrable (fun x => ‖L.covariance t x‖ ^ 2) (smoothed P.prior t) ∧
      (∫ x, ‖L.covariance t x‖ ^ 2 ∂smoothed P.prior t) / t ≤ 64 := by
  intro radii P L
  have hV (x : Euc d) : labelCovariance (P.posteriorWeight t x) 0 radii = 0 := by
    have hnone : P.posteriorWeight t x none = 0 := by
      simp [P, pairMixture, FiniteMixture.posteriorWeight]
    have hsum := P.posteriorWeight_sum ht x
    simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_one, hnone, zero_add] at hsum
    have hw : pairMass (P.posteriorWeight t x) (0 : Fin 1) = 1 := hsum
    simp only [labelCovariance, Fin.sum_univ_one, hw, one_mul]
    ring
  have hnorm (x : Euc d) : ‖L.covariance t x‖ ^ 2 =
      withinCovariance (P.posteriorWeight t x) radii ^ 2 := by
    rw [actual_covariance_norm_sq hd (show 0 < 1 by decide) 0 radii 1 (by norm_num) (by norm_num) ht x,
      hV x, add_zero]
  have hradii : (fun j : Fin 1 => pairRadius δ j.val) = radii := by
    funext j
    simp [pairRadius, radii]
  have hU := within_pair_energy_le hd (n := 1) (by decide) 0 hδ
    (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 1 by norm_num) ht
  rw [hradii] at hU
  refine ⟨?_, ?_⟩
  · have hi := integrable_withinCovariance_sq P ht radii
    exact hi.congr (Filter.Eventually.of_forall (fun x => (hnorm x).symm))
  · simpa only [hnorm, Nat.cast_one, mul_one, div_one] using hU

theorem single_pair_score_loss_le {d : ℕ} (hd : 0 < d) {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (α : ℝ) (hα : |α| ≤ 1 / 2) :
    ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal
      (‖singlePairScoreField hd δ t x - exactScore (singlePairPrior hd δ α) t x‖ ^ 2)
      ∂smoothed (singlePairPrior hd δ α) t ≤ ENNReal.ofReal (scoreEnergyConstant * α ^ 2) := by
  have hE := single_pair_covariance_energy hd hδ ht
  have h := score_loss_le_of_covariance_energy
    (pairLabel hd (show 0 < 1 by decide) 0 (fun _ => Real.sqrt δ) 1 (by norm_num) (by norm_num))
    ht α hα hE.1 hE.2
  rw [pairLabel_tilted_prior] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  unfold scoreEnergyConstant
  nlinarith [sq_nonneg α]

end
end DiffusionLower.Ambiguity
