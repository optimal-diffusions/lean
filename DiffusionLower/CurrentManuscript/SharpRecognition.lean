import DiffusionLower.Cloud.RevisedRecognition

/-! The literal recognition miss exponent of Appendix N. The Gaussian
completion-of-squares calculation is adapted from the existing project
`Cloud/RevisedRecognitionGaussian`; only its numerical log bound is sharpened.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace BigOperators
namespace DiffusionLower.CurrentManuscript
open Cloud.Revised

def recognitionMissRate : ℝ := (Real.sqrt 3 - Real.sqrt 2) ^ 2 / 2

theorem recognitionMissRate_nonneg : 0 ≤ recognitionMissRate := by
  unfold recognitionMissRate
  positivity

theorem recognitionMissRate_le : recognitionMissRate ≤ 11/200 := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h6 : (489/200 : ℝ) ≤ Real.sqrt 6 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hp : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  unfold recognitionMissRate
  nlinarith

private theorem exp_shift_density {d : ℕ} {s : ℝ} (hs : s < 1/2)
    (x y : Euc d) :
    -‖y‖^2/2 + s*‖y-x‖^2 =
      s*‖x‖^2/(1-2*s) -
        (1/2-s)*‖y-((-s/(1/2-s)) • x)‖^2 := by
  have hne : (1/2-s) ≠ 0 := by linarith
  have hne' : (1-2*s) ≠ 0 := by linarith
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  field_simp [hne, hne']
  ring

private theorem integrable_exp_shift {d : ℕ} {s : ℝ} (hs : s < 1/2) (x : Euc d) :
    Integrable (fun y => Real.exp (s*‖y-x‖^2)) (stdGaussian (Euc d)) := by
  rw [SqrtDiffusion.Channel.stdGaussian_integrable_iff_density]
  let a := (-s/(1/2-s)) • x
  let K := SqrtDiffusion.Channel.gaussianConstant (Fin d) * Real.exp (s*‖x‖^2/(1-2*s))
  have hshift : MeasurePreserving (fun y : Euc d => y - a) volume volume := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Euc d)) (-a))
  have hint := SqrtDiffusion.Channel.integrable_exp_neg_norm_sq
    (ι:=Fin d) (1/2-s) (sub_pos.mpr hs)
  have htrans := (hshift.integrable_comp_of_integrable hint).const_mul K
  convert htrans using 1
  ext y
  dsimp [K,a,Function.comp_def]
  rw [mul_assoc, ← Real.exp_add, exp_shift_density hs x y, sub_eq_add_neg, Real.exp_add]
  ring

private theorem gaussian_exp_shift {d : ℕ} {s : ℝ} (hs : s < 1/2) (x : Euc d) :
    (∫ y, Real.exp (s*‖y-x‖^2) ∂stdGaussian (Euc d)) =
      Real.exp (s*‖x‖^2/(1-2*s)) * (1-2*s)^(-(d:ℝ)/2) := by
  let a := (-s/(1/2-s)) • x
  let G := SqrtDiffusion.Channel.gaussianConstant (Fin d)
  rw [SqrtDiffusion.Channel.integral_stdGaussian_density]
  have hf (y : Euc d) :
      G*Real.exp (-‖y‖^2/2)*Real.exp (s*‖y-x‖^2) =
        Real.exp (s*‖x‖^2/(1-2*s))*(G*Real.exp (-(1/2-s)*‖y-a‖^2)) := by
    dsimp [a]
    rw [mul_assoc, ← Real.exp_add, exp_shift_density hs x y, sub_eq_add_neg, Real.exp_add]
    ring
  change (∫ y : Euc d, G*Real.exp (-‖y‖^2/2)*Real.exp (s*‖y-x‖^2)) = _
  simp_rw [hf]
  rw [integral_const_mul]
  have htr := integral_sub_right_eq_self (μ := (volume : Measure (Euc d)))
    (fun y : Euc d => G*Real.exp (-(1/2-s)*‖y‖^2)) a
  rw [htr]
  have hn := SqrtDiffusion.Channel.integral_stdGaussian_exp_norm_sq (ι:=Fin d) s hs
  rw [SqrtDiffusion.Channel.integral_stdGaussian_density] at hn
  simp only [Fintype.card_fin] at hn
  have he (y : Euc d) :
      G*Real.exp (-(1/2-s)*‖y‖^2) =
        G*Real.exp (-‖y‖^2/2)*Real.exp (s*‖y‖^2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  dsimp [G]
  rw [hn]

theorem gaussian_recognition_tail_sharp {d : ℕ} (x : Euc d) (hx : x ∈ publicBall d) :
    (stdGaussian (Euc d)).real {g : Euc d | (3*d:ℝ) ≤ ‖g-x‖^2}
      ≤ Real.exp (-recognitionMissRate*(d:ℝ)) := by
  have hs : (1/12:ℝ) < 1/2 := by norm_num
  have hint := integrable_exp_shift hs x
  have hmgf := gaussian_exp_shift hs x
  have hmark := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ:=stdGaussian (Euc d)) (X:=fun g : Euc d => ‖g-x‖^2) (t:=1/12)
    (3*d) (by norm_num) hint
  rw [mgf, hmgf] at hmark
  refine hmark.trans ?_
  have hn : ‖x‖ ≤ Real.sqrt d := by
    simpa only [publicBall, Metric.mem_closedBall, dist_zero_right] using hx
  have hsq : ‖x‖^2 ≤ (d:ℝ) := by
    simpa only [Real.sq_sqrt (by positivity : (0:ℝ) ≤ d)] using
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hn
  have hlog : -Real.log (5/6) ≤ (19/100 : ℝ) := by
    rw [← Real.log_inv, show ((5/6:ℝ)⁻¹) = 6/5 by norm_num]
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6/5)).2
    have hh := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19/100)
    norm_num at hh ⊢
    linarith
  rw [show (1:ℝ)-2*(1/12) = 5/6 by norm_num, Real.rpow_def_of_pos (by norm_num)]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  norm_num
  have hc := mul_le_mul_of_nonneg_right recognitionMissRate_le (show (0 : ℝ) ≤ d by positivity)
  nlinarith only [hsq, hc, mul_le_mul_of_nonneg_right hlog (show (0:ℝ) ≤ d by positivity)]


theorem gaussian_pass_word_sharp {d : ℕ} (y : Word d) :
    1-Real.exp (-recognitionMissRate*(d:ℝ)) ≤
      (stdGaussian (Euc d)).real {g | ‖g - (y : Euc d)‖^2 ≤ 3*(d:ℝ)} := by
  let S : Set (Euc d) := {g | ‖g - (y : Euc d)‖^2 ≤ 3*(d:ℝ)}
  have hS : MeasurableSet S := by
    unfold S
    exact measurableSet_le (by fun_prop) measurable_const
  have hsub : Sᶜ ⊆ {g : Euc d | 3*(d:ℝ) ≤ ‖g - (y : Euc d)‖^2} :=
    fun g h => by
      have hh : ¬ ‖g - (y : Euc d)‖^2 ≤ 3*(d:ℝ) := h
      exact (lt_of_not_ge hh).le
  have hbound := (measureReal_mono (μ:=stdGaussian (Euc d)) hsub (measure_ne_top _ _)).trans
    (gaussian_recognition_tail_sharp (y : Euc d) y.property)
  have hsum := measureReal_add_measureReal_compl (μ:=stdGaussian (Euc d)) hS
  have hu : (stdGaussian (Euc d)).real Set.univ = 1 := by simp [Measure.real]
  rw [hu] at hsum
  change 1-Real.exp (-recognitionMissRate*(d:ℝ)) ≤ (stdGaussian (Euc d)).real S
  linarith

theorem raw_private_mass_sharp {d : ℕ} {ι : Type*} [Fintype ι] (Y : ι → Word d)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ν : Measure (Euc d)) [SFinite ν]
    (hν : (∑ i, ENNReal.ofReal (a i) • Measure.dirac (Y i : Euc d)) ≤ ν) :
    ENNReal.ofReal ((1-Real.exp (-recognitionMissRate*(d:ℝ))) * ∑ i, a i) ≤
      smoothed ν 1 (rawRecognition (fun i => (Y i : Euc d))) := by
  classical
  let p : ℝ := 1-Real.exp (-recognitionMissRate*(d:ℝ))
  have hp0 : 0 ≤ p :=
    sub_nonneg.mpr (Real.exp_le_one_iff.2 (by
      have hd0 : (0:ℝ) ≤ d := by positivity
      have hc := recognitionMissRate_nonneg
      nlinarith))
  let Γ := rawRecognition (fun i => (Y i : Euc d))
  have hΓ : MeasurableSet Γ := measurableSet_rawRecognition _
  let h : Euc d → ℝ≥0∞ :=
    fun y => (stdGaussian (Euc d)) {g : Euc d | y + Real.sqrt 1 • g ∈ Γ}
  have hword (i : ι) : ENNReal.ofReal p ≤ h (Y i : Euc d) := by
    have hsub : {g : Euc d | ‖g - (Y i : Euc d)‖^2 ≤ 3*(d:ℝ)}
        ⊆ {g : Euc d | (Y i : Euc d) + Real.sqrt 1 • g ∈ Γ} := by
      intro g hg
      refine ⟨i, ?_⟩
      rw [Real.sqrt_one, one_smul, show (1/2:ℝ) • ((Y i : Euc d)+g) - (Y i : Euc d) =
        (1/2:ℝ) • (g-(Y i : Euc d)) by module]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), mul_pow]
      have hg' : ‖g - (Y i : Euc d)‖^2 ≤ 3*(d:ℝ) := hg
      nlinarith only [hg']
    refine le_trans ?_ (measure_mono hsub)
    have hprob := gaussian_pass_word_sharp (Y i)
    exact (ENNReal.ofReal_le_ofReal hprob).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hmeasH : Measurable h := by
    have hf : Measurable fun q : Euc d × Euc d => q.1 + Real.sqrt 1 • q.2 := by fun_prop
    exact measurable_measure_prodMk_left (hf hΓ)
  rw [DiffusionLower.Cloud.smoothed_apply ν 1 hΓ]
  refine le_trans ?_ (lintegral_mono' hν (le_refl h))
  rw [lintegral_finsetSum_measure]
  have hsum (i : ι) : ENNReal.ofReal (a i) * ENNReal.ofReal p
      ≤ ∫⁻ y, h y ∂(ENNReal.ofReal (a i) • Measure.dirac (Y i : Euc d)) := by
    rw [lintegral_smul_measure, lintegral_dirac' _ hmeasH]
    exact mul_le_mul' (le_refl _) (hword i)
  calc
    ENNReal.ofReal (p * ∑ i, a i)
        = ∑ i : ι, ENNReal.ofReal (a i) * ENNReal.ofReal p := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hp0 (ha i))]
          exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul hp0, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hsum i

theorem fixed_output_recognition_sharp {d : ℕ} (hd : 0 < d)
    {ι : Type*} [Fintype ι] (δ κ : ℝ) (hκ : κ < falseHitRate)
    (hn : (Fintype.card ι : ℝ) ≤ Real.exp (κ * d))
    (hdim : 2 * Real.log 2 / (falseHitRate - κ) ≤ (d : ℝ)) (x : Euc d) :
    (wordsLaw d ι).real {Y : ι → Word d | x ∈ recognition δ (fun i => (Y i : Euc d))} ≤
      Real.exp (-((falseHitRate - κ) / 2) * d) := by
  apply (fixed_output_recognition_exponential hd δ κ hn x).trans
  have hr : 0 < falseHitRate - κ := sub_pos.mpr hκ
  have hdim' := (div_le_iff₀ hr).mp hdim
  calc
    2 * Real.exp (-(falseHitRate - κ) * d) =
        Real.exp (Real.log 2 - (falseHitRate - κ) * d) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [neg_mul, Real.exp_neg]
      ring
    _ ≤ Real.exp (-((falseHitRate - κ) / 2) * d) := Real.exp_le_exp.mpr (by nlinarith)


end DiffusionLower.CurrentManuscript
