import DiffusionLower.Backup.IdealClippingBootstrap

/-! # A measurable integrated majorant for the actual ideal clipping error
C4 of the reviewed clipping contract. Finiteness comes from the true-row
moment before the conditional closure is integrated. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

def idealClippingFbar (π : Measure (Euc d)) (t delta B ell : ℝ) : ℝ :=
  4*Real.exp (8*B-4*ell*B+16*idealClippingTheta t delta ell*
    SqrtDiffusion.Channel.intrinsicDimension d (t+delta) π.support)

theorem measurable_idealClippingF (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B ell : ℝ) :
    Measurable (idealClippingF π t delta B ell) :=
  measurable_const.mul (measurable_idealClippingMoment π ht hd ell).ennreal_toReal

theorem measurable_idealClippingMajorant (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B ell : ℝ) :
    Measurable (idealClippingMajorant π t delta B ell) :=
  (measurable_idealClippingF π ht hd B ell).sqrt.add (measurable_idealClippingF π ht hd B ell)

theorem idealClippingF_nonneg (π : Measure (Euc d)) (t delta B ell : ℝ) (y : Euc d) :
    0 ≤ idealClippingF π t delta B ell y := by unfold idealClippingF; positivity

theorem idealClippingMajorant_nonneg (π : Measure (Euc d)) (t delta B ell : ℝ) (y : Euc d) :
    0 ≤ idealClippingMajorant π t delta B ell y :=
  add_nonneg (Real.sqrt_nonneg _) (idealClippingF_nonneg π t delta B ell y)

/-- The genuine true-row bound controls both the majorant and its square-root term. -/
theorem idealClippingMajorant_integrable_and_bound (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta B ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hgate : idealClippingTheta t delta ell ≤ 1) :
    Integrable (idealClippingMajorant π t delta B ell) (smoothed π (t+delta)) ∧
    (∫ y, idealClippingMajorant π t delta B ell y ∂smoothed π (t+delta)) ≤
      Real.sqrt (idealClippingFbar π t delta B ell)+idealClippingFbar π t delta B ell := by
  let μ := smoothed π (t+delta)
  let M := idealClippingMoment π t delta ell
  let F := idealClippingF π t delta B ell
  let : IsProbabilityMeasure μ := isProbabilityMeasure_smoothed π (t+delta)
  have hm : Measurable M := measurable_idealClippingMoment π ht hd ell
  have hfin := idealClippingMoment_finite_ae π ht hd hgate
  have hb := lintegral_idealClippingMoment_le π ht hd hgate
  have htot : (∫⁻ y, M y ∂μ) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hiM : Integrable (fun y => (M y).toReal) μ :=
    (integrable_toReal_iff hm.aemeasurable hfin).mpr htot
  have hbM : (∫ y, (M y).toReal ∂μ) ≤
      Real.exp (16*idealClippingTheta t delta ell*
        SqrtDiffusion.Channel.intrinsicDimension d (t+delta) π.support) := by
    rw [integral_toReal hm.aemeasurable (hfin.mono fun _ h => lt_top_iff_ne_top.mpr h)]
    have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hb'
  have hiF : Integrable F μ := hiM.const_mul _
  have hF0 (y : Euc d) : 0 ≤ F y := idealClippingF_nonneg π t delta B ell y
  have hbF : (∫ y, F y ∂μ) ≤ idealClippingFbar π t delta B ell := by
    change (∫ y, 4*Real.exp (8*B-4*ell*B)*(M y).toReal ∂μ) ≤ _
    rw [integral_const_mul]
    calc
      _ ≤ 4*Real.exp (8*B-4*ell*B)*Real.exp (16*idealClippingTheta t delta ell*
          SqrtDiffusion.Channel.intrinsicDimension d (t+delta) π.support) :=
        mul_le_mul_of_nonneg_left hbM (by positivity)
      _ = _ := by unfold idealClippingFbar; rw [mul_assoc,← Real.exp_add]
  have hs2 : Integrable (fun y => (Real.sqrt (F y))^2) μ := by
    simpa only [Real.sq_sqrt (hF0 _)] using hiF
  have hsm : Measurable (fun y => Real.sqrt (F y)) := (measurable_idealClippingF π ht hd B ell).sqrt
  have hms : MemLp (fun y => Real.sqrt (F y)) 2 μ :=
    (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hs2
  have h1 : MemLp (fun _ : Euc d => (1:ℝ)) 2 μ := memLp_const 1
  have hcs := SqrtDiffusion.Probability.integral_mul_sq_le_integral_sq_mul_integral_sq μ
    (fun y => Real.sqrt (F y)) (fun _ => 1) hms h1
  simp only [mul_one,Real.sq_sqrt (hF0 _),one_pow,integral_const,probReal_univ,one_smul,mul_one] at hcs
  have hsqrt : (∫ y, Real.sqrt (F y) ∂μ) ≤ Real.sqrt (idealClippingFbar π t delta B ell) :=
    (Real.le_sqrt_of_sq_le hcs).trans (Real.sqrt_le_sqrt hbF)
  have his : Integrable (fun y => Real.sqrt (F y)) μ := hms.integrable (by norm_num)
  refine ⟨his.add hiF,?_⟩
  change (∫ y, Real.sqrt (F y)+F y ∂μ) ≤ _
  rw [integral_add his hiF]
  exact add_le_add hsqrt hbF

/-- The actual measurable row majorant, including global error finiteness derived afterward. -/
theorem idealClipping_actual_majorant (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta B ell : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (hB : 0 ≤ B) (hell : 2 ≤ ell) (hgate : idealClippingTheta t delta ell ≤ 1) :
    (∀ᵐ y ∂smoothed π (t+delta), klDiv (reverseKernel π t delta y)
      (idealClippedKernel π t delta B y) ≤ ENNReal.ofReal (idealClippingMajorant π t delta B ell y)) ∧
    Integrable (fun y => (idealClippingError π t delta B ell y).toReal) (smoothed π (t+delta)) ∧
    (∫⁻ y, idealClippingError π t delta B ell y ∂smoothed π (t+delta)) ≤
      ENNReal.ofReal (Real.sqrt (idealClippingFbar π t delta B ell)+idealClippingFbar π t delta B ell) := by
  have hfin := idealClippingMoment_finite_ae π ht hd hgate
  obtain ⟨hi,hb⟩ := idealClippingMajorant_integrable_and_bound π ht hd hgate
  have hE : ∀ᵐ y ∂smoothed π (t+delta), idealClippingError π t delta B ell y ≤
      ENNReal.ofReal (idealClippingMajorant π t delta B ell y) := by
    filter_upwards [hfin] with y hy
    have hEf := (idealClipping_row_rnSquare π hπ ht hd hB hell y hy).1
    rw [← ENNReal.ofReal_toReal hEf]
    exact ENNReal.ofReal_le_ofReal (idealClippingError_le_majorant π hπ ht hd hB hell y hy)
  have hEr : ∀ᵐ y ∂smoothed π (t+delta),
      (idealClippingError π t delta B ell y).toReal ≤ idealClippingMajorant π t delta B ell y := by
    filter_upwards [hfin] with y hy
    exact idealClippingError_le_majorant π hπ ht hd hB hell y hy
  have hkl : ∀ᵐ y ∂smoothed π (t+delta), klDiv (reverseKernel π t delta y)
      (idealClippedKernel π t delta B y) ≤ ENNReal.ofReal (idealClippingMajorant π t delta B ell y) := by
    filter_upwards [hfin] with y hy
    exact (idealClipping_kl_le_error π hπ ht hd hB hell y hy).trans
      (ENNReal.ofReal_le_ofReal (idealClippingError_le_majorant π hπ ht hd hB hell y hy))
  have hiE : Integrable (fun y => (idealClippingError π t delta B ell y).toReal)
      (smoothed π (t+delta)) := by
    apply hi.mono' (measurable_idealClippingError π hπ ht hd B ell).ennreal_toReal.aestronglyMeasurable
    filter_upwards [hEr] with y hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] using hy
  refine ⟨hkl,hiE,?_⟩
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (idealClippingMajorant π t delta B ell y) ∂smoothed π (t+delta) :=
      lintegral_mono_ae hE
    _ = ENNReal.ofReal (∫ y, idealClippingMajorant π t delta B ell y ∂smoothed π (t+delta)) :=
      (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
        (idealClippingMajorant_nonneg π t delta B ell))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

end DiffusionLower.Backup
