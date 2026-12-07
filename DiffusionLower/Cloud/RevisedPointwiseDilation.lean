import DiffusionLower.Cloud.RevisedDilation
import DiffusionLower.Model.RevisedPromises

/-! Pointwise, joint-smooth and literal variance-dependent moduli under physical dilation. -/

noncomputable section
open MeasureTheory SqrtDiffusion
open scoped ENNReal ContDiff

namespace DiffusionLower.Cloud.Revised

variable {d : ℕ}

/-- Raw pointwise accuracy implies the actual normalized score MSE premise. -/
theorem raw_scoreRisk_of_pointwise (ν : Measure (Euc d)) [IsProbabilityMeasure ν]
    (s : Field d) {esc : ℝ} (he : 0 ≤ esc)
    (h : ∀ t, 1 ≤ t → ∀ x, Real.sqrt t * ‖s t x-exactScore ν t x‖ ≤ esc) :
    ∀ t : ℝ, 1 ≤ t → ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (‖s t x-exactScore ν t x‖^2) ∂smoothed ν t) ≤
        ENNReal.ofReal (esc^2) := by
  intro t ht
  have ht0 : 0 < t := by linarith
  let _ := isProbabilityMeasure_smoothed ν t
  have hbound x : ‖s t x-exactScore ν t x‖^2 ≤ esc^2/t := by
    have hsq := (sq_le_sq₀ (by positivity) he).2 (h t ht x)
    rw [mul_pow,Real.sq_sqrt ht0.le] at hsq
    exact (le_div_iff₀ ht0).2 (by simpa only [mul_comm] using hsq)
  have hmono : (∫⁻ x, ENNReal.ofReal (‖s t x-exactScore ν t x‖^2) ∂smoothed ν t)
      ≤ ENNReal.ofReal (esc^2/t) := by
    calc
      _ ≤ ∫⁻ _ : Euc d, ENNReal.ofReal (esc^2/t) ∂smoothed ν t :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hbound x)
      _ = _ := by simp
  calc
    _ ≤ ENNReal.ofReal t*ENNReal.ofReal (esc^2/t) := mul_le_mul' le_rfl hmono
    _ = _ := by rw [← ENNReal.ofReal_mul ht0.le]; congr 1; field_simp

theorem pointwise_dilate {δ esc : ℝ} (hδ : 0 < δ)
    (ν : Measure (Euc d)) (s : Field d)
    (h : ∀ u, 1 ≤ u → ∀ x, Real.sqrt u * ‖s u x - exactScore ν u x‖ ≤ esc)
    {t : ℝ} (ht : δ ≤ t) (x : Euc d) :
    Real.sqrt t * ‖Cloud.dilateField (Real.sqrt δ) s t x -
      exactScore (Cloud.dilate (Real.sqrt δ) ν) t x‖ ≤ esc := by
  let l := Real.sqrt δ
  have hl : 0 < l := Real.sqrt_pos.2 hδ
  have hls : l^2=δ := Real.sq_sqrt hδ.le
  have ht0 : 0 < t := hδ.trans_le ht
  have htl : 1 ≤ t/l^2 := by rw [hls]; exact (one_le_div hδ).2 ht
  have hraw := h (t/l^2) htl (l⁻¹ • x)
  rw [Real.sqrt_div ht0.le, Real.sqrt_sq hl.le] at hraw
  change Real.sqrt t * ‖Cloud.dilateField l s t x - exactScore (Cloud.dilate l ν) t x‖ ≤ esc
  rw [Cloud.dilateField,Cloud.exactScore_dilate hl ht0,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl), ← mul_assoc]
  simpa only [div_eq_mul_inv] using hraw

theorem smooth_dilate {δ : ℝ} (hδ : 0 < δ) (s : Field d)
    (h : IsSmoothField d s) : IsSmoothField d (Cloud.dilateField (Real.sqrt δ) s) := by
  let l := Real.sqrt δ
  have hl : 0 < l := Real.sqrt_pos.2 hδ
  let T := fun p : ℝ × Euc d => (p.1/l^2,l⁻¹ • p.2)
  have hT : ContDiff ℝ ∞ T := by
    unfold T
    exact (contDiff_fst.div_const _).prodMk (contDiff_snd.const_smul _)
  have hmap : Set.MapsTo T (positiveTime d) (positiveTime d) :=
    fun p hp => show 0 < p.1/l^2 from div_pos hp (sq_pos_of_pos hl)
  have hc : ContDiffOn ℝ ∞ (fun _ : ℝ × Euc d => l⁻¹) (positiveTime d) :=
    contDiffOn_const
  exact hc.smul (h.comp hT.contDiffOn hmap)

theorem spatial_dilate {δ b : ℝ} (hδ : 0 < δ) (s : Field d)
    (h : ∀ u, 0 < u → ∀ x y, ‖s u x-s u y‖ ≤ (u⁻¹+b/u^2)*‖x-y‖)
    {t : ℝ} (ht : 0 < t) (x y : Euc d) :
    ‖Cloud.dilateField (Real.sqrt δ) s t x-Cloud.dilateField (Real.sqrt δ) s t y‖ ≤
      (t⁻¹+δ*b/t^2)*‖x-y‖ := by
  let l := Real.sqrt δ
  have hl : 0 < l := Real.sqrt_pos.2 hδ
  have hls : l^2=δ := Real.sq_sqrt hδ.le
  have hs := h (t/l^2) (div_pos ht (sq_pos_of_pos hl)) (l⁻¹ • x) (l⁻¹ • y)
  change ‖Cloud.dilateField l s t x-Cloud.dilateField l s t y‖ ≤ _
  simp only [Cloud.dilateField,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl)] at hs ⊢
  calc
    _ ≤ l⁻¹*((t/l^2)⁻¹+b/(t/l^2)^2)*(l⁻¹*‖x-y‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hl.le)
    _ = _ := by rw [← hls]; field_simp [hl.ne',ht.ne']

theorem spatial_uniform_of_variance {δ b : ℝ} (hδ : 0 < δ) (hb : 0 ≤ b)
    (s : Field d) (h : ∀ t, 0 < t → ∀ x y, ‖s t x-s t y‖ ≤ (t⁻¹+δ*b/t^2)*‖x-y‖) :
    SpatialLipschitzOn δ ((1+b)/δ) s := by
  intro t ht x y
  have ht0 : 0 < t := hδ.trans_le ht
  have h1 := inv_anti₀ hδ ht
  have h2 : δ*b/t^2 ≤ b/δ := by
    apply (div_le_div_iff₀ (sq_pos_of_pos ht0) hδ).2
    have hh := pow_le_pow_left₀ hδ.le ht 2
    nlinarith [mul_le_mul_of_nonneg_left hh hb]
  apply (h t ht0 x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [add_div,one_div]
  linarith

end DiffusionLower.Cloud.Revised
