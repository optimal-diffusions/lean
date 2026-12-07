import SqrtDiffusion.Algorithm.NovemberIndependentPaperBudget
import SqrtDiffusion.Predictor.NovemberSelectedPredictorMesh

/-! The literal ceiling-valued public mesh simultaneously meets the
actual dyadic startup, polynomial fit and tilt margins. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal

theorem paper_literal_paid_mesh_calibration {γ cj cr : ℝ}
    (hγ : 0 < γ) (hcj : 0 < cj) (hcr : 0 < cr) :
    ∃ CJ Cr Cm ca : ℝ, 0 < CJ ∧ 0 < Cr ∧ 0 < Cm ∧ 0 < ca ∧
      ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        let t := Real.log (Real.exp 1/η)
        let r := Nat.ceil (Cr*t)
        let Jp := paperPaidDepth CJ η
        let m := paperPaidRows Cr Cm η
        0 < r ∧ 0 < Jp ∧ 0 < m ∧ 2*r^2 ≤ m ∧ 8*(r:ℝ)^2 ≤ γ*(m:ℝ) ∧
        (1/2:ℝ)^Jp ≤ cj*η*Real.sqrt η ∧ (1/2:ℝ)^r ≤ cr*Real.sqrt η ∧
        ca*η*(m:ℝ) ≤ 1 := by
  let X := max |Real.log cj| |Real.log cr|
  have hX : 0 ≤ X := (abs_nonneg _).trans (le_max_left _ _)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := (X+2)/Real.log 2
  have hB : 0 < B := by dsimp [B]; positivity
  let Cm := max 2 (8/γ)
  have hCm2 : 2 ≤ Cm := le_max_left _ _
  have hCm : 0 < Cm := by linarith only [hCm2]
  let M := Cm*(B+1)^2+1
  have hM : 0 < M := by dsimp [M]; positivity
  let ca := 1/(6*M)
  have hca : 0 < ca := by dsimp [ca]; positivity
  refine ⟨B,B,Cm,ca,hB,hB,hCm,hca,?_⟩
  intro η hη hη1 t r Jp m
  have ht : t = 1-Real.log η := by
    dsimp only [t]
    rw [Real.log_div (Real.exp_pos _).ne' hη.ne',Real.log_exp]
  have ht1 : 1 ≤ t := by rw [ht]; linarith only [Real.log_nonpos hη.le hη1]
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hrge : B*t ≤ (r:ℝ) := Nat.le_ceil _
  have hjge : B*t ≤ (Jp:ℝ) := Nat.le_ceil _
  have hr : 0 < r := by exact_mod_cast (mul_pos hB ht0).trans_le hrge
  have hj : 0 < Jp := by exact_mod_cast (mul_pos hB ht0).trans_le hjge
  have hmge : Cm*(r:ℝ)^2 ≤ (m:ℝ) := Nat.le_ceil _
  have hm : 0 < m := by
    exact_mod_cast (mul_pos hCm (sq_pos_of_pos (Nat.cast_pos.mpr hr : 0 < (r:ℝ)))).trans_le hmge
  have hm2 : 2*r^2 ≤ m := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hCm2 (sq_nonneg (r:ℝ))).trans hmge
  have hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ) := by
    have hz := (div_le_iff₀ hγ).mp (le_max_right (2:ℝ) (8/γ))
    nlinarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg (r:ℝ)),
      mul_le_mul_of_nonneg_left hmge hγ.le]
  have hBlog : B*t*Real.log 2 = (X+2)*t := by dsimp [B]; field_simp
  have hn : 0 ≤ -Real.log η := neg_nonneg.mpr (Real.log_nonpos hη.le hη1)
  have hJlog : -Real.log (cj*η*Real.sqrt η) ≤ B*t*Real.log 2 := by
    rw [Real.log_mul (mul_ne_zero hcj.ne' hη.ne') (Real.sqrt_pos.2 hη).ne',
      Real.log_mul hcj.ne' hη.ne',Real.log_sqrt hη.le,hBlog,ht]
    have hjLog : -Real.log cj ≤ X := (neg_le_abs (Real.log cj)).trans (le_max_left _ _)
    nlinarith only [hjLog,hn,mul_nonneg hX hn]
  have hRlog : -Real.log (cr*Real.sqrt η) ≤ B*t*Real.log 2 := by
    rw [Real.log_mul hcr.ne' (Real.sqrt_pos.2 hη).ne',Real.log_sqrt hη.le,hBlog,ht]
    have hrLog : -Real.log cr ≤ X := (neg_le_abs (Real.log cr)).trans (le_max_right _ _)
    nlinarith only [hrLog,hn,mul_nonneg hX hn]
  have hbound {n : ℕ} {x : ℝ} (hx : 0 < x) (hn : B*t ≤ (n:ℝ))
      (hlog : -Real.log x ≤ B*t*Real.log 2) : (1/2:ℝ)^n ≤ x := by
    apply (Real.log_le_log_iff (by positivity) hx).mp
    rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
    nlinarith only [hlog,mul_le_mul_of_nonneg_right hn h₂.le]
  have hRhi :(r:ℝ) ≤ (B+1)*t := by
    have hs := Nat.ceil_lt_add_one (mul_nonneg hB.le ht0.le)
    change (r:ℝ) < B*t+1 at hs
    nlinarith only [hs,ht1]
  have hMhi : (m:ℝ) ≤ M*t^2 := by
    have hs := Nat.ceil_lt_add_one (show 0 ≤ Cm*(r:ℝ)^2 by positivity)
    change (m:ℝ) < Cm*(r:ℝ)^2+1 at hs
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg r) hRhi 2
    have h1 : 1 ≤ t^2 := one_le_pow₀ ht1
    dsimp only [M]
    nlinarith only [hs,mul_le_mul_of_nonneg_left hp hCm.le,h1]
  have hcaM : 6*ca*M ≤ 1 := by dsimp [ca]; field_simp; exact le_rfl
  exact ⟨hr,hj,hm,hm2,hStencil,hbound (by positivity) hjge hJlog,
    hbound (by positivity) hrge hRlog,
    fullHorizon_uniform_tilt_margin hη hη1 hca.le hM.le (by simpa only [ht] using hMhi) hcaM⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath
