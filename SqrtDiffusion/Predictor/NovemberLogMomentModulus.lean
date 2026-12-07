import SqrtDiffusion.Predictor.NovemberComplexMomentBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A derivative-free comparison for the log moment in the retained
potential. In particular, the absolute value of the imaginary part need
not be differentiable. -/

open MeasureTheory
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {Ω : Type*} [MeasurableSpace Ω]

def logExpMoment (μ : Measure Ω) (V : Ω → ℝ) : ℝ :=
  Real.log (∫ x, Real.exp (V x) ∂μ)

private theorem logExpMoment_le_blend (μ : Measure Ω)
    {V W U : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hV : Integrable (fun x => Real.exp (V x)) μ)
    (hW : Integrable (fun x => Real.exp (W x)) μ)
    (hU : Integrable (fun x => Real.exp (U x)) μ)
    (hV0 : 0 < ∫ x, Real.exp (V x) ∂μ)
    (hW0 : 0 < ∫ x, Real.exp (W x) ∂μ)
    (hU0 : 0 < ∫ x, Real.exp (U x) ∂μ)
    (hle : ∀ x, U x ≤ a * V x + b * W x) :
    logExpMoment μ U ≤ a * logExpMoment μ V + b * logExpMoment μ W := by
  let A := logExpMoment μ V
  let B := logExpMoment μ W
  let T := a * A + b * B
  have hA : Real.exp A = ∫ x, Real.exp (V x) ∂μ := Real.exp_log hV0
  have hB : Real.exp B = ∫ x, Real.exp (W x) ∂μ := Real.exp_log hW0
  have ih (Y : Ω → ℝ) (c : ℝ) (hY : Integrable (fun x => Real.exp (Y x)) μ) :
      Integrable (fun x => Real.exp (Y x - c)) μ := by
    simpa only [Real.exp_sub] using hY.div_const (Real.exp c)
  have hpt (x : Ω) : Real.exp (U x - T) ≤
      a * Real.exp (V x - A) + b * Real.exp (W x - B) := by
    have ht : U x - T ≤ a * (V x - A) + b * (W x - B) := by
      unfold T
      linarith only [hle x, show a * (V x - A) + b * (W x - B) =
          (a * V x + b * W x) - (a * A + b * B) by ring]
    exact (Real.exp_le_exp.mpr ht).trans
      (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  have h := integral_mono (ih U T hU)
    (((ih V A hV).const_mul a).add ((ih W B hW).const_mul b)) hpt
  change (∫ x, Real.exp (U x - T) ∂μ) ≤
    (∫ x, a * Real.exp (V x - A) + b * Real.exp (W x - B) ∂μ) at h
  rw [integral_add ((ih V A hV).const_mul a) ((ih W B hW).const_mul b)] at h
  simp only [Real.exp_sub, integral_div, integral_const_mul] at h
  rw [← hA, ← hB, div_self (Real.exp_ne_zero _), div_self (Real.exp_ne_zero _),
    mul_one, mul_one, hab] at h
  have hZ : (∫ x, Real.exp (U x) ∂μ) ≤ Real.exp T := by
    simpa only [one_mul] using (div_le_iff₀ (Real.exp_pos T)).mp h
  change Real.log (∫ x, Real.exp (U x) ∂μ) ≤ T
  simpa only [Real.log_exp] using Real.log_le_log hU0 hZ

private theorem logExpMoment_le_of_le (μ : Measure Ω) {V W : Ω → ℝ}
    (hV : Integrable (fun x => Real.exp (V x)) μ)
    (hW : Integrable (fun x => Real.exp (W x)) μ)
    (hV0 : 0 < ∫ x, Real.exp (V x) ∂μ) (hle : ∀ x, V x ≤ W x) :
    logExpMoment μ V ≤ logExpMoment μ W :=
  Real.log_le_log hV0 (integral_mono hV hW (fun x => Real.exp_le_exp.mpr (hle x)))

/-- A common exponential envelope and a pointwise difference certificate
give a Lipschitz bound on two log moments. `a` is the envelope radius, which
can depend on the starting scale but not on the observed displacement. -/
theorem logExpMoment_abs_sub_le_of_envelope (μ : Measure Ω)
    {V W Q : Ω → ℝ} {ε a M : ℝ} (hε : 0 ≤ ε) (ha : 0 < a) (hM : 0 ≤ M)
    (hQ : ∀ x, 0 ≤ Q x)
    (hV : Integrable (fun x => Real.exp (V x)) μ)
    (hW : Integrable (fun x => Real.exp (W x)) μ)
    (hVa : Integrable (fun x => Real.exp (V x + a * Q x)) μ)
    (hWa : Integrable (fun x => Real.exp (W x + a * Q x)) μ)
    (hV0 : 1 ≤ ∫ x, Real.exp (V x) ∂μ) (hW0 : 1 ≤ ∫ x, Real.exp (W x) ∂μ)
    (hVM : logExpMoment μ (fun x => V x + a * Q x) ≤ M)
    (hWM : logExpMoment μ (fun x => W x + a * Q x) ≤ M)
    (hdiff : ∀ x, |V x - W x| ≤ ε * Q x) :
    |logExpMoment μ V - logExpMoment μ W| ≤ (ε / a) * M := by
  have oneWay (X Y : Ω → ℝ)
      (hX : Integrable (fun x => Real.exp (X x)) μ)
      (hY : Integrable (fun x => Real.exp (Y x)) μ)
      (hYa : Integrable (fun x => Real.exp (Y x + a * Q x)) μ)
      (hXa : Integrable (fun x => Real.exp (X x + a * Q x)) μ)
      (hX0 : 1 ≤ ∫ x, Real.exp (X x) ∂μ) (hY0 : 1 ≤ ∫ x, Real.exp (Y x) ∂μ)
      (hYM : logExpMoment μ (fun x => Y x + a * Q x) ≤ M)
      (hXM : logExpMoment μ (fun x => X x + a * Q x) ≤ M)
      (h : ∀ x, X x - Y x ≤ ε * Q x) :
      logExpMoment μ X - logExpMoment μ Y ≤ (ε / a) * M := by
    have hx : 0 < ∫ x, Real.exp (X x) ∂μ := zero_lt_one.trans_le hX0
    have hy : 0 < ∫ x, Real.exp (Y x) ∂μ := zero_lt_one.trans_le hY0
    have hlogY : 0 ≤ logExpMoment μ Y := Real.log_nonneg hY0
    have hYa0 : 0 < ∫ x, Real.exp (Y x + a * Q x) ∂μ := hy.trans_le
      (integral_mono hY hYa fun x => Real.exp_le_exp.mpr
        (le_add_of_nonneg_right (mul_nonneg ha.le (hQ x))))
    by_cases he : ε ≤ a
    · have hb : 0 ≤ ε / a := div_nonneg hε ha.le
      have hb1 : ε / a ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using he)
      have hprod : ε / a * a = ε := div_mul_cancel₀ _ ha.ne'
      have hline (x) : X x ≤ (1 - ε/a) * Y x + (ε/a) * (Y x + a * Q x) := by
        calc
          _ ≤ Y x + ε * Q x := by linarith only [h x]
          _ = _ := by linear_combination -Q x * hprod
      have hu := logExpMoment_le_blend μ (sub_nonneg.mpr hb1) hb (by ring)
        hY hYa hX hy hYa0 hx hline
      have hh := mul_le_mul_of_nonneg_left hYM hb
      nlinarith only [hu, hh, mul_nonneg hb hlogY]
    · have hb1 : 1 ≤ ε / a := (le_div_iff₀ ha).mpr (by simpa using (le_of_not_ge he))
      have hxM := (logExpMoment_le_of_le μ hX hXa hx (fun x =>
        le_add_of_nonneg_right (mul_nonneg ha.le (hQ x)))).trans hXM
      have hMM := mul_le_mul_of_nonneg_right hb1 hM
      linarith only [hxM, hlogY, hMM]
  exact abs_sub_le_iff.mpr
    ⟨oneWay V W hV hW hWa hVa hV0 hW0 hWM hVM
        (fun x => (le_abs_self _).trans (hdiff x)),
      oneWay W V hW hV hVa hWa hW0 hV0 hVM hWM
        (fun x => (le_abs_self _).trans (by simpa only [abs_sub_comm] using hdiff x))⟩

end SqrtDiffusion.Predictor.NovemberCausal
