import DiffusionLower.Dense.Grid
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The energy-masked mixture correction has a tolerance-free derivative

The multiplier is the actual F/(1+F), and F' is the score difference times F.
The large factor 4/esc^2 is cancelled by the same H entering the cutoff's
bounded derivative support. This would not follow from its sup derivative
bound alone. The lemma is entirely local and applies to any dimension.
-/

noncomputable section
open InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.SquareRoot.Revised

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem posteriorWeight_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun z : ℝ => z/(1+z)) ((1+r)^2)⁻¹ r := by
  have h : 1+r ≠ 0 := by positivity
  have h₀ : HasDerivAt (fun z : ℝ => 1+z) 1 r := (hasDerivAt_id' r).const_add 1
  have h₁ : HasDerivAt (fun z : ℝ => z/(1+z)) ((1*(1+r)-r*1)/(1+r)^2) r :=
    (hasDerivAt_id' r).div h₀ h
  have hh : (1*(1+r)-r*1)/(1+r)^2 = ((1+r)^2)⁻¹ := by
    simp only [one_mul,mul_one,add_sub_cancel_right,one_div]
  rwa [hh] at h₁

private theorem posteriorWeight_bounded {r : ℝ} (hr : 0 < r) :
    0 ≤ r/(1+r) ∧ r/(1+r) ≤ 1 ∧ r/(1+r)^2 ≤ 1/4 := by
  have h : 0 < 1+r := by positivity
  refine ⟨div_nonneg hr.le h.le, (div_le_one h).mpr (by linarith), ?_⟩
  exact (div_le_iff₀ (sq_pos_of_pos h)).2 (by nlinarith [sq_nonneg (r-1)])

private theorem gate_support_product {M z : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, |deriv Dense.cutoff y| ≤ M) (hz : 0 ≤ z) :
    |deriv Dense.cutoff z| *z ≤ 2*M := by
  by_cases hs : z ≤ 2
  · have h1 := mul_le_mul_of_nonneg_right (hb z) hz
    have h2 := mul_le_mul_of_nonneg_left hs hM
    linarith
  · rw [Dense.deriv_cutoff_of_two_le (le_of_not_ge hs), abs_zero, zero_mul]
    positivity

/-- At a fixed variance, the actual clipped correction costs
(1+4M)||DΔ|| + (1/4+2M)||Δ||², uniformly in the score tolerance. -/
theorem maskedCorrection_derivative (F : E → ℝ) (Δ : E → E)
    (x : E) (D : E →L[ℝ] E) {t esc M : ℝ}
    (ht : 0 < t) (he : 0 < esc) (hM : 0 ≤ M)
    (hχ : ∀ y, |deriv Dense.cutoff y| ≤ M)
    (hFpos : 0 < F x)
    (hF : HasFDerivAt F (F x • innerSL ℝ (Δ x)) x)
    (hΔ : HasFDerivAt Δ D x) :
    ∃ T : E →L[ℝ] E,
      HasFDerivAt
        (fun z => Dense.cutoff (4*(t*F z*‖Δ z‖^2)/esc^2) •
          (F z/(1+F z)) • Δ z) T x ∧
      ‖T‖ ≤ (1+4*M)*‖D‖ + (1/4+2*M)*‖Δ x‖^2 := by
  let r := F x
  let v := Δ x
  let F' : E →L[ℝ] ℝ := r • innerSL ℝ v
  let w := fun z : E => F z/(1+F z)
  let W' : E →L[ℝ] ℝ := ((1+r)^2)⁻¹ • F'
  let C := fun z : E => w z • Δ z
  let C' : E →L[ℝ] E := (w x) • D + W'.smulRight v
  let H := fun z : E => t*F z*‖Δ z‖^2
  let H' : E →L[ℝ] ℝ :=
    t • (r • (2 • (innerSL ℝ v).comp D) + ‖v‖^2 • F')
  let a := 4/esc^2
  let z0 := a*H x
  let B := fun z : E => Dense.cutoff (a*H z)
  let B' : E →L[ℝ] ℝ := (deriv Dense.cutoff z0) • (a • H')
  have hr : 0 < r := hFpos
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  have hD0 : 0 ≤ ‖D‖ := norm_nonneg D
  have ha : 0 < a := by dsimp [a]; positivity
  have hw : 0 ≤ w x ∧ w x ≤ 1 ∧ r/(1+r)^2 ≤ 1/4 :=
    posteriorWeight_bounded hr
  have hFn : ‖F'‖ = r*‖v‖ := by
    change ‖r • innerSL ℝ v‖ = r*‖v‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,innerSL_apply_norm]
  have hW : HasFDerivAt w W' x :=
    (posteriorWeight_hasDerivAt hr).comp_hasFDerivAt x hF
  have hC : HasFDerivAt C C' x := hW.smul hΔ
  have hH₀ : HasFDerivAt (fun z => t*(F z*‖Δ z‖^2)) H' x :=
    (hF.mul hΔ.norm_sq).const_mul t
  have hH : HasFDerivAt H H' x := by
    apply hH₀.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun z => mul_assoc t (F z) (‖Δ z‖^2))
  have hCut : HasDerivAt Dense.cutoff (deriv Dense.cutoff z0) z0 :=
    (Dense.contDiff_cutoff.differentiable (by simp) z0).hasDerivAt
  have hInner : HasFDerivAt (fun z => a*H z) (a • H') x := hH.const_mul a
  have hB₀ := hCut.comp_hasFDerivAt_of_eq x hInner (show z0 = a*H x from rfl)
  have hB : HasFDerivAt B B' x := hB₀
  have hχn : 0 ≤ B x ∧ B x ≤ 1 :=
    ⟨Dense.cutoff_nonneg _, Dense.cutoff_le_one _⟩
  have hco : ‖C x‖ ≤ ‖v‖ := by
    change ‖(w x) • v‖ ≤ ‖v‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw.1]
    exact mul_le_of_le_one_left hv hw.2.1
  have hcn : ‖C'‖ ≤ ‖D‖+‖v‖^2/4 := by
    calc
      _ ≤ ‖(w x) • D‖ + ‖W'.smulRight v‖ := norm_add_le _ _
      _ = (w x)*‖D‖ + (r/(1+r)^2)*‖v‖^2 := by
        rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
        change ‖w x‖*‖D‖ + ‖((1+r)^2)⁻¹ • F'‖*‖v‖ = _
        rw [norm_smul, hFn]
        simp only [Real.norm_eq_abs, abs_of_nonneg hw.1,
          abs_of_nonneg (show 0 ≤ ((1+r)^2)⁻¹ by positivity)]
        ring
      _ ≤ _ := by
        have h1 := mul_le_of_le_one_left hD0 hw.2.1
        have h2 := mul_le_mul_of_nonneg_right hw.2.2 (sq_nonneg ‖v‖)
        linarith
  have hHN : ‖H'‖ ≤ t*r*‖v‖*(‖v‖^2+2*‖D‖) := by
    change ‖t • (r • (2 • (innerSL ℝ v).comp D) + ‖v‖^2 • F')‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    rw [show t*r*‖v‖*(‖v‖^2+2*‖D‖) = t*(r*‖v‖*(‖v‖^2+2*‖D‖)) by ring]
    apply mul_le_mul_of_nonneg_left _ ht.le
    calc
      _ ≤ ‖r • (2 • (innerSL ℝ v).comp D)‖ + ‖‖v‖^2 • F'‖ := norm_add_le _ _
      _ = r * (2 * ‖(innerSL ℝ v).comp D‖) + ‖v‖^2*(r*‖v‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr,
          RCLike.norm_nsmul (K:=ℝ), norm_smul, hFn,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)]
        norm_num [nsmul_eq_mul]
      _ ≤ r*(2*(‖v‖*‖D‖)) + ‖v‖^2*(r*‖v‖) := by
        have h := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ v) D
        rw [innerSL_apply_norm] at h
        gcongr
      _ = _ := by ring
  have hz0 : 0 ≤ z0 := by
    change 0 ≤ a*(t*r*‖v‖^2)
    positivity
  have hbpos := gate_support_product hM hχ hz0
  have hbN : ‖B'.smulRight (C x)‖ ≤ (2*M)*(‖v‖^2+2*‖D‖) := by
    calc
      _ = |deriv Dense.cutoff z0| *a*‖H'‖*‖C x‖ := by
        simp only [B', ContinuousLinearMap.norm_smulRight_apply,norm_smul,Real.norm_eq_abs,
          abs_of_pos ha]
        ring
      _ ≤ |deriv Dense.cutoff z0| *a*
        (t*r*‖v‖*(‖v‖^2+2*‖D‖))*‖v‖ := by gcongr
      _ = (|deriv Dense.cutoff z0| *z0)*(‖v‖^2+2*‖D‖) := by
        change _ = (|deriv Dense.cutoff z0| *(a*(t*r*‖v‖^2)))*(‖v‖^2+2*‖D‖)
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbpos (by positivity)
  let T : E →L[ℝ] E := (B x) • C' + B'.smulRight (C x)
  refine ⟨T, ?_, ?_⟩
  · convert hB.smul hC using 1
    ext y
    change Dense.cutoff (4*(t*F y*‖Δ y‖^2)/esc^2) • (F y/(1+F y)) • Δ y =
      Dense.cutoff (a*H y) • (F y/(1+F y)) • Δ y
    congr 1
    dsimp [a,H]
    congr 1
    ring
  · calc
      _ ≤ ‖(B x) • C'‖ + ‖B'.smulRight (C x)‖ := norm_add_le _ _
      _ ≤ (‖D‖+‖v‖^2/4) + (2*M)*(‖v‖^2+2*‖D‖) := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hχn.1]
        exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hχn.2).trans hcn) hbN
      _ = _ := by ring

end DiffusionLower.SquareRoot.Revised
