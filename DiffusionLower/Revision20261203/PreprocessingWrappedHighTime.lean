import DiffusionLower.Revision20261203.PreprocessingWrappedSmoothing

/-! Exact all-later-time normalized wrapped density and score envelope
from one earlier uniform envelope for the actual heat evolution. -/

open MeasureTheory Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m n : ℕ}

def wrappedPayloadRatioReal (U : Fin n → Euc m) (ell v t : ℝ) (x : Euc m) : ℝ :=
  empiricalWrappedReal U ell (wrappedBridgeVariance v t) (wrappedBridgeCenter v t x) /
    empiricalWrappedReal U ell v 0

theorem empirical_wrapped_later_abs (U : Fin n → Euc m) (ell : ℝ)
    {T s eta : ℝ} (hT : 0 < T) (hs : 0 < s) (heta : eta ≤ 1)
    (hFin : ∀ y, empiricalWrappedKernel U ell T y ≠ ∞)
    (hBound : ∀ y, |empiricalWrappedReal U ell T y-1| ≤ eta)
    (x : Euc m) :
    |empiricalWrappedReal U ell (T+s) x-1| ≤ eta := by
  have hEnt (y : Euc m) : ENNReal.ofReal (1-eta) ≤ empiricalWrappedKernel U ell T y ∧
      empiricalWrappedKernel U ell T y ≤ ENNReal.ofReal (1+eta) := by
    have h := abs_le.1 (hBound y)
    constructor
    · rw [← ENNReal.ofReal_toReal (hFin y)]
      apply ENNReal.ofReal_le_ofReal
      change 1-eta ≤ empiricalWrappedReal U ell T y
      linarith
    · rw [← ENNReal.ofReal_toReal (hFin y)]
      apply ENNReal.ofReal_le_ofReal
      change empiricalWrappedReal U ell T y ≤ 1+eta
      linarith
  have H := empirical_wrapped_uniform_envelope_propagates U ell hT hs hEnt x
  have hF := ne_top_of_le_ne_top ENNReal.ofReal_ne_top H.2
  have hEta : 0 ≤ eta := (abs_nonneg _).trans (hBound x)
  have hLow := ENNReal.toReal_mono hF H.1
  have hUp := ENNReal.toReal_mono ENNReal.ofReal_ne_top H.2
  rw [ENNReal.toReal_ofReal (by linarith : 0≤1-eta)] at hLow
  rw [ENNReal.toReal_ofReal (by linarith : 0≤1+eta)] at hUp
  change 1-eta ≤ empiricalWrappedReal U ell (T+s) x at hLow
  change empiricalWrappedReal U ell (T+s) x ≤ 1+eta at hUp
  exact abs_le.2 ⟨by linarith,by linarith⟩

theorem actual_wrapped_normalized_later_weighted_envelope (U : Fin n → Euc m) (ell : ℝ)
    {T eta v t gap clock budget : ℝ} (hT : 0 < T) (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hv : 0 < v) (ht : 0 < t) (hGap : 0 < gap)
    (hV : T < v) (hS : T+gap ≤ wrappedBridgeVariance v t)
    (hclock : 0 ≤ clock) (hbudget : clock*(v/(v+t)) ≤ budget)
    (hFin : ∀ y, empiricalWrappedKernel U ell T y ≠ ∞)
    (hBound : ∀ y, |empiricalWrappedReal U ell T y-1| ≤ eta)
    (x : Euc m) :
    |empiricalWrappedReal U ell v 0-1| + |wrappedPayloadRatioReal U ell v t x-1| +
      clock*‖fderiv ℝ (wrappedPayloadRatioReal U ell v t) x‖
      ≤ eta + (2*eta+budget*eta/sqrt gap)/(1-eta) := by
  let S := wrappedBridgeVariance v t
  let A := S-T
  let Z := empiricalWrappedReal U ell v 0
  let c := v/(v+t)
  have hA0 : 0 < A := by unfold A S; linarith
  have hGA : gap ≤ A := by unfold A S; linarith
  have hZ : |Z-1| ≤ eta := by
    have H := empirical_wrapped_later_abs U ell hT (sub_pos.2 hV) heta1.le hFin hBound 0
    rw [show T+(v-T)=v by ring] at H
    exact H
  have hZL : 1-eta ≤ Z := by have := (abs_le.1 hZ).1; linarith
  have hZP : 0 < Z := by linarith
  have hC : 0 < c := div_pos hv (add_pos hv ht)
  have hH (y : Euc m) : |empiricalWrappedReal U ell S y-1| ≤ eta := by
    have H := empirical_wrapped_later_abs U ell hT hA0 heta1.le hFin hBound y
    rw [show T+A=S by unfold A; ring] at H
    exact H
  have hD : |wrappedPayloadRatioReal U ell v t x-1| ≤ 2*eta/(1-eta) := by
    change |empiricalWrappedReal U ell S (c • x)/Z-1| ≤ _
    rw [show empiricalWrappedReal U ell S (c • x)/Z-1 =
      (empiricalWrappedReal U ell S (c • x)-Z)/Z by field_simp,abs_div,abs_of_pos hZP]
    have hDZ : |empiricalWrappedReal U ell S (c • x)-Z| ≤ 2*eta := by
      rw [show empiricalWrappedReal U ell S (c • x)-Z =
        (empiricalWrappedReal U ell S (c • x)-1)+(1-Z) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm 1 Z]
      linarith [hH (c • x),hZ]
    exact (div_le_div_of_nonneg_right hDZ hZP.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hZL)
  have hHlip := empirical_wrapped_later_lipschitz U ell hT hA0 heta0 hFin hBound
  rw [show T+A=S by unfold A; ring] at hHlip
  let D := wrappedPayloadRatioReal U ell v t
  have hDLip : LipschitzWith (Real.toNNReal (((eta/sqrt A)*c)/Z)) D := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
    change |empiricalWrappedReal U ell S (c • y)/Z-
      empiricalWrappedReal U ell S (c • z)/Z| ≤ _
    rw [← sub_div,abs_div,abs_of_pos hZP]
    have H := hHlip.norm_sub_le (c • y) (c • z)
    rw [Real.norm_eq_abs,Real.coe_toNNReal _ (by positivity),← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos hC] at H
    exact (div_le_div_of_nonneg_right H hZP.le).trans_eq (by ring)
  have hDer := norm_fderiv_le_of_lipschitz ℝ (x₀:=x) hDLip
  rw [Real.coe_toNNReal _ (by positivity)] at hDer
  have hBudget0 : 0 ≤ budget := (mul_nonneg hclock hC.le).trans hbudget
  have hTDer : clock*‖fderiv ℝ D x‖ ≤ (budget*eta/sqrt gap)/(1-eta) := by
    refine (mul_le_mul_of_nonneg_left hDer hclock).trans ?_
    calc
      _ = ((clock*c)*(eta/sqrt A))/Z := by ring
      _ ≤ (budget*(eta/sqrt gap))/Z := by
        apply div_le_div_of_nonneg_right _ hZP.le
        exact mul_le_mul hbudget (div_le_div_of_nonneg_left heta0 (sqrt_pos.2 hGap) (sqrt_le_sqrt hGA))
          (by positivity) hBudget0
      _ ≤ _ := by
        calc
          _ ≤ (budget*(eta/sqrt gap))/(1-eta) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hZL
          _ = _ := by ring
  have hDec := add_le_add (add_le_add hZ hD) hTDer
  refine hDec.trans_eq ?_
  ring

theorem actual_wrapped_normalized_later_sqrt_envelope (U : Fin n → Euc m) (ell : ℝ)
    {T eta v t gap : ℝ} (hT : 0 < T) (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hv : 0 < v) (ht : 0 < t) (hGap : 0 < gap)
    (hV : T < v) (hS : T+gap ≤ wrappedBridgeVariance v t)
    (hFin : ∀ y, empiricalWrappedKernel U ell T y ≠ ∞)
    (hBound : ∀ y, |empiricalWrappedReal U ell T y-1| ≤ eta)
    (x : Euc m) :
    |empiricalWrappedReal U ell v 0-1| + |wrappedPayloadRatioReal U ell v t x-1| +
      sqrt t*‖fderiv ℝ (wrappedPayloadRatioReal U ell v t) x‖
      ≤ eta + (2*eta+sqrt v*eta/sqrt gap)/(1-eta) := by
  apply actual_wrapped_normalized_later_weighted_envelope U ell hT heta0 heta1 hv ht hGap
    hV hS (sqrt_nonneg t) _ hFin hBound x
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (add_pos hv ht)).2
  have h : sqrt t*sqrt v ≤ v+t := by
    nlinarith only [sq_nonneg (sqrt t-sqrt v),sq_sqrt ht.le,sq_sqrt hv.le,
      mul_nonneg (sqrt_nonneg t) (sqrt_nonneg v)]
  have H := mul_le_mul_of_nonneg_left h (sqrt_nonneg v)
  nlinarith only [H,congrArg (fun z => sqrt t*z) (sq_sqrt hv.le)]

end
end DiffusionLower.Revision20261203
