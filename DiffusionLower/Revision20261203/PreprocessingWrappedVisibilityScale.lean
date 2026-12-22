import DiffusionLower.Revision20261203.PreprocessingWrappedRetentionScale
import DiffusionLower.Revision20261203.PreprocessingWrappedSizeRate

/-! The information-window calibration with an actual inverse tolerance
of order d/epsilon. All Gaussian bridge variances in a compact positive
interval share fixed local constants. -/

open Real Set MeasureTheory Filter
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal Topology

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2500000

theorem wrapped_compact_information_constants {ell : ℝ} (hl : 0<ell)
    {lo hi : ℝ≥0} (hlo : 0<lo) :
    ∃ A Q : ℝ, 0≤A ∧ 0≤Q ∧ ∀ s∈Icc lo hi,
      log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)≤A ∧
      wrappedDerivativeUpper ell s/wrappedScalarLower ell s≤Q := by
  let J := Icc lo hi
  let u := wrappedScalarUpper ell
  let l := wrappedScalarLower ell
  let q := wrappedDerivativeUpper ell
  have hp (s : ℝ≥0) (hs : s∈J) : 0<(s:ℝ) := by exact_mod_cast hlo.trans_le hs.1
  have hc : Continuous (fun s : ℝ≥0 => (s:ℝ)) := NNReal.continuous_coe
  have hπ : 0<π := Real.pi_pos
  have hu : ContinuousOn u J := by
    unfold u wrappedScalarUpper
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul
      (((continuousOn_const.mul hc.continuousOn).sqrt).inv₀
        (fun s hs => (sqrt_pos.2 (mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) hπ) (hp s hs))).ne'))))
  have hl' : ContinuousOn l J := by
    unfold l wrappedScalarLower
    apply continuousOn_const.mul
    apply ContinuousOn.mul
    · exact ((continuousOn_const.mul hc.continuousOn).sqrt).inv₀
        (fun s hs => (sqrt_pos.2 (mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) hπ) (hp s hs))).ne')
    · exact continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuousOn_const.mul hc.continuousOn)
        (fun s hs => (mul_pos (by norm_num : 0<(2:ℝ)) (hp s hs)).ne'))
  have hcv : ContinuousOn (fun s : ℝ≥0 => sqrt (2*π*(s:ℝ))) J :=
    (continuousOn_const.mul hc.continuousOn).sqrt
  have hcv2 : ContinuousOn (fun s : ℝ≥0 => sqrt (2*π*(2*(s:ℝ)))) J :=
    (continuousOn_const.mul (continuousOn_const.mul hc.continuousOn)).sqrt
  have hq : ContinuousOn q J := by
    unfold q wrappedDerivativeUpper
    exact ((((hcv.inv₀ (fun s hs => (sqrt_pos.2 (by positivity [hp s hs])).ne')).mul
      (continuousOn_const.add hc.continuousOn)).div hc.continuousOn
        (fun s hs => (hp s hs).ne')).mul hcv2).mul
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul
        (hcv2.inv₀ (fun s hs => (sqrt_pos.2 (by positivity [hp s hs])).ne')))))
  have hLpos (s : ℝ≥0) (hs : s∈J) : 0<l s := wrappedScalarLower_pos hl (hlo.trans_le hs.1)
  have hUpos (s : ℝ≥0) : 0<u s := by unfold u wrappedScalarUpper; positivity
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=lo) (b:=hi)).bddAbove_image
    ((hu.log (fun s _ => (hUpos s).ne')).sub (hl'.log (fun s hs => (hLpos s hs).ne')))
  obtain ⟨Q,hQ⟩ := (isCompact_Icc (a:=lo) (b:=hi)).bddAbove_image
    (hq.div hl' (fun s hs => (hLpos s hs).ne'))
  exact ⟨max A 0,max Q 0,le_max_right _ _,le_max_right _ _,fun s hs =>
    ⟨(hA ⟨s,hs,rfl⟩).trans (le_max_left _ _), (hQ ⟨s,hs,rfl⟩).trans (le_max_left _ _)⟩⟩

theorem wrapped_tolerance_has_polynomial_lower {m : ℕ} {ell q z k : ℝ}
    {s : ℝ≥0} (hl : 0<ell) (hs : 0<s) (hz : 1≤z) (hm : (m:ℝ)≤z)
    (hk : 0<k) (hq : 0≤q) (hQ : wrappedDerivativeUpper ell s/wrappedScalarLower ell s≤q) :
    k/(4*(1+q)*z^2) ≤ wrappedA20Tolerance m ell s (k/z) := by
  have hz0 : 0<z := by linarith
  have hms : sqrt (m:ℝ) ≤ z := by
    apply (sq_le_sq₀ (sqrt_nonneg _) hz0.le).1
    rw [sq_sqrt (Nat.cast_nonneg _)]
    exact hm.trans (by nlinarith only [hz,mul_nonneg hz0.le (sub_nonneg.2 hz)])
  have hU : wrappedLogGradientUpper m ell s ≤ q*z := by
    unfold wrappedLogGradientUpper
    exact (mul_le_mul_of_nonneg_left hQ (sqrt_nonneg _)).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hms hq)
  have hU0 := wrappedLogGradientUpper_nonneg (m:=m) hl hs
  have hDen : 1+wrappedLogGradientUpper m ell s≤(1+q)*z := by
    linarith only [hU,hz,show (1+q)*z = z+q*z by ring]
  unfold wrappedA20Tolerance
  rw [div_div]
  exact div_le_div_of_nonneg_left hk.le (by positivity)
    (by simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using
      mul_le_mul_of_nonneg_left hDen (show 0≤4*z by positivity))

theorem wrapped_payload_A20_numeric_inverse_dimension_squared {m : ℕ}
    {ell A Q d eps c₂ : ℝ} {s : ℝ≥0} (hm : 0<m) (hl : 0<ell) (hs : 0<s)
    (hd : 1≤d) (hmd : (m:ℝ)≤d) (he0 : 0<eps) (he1 : eps≤1)
    (hc0 : 0<c₂) (hc1 : c₂≤1) (hQ0 : 0≤Q)
    (hA : log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)≤A)
    (hQ : wrappedDerivativeUpper ell s/wrappedScalarLower ell s≤Q) :
    let z := d/eps
    let L := log (128*(1+Q)/c₂)+4*log z
    let w := 4*(1+A)*(sqrt ((m:ℝ)*L)+L)
    wrappedA20OutsideBound m ell s (c₂/z) w ≤ d⁻¹^2 := by
  intro z L w
  have hd0 : 0<d := by linarith
  have hdz : d≤z := (le_div_iff₀ he0).2
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he1 hd0.le)
  have hz : 1≤z := hd.trans hdz
  have hz0 : 0<z := by linarith
  have hρ : 0<c₂/z := div_pos hc0 hz0
  have hρ1 : c₂/z≤1 := (div_le_iff₀ hz0).2 (by simpa only [one_mul] using hc1.trans hz)
  let C := 128*(1+Q)/c₂
  have hC : 0<C := by unfold C; positivity
  have hC1 : 1≤C := (le_div_iff₀ hc0).2 (by simp only [one_mul]; nlinarith [hQ0,hc1])
  have hL : 0≤L := add_nonneg (log_nonneg hC1) (by positivity [log_nonneg hz])
  apply wrappedA20_paper_window_of_range hm hl hs hρ hρ1 hL (by positivity) hA
  have hInv : z⁻¹ ≤ d⁻¹ := (inv_le_inv₀ hz0 hd0).2 hdz
  have hS : z⁻¹^2 ≤ d⁻¹^2 := (sq_le_sq₀ (by positivity) (by positivity)).2 hInv
  have hTol := wrapped_tolerance_has_polynomial_lower hl hs hz (hmd.trans hdz) hc0 hQ0 hQ
  have hE : 32*exp (-L) = z⁻¹^2*(c₂/(4*(1+Q)*z^2)) := by
    change 32*exp (-(log C+4*log z))=_
    rw [neg_add,exp_add,exp_neg,exp_log hC,show 4*log z=(4:ℕ)*(log z) by norm_num,
      exp_neg,exp_nat_mul,exp_log hz0]
    unfold C
    field_simp [(show 1+Q≠0 by positivity),hc0.ne',hz0.ne']
    ring
  rw [hE]
  exact mul_le_mul hS hTol (by positivity) (by positivity)

end
end DiffusionLower.Revision20261203
