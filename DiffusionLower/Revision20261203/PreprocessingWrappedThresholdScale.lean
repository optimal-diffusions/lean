import DiffusionLower.Revision20261203.PreprocessingWrappedActualVisibility
import DiffusionLower.Revision20261203.PreprocessingWrappedExponentialEnvelope

/-! Exact scalar threshold calibration for the actual wrapped visibility.
There is no independent additive probability per hidden label. -/
open Real Set Filter
open scoped Topology

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2900000

theorem wrapped_threshold_width_log_scale {L c : ℝ} (hL : 0≤L) (hc : 0<c) (hc1 : c≤1) :
    ∃ D : ℝ, 0<D ∧ ∀ z : ℝ, 2≤z →
      let B := D*sqrt (log z)
      L*exp (-B^2/(2*(π/2)^2))≤c/z := by
  let a := 1+log ((1+L)/c)/log 2
  let D := sqrt (2*(π/2)^2*a)
  have h2 : 0<log 2 := log_pos (by norm_num)
  have hA0 : 0≤log ((1+L)/c) := log_nonneg ((le_div_iff₀ hc).2 (by linarith))
  have ha : 0<a := by unfold a; positivity
  have hD : 0<D := by unfold D; positivity
  refine ⟨D,hD,fun z hz => ?_⟩
  intro B
  have hz0 : 0<z := by linarith
  have hLog : log 2≤log z := log_le_log (by norm_num) hz
  have hLogz : 0≤log z := h2.le.trans hLog
  have hB : B^2/(2*(π/2)^2)=a*log z := by
    unfold B D
    rw [mul_pow,sq_sqrt hLogz,sq_sqrt (by positivity : 0≤2*(π/2)^2*a)]
    field_simp [Real.pi_ne_zero]
  have hX : log ((1+L)/c)≤(log ((1+L)/c)/log 2)*log z := by
    calc
      _ = (log ((1+L)/c)/log 2)*log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hLog (div_nonneg hA0 h2.le)
  have H : -a*log z ≤ -(log z+log ((1+L)/c)) := by
    unfold a
    linarith only [hX,show (1+log ((1+L)/c)/log 2)*log z=
      log z+(log ((1+L)/c)/log 2)*log z by ring]
  calc
    _ = L*exp (-a*log z) := by rw [neg_div,hB,neg_mul]
    _ ≤ (1+L)*exp (-(log z+log ((1+L)/c))) :=
      mul_le_mul (by linarith) (exp_le_exp.2 H) (exp_nonneg _) (by linarith)
    _ = _ := by
      rw [exp_neg,exp_add,exp_log hz0,exp_log (by positivity : 0<(1+L)/c)]
      field_simp [hc.ne',hz0.ne',show 1+L≠0 by positivity]

theorem wrapped_size_count_upper {base w : ℝ} (hb : 0≤base) (hw : 0<w) :
    (wrappedSizeCount base w:ℝ)≤1+base/(10*w) := by
  unfold wrappedSizeCount
  rw [Nat.cast_max,Nat.cast_one, max_le_iff]
  constructor
  · linarith [show 0≤base/(10*w) by positivity]
  · exact (Nat.floor_le (show 0≤base/(10*w) by positivity)).trans (by linarith)

theorem wrapped_threshold_probability_matches_size_rate
    {m r L L₀ β C D a : ℝ} (hm : 0<m) (hR : m≤r) (hL : 0<L₀) (hLL : L₀≤L)
    (hLR : L₀≤r) (hb : 0≤β) (hC : 0<C) (hD : 0<D) (ha : 0<a)
    (hFloor : log 2≤L₀) :
    let k := wrappedSizeCount (β*m) (C*(sqrt (m*L)+L))
    let B := D*sqrt L₀
    let width := a*sqrt r
    (k:ℝ)*(2*(B+3)/width) ≤ (1+β/(10*C))*(2*(D+3/sqrt (log 2))/a) := by
  intro k B width
  have hr : 0<r := hm.trans_le hR
  have hL' : 0<L := hL.trans_le hLL
  have hW : 0<C*(sqrt (m*L)+L) := by positivity
  have hL₂ : 0<sqrt (log 2) := sqrt_pos.2 (log_pos (by norm_num))
  have hUpper := wrapped_size_count_upper (mul_nonneg hb hm.le) hW
  let X := sqrt (L₀/r)
  have hX : 0≤X := sqrt_nonneg _
  have hX1 : X≤1 := by
    unfold X
    rw [sqrt_le_left zero_le_one]
    exact (div_le_iff₀ hr).2 (by simpa only [one_pow,one_mul] using hLR)
  have hOpp : β*m/(10*(C*(sqrt (m*L)+L))) ≤ (β/(10*C))*sqrt (m/L) := by
    have hIso : sqrt (m*L)*sqrt (m/L)=m := by
      rw [←sqrt_mul (by positivity : 0≤m*L),show (m*L)*(m/L)=m^2 by field_simp,sqrt_sq hm.le]
    apply (div_le_iff₀ (by positivity : 0<10*(C*(sqrt (m*L)+L)))).2
    have hP := mul_nonneg (mul_nonneg hb (sqrt_nonneg (m/L))) hL'.le
    field_simp [hC.ne']
    nlinarith only [congrArg (fun x : ℝ => β*x) hIso,hP]
  have hP2 : sqrt (m/L)*X≤1 := by
    unfold X
    rw [←sqrt_mul (by positivity : 0≤m/L),sqrt_le_left zero_le_one,one_pow]
    have H : m/L*(L₀/r)=(m/r)*(L₀/L) := by field_simp
    rw [H]
    exact (mul_le_of_le_one_right (by positivity) ((div_le_iff₀ hL').2 (by simpa using hLL))).trans
      ((div_le_iff₀ hr).2 (by simpa using hR))
  have hK : (k:ℝ)*X≤1+β/(10*C) := by
    calc
      _ ≤ (1+(β/(10*C))*sqrt (m/L))*X :=
        mul_le_mul_of_nonneg_right (hUpper.trans (add_le_add_right hOpp 1)) hX
      _ = X+(β/(10*C))*(sqrt (m/L)*X) := by ring
      _ ≤ _ := add_le_add hX1 (mul_le_of_le_one_right (by positivity) hP2)
  have hB : B+3≤(D+3/sqrt (log 2))*sqrt L₀ := by
    have H := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hFloor) (by positivity : 0≤3/sqrt (log 2))
    rw [div_mul_cancel₀ _ hL₂.ne'] at H
    unfold B
    linarith only [H,show (D+3/sqrt (log 2))*sqrt L₀=
      D*sqrt L₀+(3/sqrt (log 2))*sqrt L₀ by ring]
  have hRatio : 2*(B+3)/width≤(2*(D+3/sqrt (log 2))/a)*X := by
    calc
      _ ≤ 2*((D+3/sqrt (log 2))*sqrt L₀)/width :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (by unfold width; positivity)
      _ = _ := by
        unfold width X
        rw [sqrt_div hL.le r]
        ring
  calc
    _ ≤ (k:ℝ)*((2*(D+3/sqrt (log 2))/a)*X) := mul_le_mul_of_nonneg_left hRatio (Nat.cast_nonneg _)
    _ = ((k:ℝ)*X)*(2*(D+3/sqrt (log 2))/a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)

end
end DiffusionLower.Revision20261203
