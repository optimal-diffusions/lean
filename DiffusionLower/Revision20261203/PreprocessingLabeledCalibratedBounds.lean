import DiffusionLower.Revision20261203.PreprocessingLabeledAsymptoticCalibration

/-! Joint calibration of the actual finite moderate-family hypotheses.
The error tolerances may vary arbitrarily down to their stated
exponential floors; the chosen absolute constants do not vary. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3300000

open Dense.Revised (κ kappa_pos cloudCount A₀)

def labeledModerateMass (u : ℝ) : ℝ := 32*u

structure LabeledModerateFiniteBounds (m r : ℕ) (u esc : ℝ) : Prop where
  positiveR : 0<r
  positiveM : 0<m
  positiveL : 0<labeledPublicSize m
  packing : (labeledPublicSize m:ℝ)≤(41/40:ℝ)^r
  positiveClouds : 1≤cloudCount κ m
  positiveMass : 0<labeledModerateMass u
  massCap : labeledModerateMass u≤1/2
  varianceSize : 16*(24*(m:ℝ)/cloudCount κ m)^2*(m:ℝ)^2≤
    A₀^2*(labeledModerateMass u)^2*(2:ℝ)^(cloudCount κ m)
  card : (Fintype.card (Dense.WordIndex (cloudCount κ m)):ℝ)≤exp (κ*m)
  retained : (1/2:ℝ≥0∞)≤Dense.Revised.bookLaw m (cloudCount κ m)
    (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT (labeledModerateMass u) labeledAbsB)
  early : (r:ℝ)*(((labeledPublicSize m:ℝ)*exp (-(r/4)/(16*labeledAbsT)))^2+
    (labeledPublicSize m:ℝ)*exp (-(r/4)/(128*labeledAbsT)))+
    4*(m:ℝ)*((labeledPublicSize m:ℝ)*exp (-(r/4)/(128*labeledAbsT)))≤(3/4:ℝ)*esc^2
  late : (2*((r:ℝ)/(2*labeledAbsT)+2))*((labeledModerateMass u)^2*exp (-labeledAbsB*m/4))≤esc^2
  gate : (labeledPublicSize m:ℝ)*exp (-(r/4)/(4*labeledAbsT))≤1/4
  label : (labeledPublicSize m:ℝ)*exp (-(r/4)/32)≤1/4
  payload : exp (-(m:ℝ)/20)≤1/4
  blind : 4*exp (-(Cloud.Revised.falseHitRate-κ)*m)≤labeledModerateMass u/16
  paid : exp (labeledAbsRate*(r+m:ℕ))≤(labeledPublicSize m:ℝ)/4

theorem labeled_moderate_finite_bounds_from_large_dimensions {m r : ℕ}
    (hm : 0<m) (hMr : m≤r) (hRm : r≤m+1)
    (hd : 8*log 2≤κ*(m:ℝ))
    (hds : 16*(24*Dense.Revised.cloudRatio)^2*(m:ℝ)^2≤A₀^2*exp (κ*(m:ℝ)/16))
    (hLog : log (8:ℝ)≤5*labeledAbsRate*m)
    (hPoly : 8*(m:ℝ)*exp (-(10*labeledAbsRate*m))≤3/4)
    {u esc : ℝ} (hu : exp (-labeledAbsRate*(r+m:ℕ))≤u) (hu1 : u≤1/64)
    (hes : exp (-(2*labeledAbsRate)*(r+m:ℕ))≤esc^2) :
    LabeledModerateFiniteBounds m r u esc := by
  let c := labeledAbsRate
  let T := labeledAbsT
  let L := labeledPublicSize m
  let a := (r:ℝ)/4
  let β := labeledModerateMass u
  let S := exp (-(16*c*m))
  have hc : 0<c := labeledAbsRate_pos
  have hTR : 1≤T := labeledAbsT_ge_one
  have hT : 0<T := labeledAbsT_pos
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hmR : 0≤(m:ℝ) := Nat.cast_nonneg _
  have hrM : (m:ℝ)≤r := by exact_mod_cast hMr
  have hr2 : (r:ℝ)≤2*m := by exact_mod_cast (show r≤2*m by omega)
  have hD : ((r+m:ℕ):ℝ)≤3*m := by exact_mod_cast (show r+m≤3*m by omega)
  have hU : exp (-(3*c*m))≤u := (exp_le_exp.2 (by
    have H := mul_le_mul_of_nonneg_left hD hc.le
    linarith only [H])).trans hu
  have hES : exp (-(6*c*m))≤esc^2 := (exp_le_exp.2 (by
    have H := mul_le_mul_of_nonneg_left hD (show 0≤2*c by positivity)
    linarith only [H])).trans hes
  have hb : 0<β := by
    have hu0 := (exp_pos _).trans_le hU
    unfold β labeledModerateMass
    positivity
  have hb' : β≤1/2 := by unfold β labeledModerateMass; linarith only [hu1]
  have hb1 : β≤1 := hb'.trans (by norm_num)
  have hβsq : β^2≤1 := (sq_le_sq₀ hb.le zero_le_one).2 hb1 |>.trans_eq (by norm_num)
  have hQ : (L:ℝ)*exp (-a/(128*T))≤S := by
    have hL : (L:ℝ)≤exp (8*c*m) := Nat.floor_le (exp_nonneg _)
    refine (mul_le_mul_of_nonneg_right hL (exp_nonneg _)).trans ?_
    rw [← exp_add]
    apply exp_le_exp.2
    have hP : 16*c≤1/(1024*T) := labeledAbsRate_time
    have H : 32*c≤1/(512*T) := by
      calc
        _ = 2*(16*c) := by ring
        _ ≤ 2*(1/(1024*T)) := mul_le_mul_of_nonneg_left hP (by norm_num)
        _ = _ := by ring
    have H' : 32*c*(m:ℝ)≤(m:ℝ)/(512*T) := by
      rw [div_eq_inv_mul,← one_div]
      exact mul_le_mul_of_nonneg_right H hmR
    have HA : (m:ℝ)/(512*T)≤a/(128*T) := by
      have y := div_le_div_of_nonneg_right hrM (by positivity : 0≤512*T)
      unfold a
      convert y using 1
      ring
    have H0 : 0≤c*m := mul_nonneg hc.le hmR
    change _≤ -(16*c*m)
    rw [neg_div]
    linarith only [HA,H',H0]
  have hSt : S = exp (-(10*c*m))*exp (-(6*c*m)) := by
    rw [← exp_add]; unfold S; congr 1; ring
  have h10 : exp (-(10*c*m))≤3/32 := by
    have H := mul_le_mul_of_nonneg_right hm1 (exp_nonneg (-(10*c*m)))
    change 8*(m:ℝ)*exp (-(10*c*m))≤3/4 at hPoly
    linarith only [H,hPoly]
  have hS : S≤1/4 := by
    have H : exp (-(6*c*m))≤1 := exp_le_one_iff.2 (by nlinarith only [mul_nonneg hc.le hmR])
    rw [hSt]
    have H' := mul_le_mul h10 H (exp_nonneg _) (by norm_num : (0:ℝ)≤3/32)
    linarith only [H']
  have hSpos : 0≤S := exp_nonneg _
  have hLv : exp (-labeledAbsB*m/4)≤S := by
    apply exp_le_exp.2
    have H := mul_le_mul_of_nonneg_right labeledAbsRate_book hmR
    change 16*c*(m:ℝ)≤κ/1024*m at H
    change -(κ/16)*(m:ℝ)/4≤-(16*c*m)
    nlinarith only [H,mul_nonneg hc.le hmR]
  have hDamp (den : ℝ) (hden : 0<den) (hden' : den≤128*T) :
      (L:ℝ)*exp (-a/den)≤S := by
    have ha : 0≤a := by unfold a; positivity
    have H := div_le_div_of_nonneg_left ha hden hden'
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by simp only [neg_div]; linarith only [H]))
      (Nat.cast_nonneg _)).trans hQ
  have hES' : 8*(m:ℝ)*S≤(3/4:ℝ)*esc^2 := by
    rw [hSt,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hPoly (exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hES (by norm_num))
  obtain ⟨hL0,hLP,hPay⟩ := labeled_public_size_bounds hLog
  have hC0 : 0≤c*m := mul_nonneg hc.le hmR
  have hPS : exp (-(m:ℝ)/20)≤S := by
    have H : 16*c≤1/1024 := labeledAbsRate_time.trans
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<1024)
        (by nlinarith only [hTR]))
    have H' := mul_le_mul_of_nonneg_right H hmR
    apply exp_le_exp.2
    nlinarith only [H',hmR]
  refine ⟨hm.trans_le hMr,hm,hL0,?_,Dense.Revised.cloudCount_pos kappa_pos hd,hb,hb',?_,
    Dense.Revised.wordIndex_card_le_exp kappa_pos hd,
    labeled_calibrated_private_book_retention hm hd hb hb1 (hLv.trans (hS.trans (by norm_num))),
    ?_,?_,?_,?_,hPS.trans hS,?_,?_⟩
  · exact hLP.trans (pow_le_pow_right₀ (by norm_num) hMr)
  · apply Dense.Revised.variance_size_of_threshold hd hds
    refine (Dense.Revised.minimum_mass_le_exp kappa_pos hd).trans ?_
    have H := mul_le_mul_of_nonneg_right labeledAbsRate_book hmR
    have hE : exp (-(κ*(m:ℝ))/32)≤exp (-(3*c*m)) := by
      apply exp_le_exp.2
      change 16*c*(m:ℝ)≤κ/1024*m at H
      nlinarith only [H,hC0]
    refine (hE.trans hU).trans ?_
    unfold labeledModerateMass
    linarith only [(exp_pos (-(3*c*m))).trans_le hU]
  · change (r:ℝ)*(((L:ℝ)*exp (-a/(16*T)))^2+(L:ℝ)*exp (-a/(128*T)))+
      4*(m:ℝ)*((L:ℝ)*exp (-a/(128*T)))≤_
    have hZ1 := hDamp (16*T) (by positivity) (by linarith only [hT])
    have hZ2 : ((L:ℝ)*exp (-a/(16*T)))^2≤S :=
      ((sq_le_sq₀ (by positivity) hSpos).2 hZ1).trans
        (by rw [pow_two]; exact mul_le_of_le_one_right hSpos (hS.trans (by norm_num)))
    have H := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hZ2 hQ) (Nat.cast_nonneg (α:=ℝ) r))
      (mul_le_mul_of_nonneg_left hQ (by positivity : 0≤4*(m:ℝ)))
    refine H.trans (le_trans ?_ hES')
    have H' := mul_le_mul_of_nonneg_right hr2 hSpos
    nlinarith only [H']
  · change (2*((r:ℝ)/(2*T)+2))*(β^2*exp (-labeledAbsB*m/4))≤_
    have hHalf : (r:ℝ)/(2*T)≤r := div_le_self (Nat.cast_nonneg _) (by linarith only [hTR])
    have C1 : 2*((r:ℝ)/(2*T)+2)≤8*(m:ℝ) := by linarith only [hHalf,hr2,hm1]
    have C2 : β^2*exp (-labeledAbsB*m/4)≤S := (mul_le_of_le_one_left (exp_nonneg _) hβsq).trans hLv
    exact (mul_le_mul C1 C2 (by positivity) (by positivity)).trans
      (hES'.trans (by linarith only [sq_nonneg esc]))
  · exact (hDamp (4*T) (by positivity) (by linarith only [hT])).trans hS
  · exact (hDamp 32 (by norm_num) (by linarith only [hTR])).trans hS
  · have H := mul_le_mul_of_nonneg_right labeledAbsRate_book hmR
    have hK : (Cloud.Revised.falseHitRate-κ)=κ := by unfold κ; ring
    rw [hK]
    have hB : exp (-(κ*(m:ℝ)))≤S := by
      apply exp_le_exp.2
      change 16*c*(m:ℝ)≤κ/1024*m at H
      nlinarith only [H,hC0]
    change _≤β/16
    rw [neg_mul]
    refine (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤4)).trans ?_
    have hE : exp (-(6*c*m))≤u :=
      (exp_le_exp.2 (by nlinarith only [hC0])).trans hU
    have H' := mul_le_mul h10 hE (exp_nonneg (-(6*c*m))) (by norm_num : (0:ℝ)≤3/32)
    rw [hSt]
    unfold β labeledModerateMass
    linarith only [H',(exp_pos (-(3*c*m))).trans_le hU]
  · exact (exp_le_exp.2 (by
      have H := mul_le_mul_of_nonneg_left hD hc.le
      change c*((r+m:ℕ):ℝ)≤3*c*m
      linarith only [H])).trans hPay

end
end DiffusionLower.Revision20261203
