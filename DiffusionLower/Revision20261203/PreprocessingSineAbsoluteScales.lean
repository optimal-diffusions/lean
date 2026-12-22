import DiffusionLower.Revision20261203.PreprocessingSinePhysicalField

/-! Concrete small-smoothing constants. Conservative absolute factors
make the discarded label derivative and both Gaussian crossing terms
fit the pointwise error budget without coupling dimension to precision. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3500000

def sineAbsScale (r : ℕ) (η L : ℝ) : ℝ := 80000000*(1+L)*(r+1:ℕ)^2/η
def sineAbsMask (r : ℕ) : ℝ := 1/(1000*(r+1:ℕ))
def sineAbsT (r : ℕ) (η L : ℝ) : ℝ := ((sineAbsScale r η L)^2)⁻¹
def sineAbsMinFreq (r : ℕ) (η L : ℝ) : ℝ := (sineAbsScale r η L)^2
def sineAbsLo (η : ℝ) : ℝ := η/64
def sineAbsHi (η : ℝ) : ℝ := 4*sqrt (log (64/η))
def sineAbsSpacing (η : ℝ) : ℝ := 1+2*sineAbsHi η/sineAbsLo η

theorem sine_exp_neg_le_inv {a : ℝ} (ha : 0<a) : exp (-a)≤a⁻¹ := by
  rw [exp_neg]
  exact inv_anti₀ ha (by linarith only [add_one_le_exp a])

theorem sine_abs_scale_numeric (r : ℕ) {η L : ℝ} (hη : 0<η) (hη1 : η≤1) (hL : 0≤L) :
    let A := sineAbsScale r η L
    let h := sineAbsMask r
    let T := sineAbsT r η L
    let M := sineAbsMinFreq r η L
    let lo := sineAbsLo η
    let hi := sineAbsHi η
    let B := sineAbsSpacing η
    1≤A ∧ 0<h ∧ 0<T ∧ T≤1 ∧ 1≤M ∧ 0<lo ∧ 0<hi ∧ 1<B ∧ hi<B*lo ∧
      (r:ℝ)*h≤1/100 ∧
      2*((r:ℝ)*L/h)*sqrt T+4*(r:ℝ)*exp (-h^2/(2*T))+
        2*(r:ℝ)*exp (-h^2/(8*T))+(2*lo+exp (-hi^2/16))≤η ∧
      2*((r:ℝ)*L/h)*exp (-T*M^2/4)+2*exp (-T*M^2/8)≤η := by
  intro A h T M lo hi B
  let d : ℝ := r+1
  let C : ℝ := 80000000*(1+L)
  have hd : 1≤d := by unfold d; linarith only [Nat.cast_nonneg (α:=ℝ) r]
  have hd' : 0<d := zero_lt_one.trans_le hd
  have hr : (r:ℝ)≤d := by unfold d; linarith
  have hC : 80000000≤C := by unfold C; linarith only [hL]
  have hC' : 0<C := by linarith only [hC]
  have hAeq : A=C*d^2/η := by unfold A sineAbsScale d C; push_cast; ring
  have hheq : h=1/(1000*d) := by unfold h d sineAbsMask; push_cast; ring
  have hTeq : T=(A^2)⁻¹ := rfl
  have hMeq : M=A^2 := rfl
  have hA1 : 1≤A := by
    rw [hAeq]
    apply (le_div_iff₀ hη).2
    nlinarith only [hη1,hC,sq_nonneg (d-1),hd]
  have hA0 : 0<A := zero_lt_one.trans_le hA1
  have hM1 : 1≤M := by rw [hMeq]; exact one_le_pow₀ hA1
  have hh : 0<h := by rw [hheq]; positivity
  have hT0 : 0<T := by rw [hTeq]; positivity
  have hT1 : T≤1 := by rw [hTeq]; exact (inv_le_one₀ (sq_pos_of_pos hA0)).2 (one_le_pow₀ hA1)
  have hLo : 0<lo := div_pos hη (by norm_num)
  have hLog : 0<log (64/η) := log_pos ((lt_div_iff₀ hη).2 (by linarith only [hη1]))
  have hHi : 0<hi := mul_pos (by norm_num) (sqrt_pos.2 hLog)
  have hSpacing : B=1+2*hi/lo := rfl
  have hB : 1<B := by rw [hSpacing]; exact lt_add_of_pos_right _ (by positivity)
  have hSel : hi<B*lo := by
    rw [hSpacing,add_mul,one_mul,div_mul_cancel₀ _ hLo.ne']
    linarith only [hHi,hLo]
  have hStrip : (r:ℝ)*h≤1/100 := by
    rw [hheq,← div_eq_mul_one_div]
    exact (div_le_div_of_nonneg_right hr (by positivity)).trans (by
      field_simp [hd'.ne']; nlinarith only [hd'])
  have hTroot : sqrt T=A⁻¹ := by rw [hTeq,sqrt_inv,sqrt_sq hA0.le]
  have hK0 : 0≤(r:ℝ)*L/h := by positivity
  have hL0 : 2*((r:ℝ)*L/h)*sqrt T≤η/8 := by
    rw [hTroot,hAeq,hheq]
    have H : 16000*L≤C := by unfold C; linarith only [hL]
    have H' := mul_le_mul_of_nonneg_right H hd'.le
    field_simp [hη.ne',hC'.ne',hd'.ne']
    nlinarith only [H',mul_le_mul_of_nonneg_right hr hL,hd,hη]
  have hCrossSmall : 6*(r:ℝ)*exp (-h^2/(8*T))≤η/8 := by
    have H : exp (-h^2/(8*T))≤(h^2/(8*T))⁻¹ := by
      rw [neg_div]
      exact sine_exp_neg_le_inv (by positivity)
    refine (mul_le_mul_of_nonneg_left H (by positivity)).trans ?_
    have htA : T=η^2/(C^2*d^4) := by
      rw [hTeq,hAeq]
      field_simp [hη.ne',hC'.ne',hd'.ne']
    rw [htA,hheq]
    field_simp [hη.ne',hC'.ne',hd'.ne']
    have H0 : (80000000:ℝ)^2≤C^2 := (sq_le_sq₀ (by norm_num) hC'.le).2 hC
    have H1 : (r:ℝ)*η≤d^2 :=
      (mul_le_mul hr hη1 hη.le hd'.le).trans (by nlinarith only [hd])
    nlinarith only [H0,H1]
  have hCE : 4*(r:ℝ)*exp (-h^2/(2*T))+2*(r:ℝ)*exp (-h^2/(8*T))≤η/8 := by
    have H : exp (-h^2/(2*T))≤exp (-h^2/(8*T)) := by
      rw [exp_le_exp,neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hT0]))
    have H' := mul_le_mul_of_nonneg_left H (by positivity : 0≤4*(r:ℝ))
    linarith only [H',hCrossSmall]
  have hGate : 2*lo+exp (-hi^2/16)≤η/8 := by
    have he : hi^2/16=log (64/η) := by unfold hi sineAbsHi; rw [mul_pow,sq_sqrt hLog.le]; ring
    rw [neg_div,he,exp_neg,exp_log (by positivity : 0<64/η)]
    change 2*(η/64)+(64/η)⁻¹≤η/8
    rw [inv_div]
    linarith only [hη]
  have hLate : 2*((r:ℝ)*L/h)*exp (-T*M^2/4)+2*exp (-T*M^2/8)≤η := by
    have hTM : T*M^2=A^2 := by rw [hTeq,hMeq]; field_simp [hA0.ne']
    simp only [neg_mul, hTM, neg_div]
    have H4 := sine_exp_neg_le_inv (show 0<A^2/4 by positivity)
    have H8 := sine_exp_neg_le_inv (show 0<A^2/8 by positivity)
    refine (add_le_add (mul_le_mul_of_nonneg_left H4 (by positivity)) (mul_le_mul_of_nonneg_left H8 (by norm_num))).trans ?_
    rw [hAeq,hheq]
    field_simp [hη.ne',hC'.ne',hd'.ne']
    have hd2 : 1≤d^2 := one_le_pow₀ hd
    have hc2 : 1≤C*d^2 := one_le_mul_of_one_le_of_one_le (by linarith only [hC]) hd2
    have ht : (r:ℝ)*L*d≤L*d^2 := by
      have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hL) hd'.le
      nlinarith only [H]
    have hs : 8000*(r:ℝ)*L*d+16≤C*d^2 := calc
      _ ≤ (8000*L+16)*d^2 := by linarith only [ht,hd2]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith only [hL]) (sq_nonneg d)
    have H1 := mul_le_mul_of_nonneg_left hs hη.le
    have H2 := mul_le_mul_of_nonneg_right hη1 (show 0≤C*d^2 by positivity)
    have H3 := mul_le_mul_of_nonneg_right hc2 (show 0≤C*d^2 by positivity)
    nlinarith only [H1,H2,H3]
  refine ⟨hA1,hh,hT0,hT1,hM1,hLo,hHi,hB,hSel,hStrip,?_,hLate⟩
  linarith only [hL0,hCE,hGate,hη]

end
end DiffusionLower.Revision20261203
