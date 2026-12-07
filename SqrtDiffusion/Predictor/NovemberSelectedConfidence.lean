import SqrtDiffusion.Predictor.NovemberSelectedPaperParameters

/-! Confidence bookkeeping. The cutoff-independent prefactor carries an
exponential in k₀; a merely polynomial k₀(C_conf) would not suffice to infer
logarithmic loss. P1 gives a linear k₀ bound, and a smaller positive c_h
controls the other branch without changing powers of D or p. -/
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

/-- Fixed coefficient of ρ² in the Gaussian transport exponent. -/
def gaussCoeff (f w c k₀ a : ℝ) : ℝ := 4*k₀+576*a^2+6*(jacCoeff f w)^2+260*k₀/c

/-- Tightening the normalized step margin does not lose any original gate. -/
theorem stepSmall_mono {f w c ρ s : ℝ} (hf : 0 ≤ f) (hw : 0 ≤ w)
    (hρ : StepSmall f w c ρ) (hs : 0 ≤ s) (hsρ : s ≤ ρ) : StepSmall f w c s := by
  have hv : 0 ≤ velCoeff f w := by unfold velCoeff; positivity
  have hb : 0 ≤ pairCoeff f w := by unfold pairCoeff absCoeff; positivity
  have hm : 0 ≤ slopeCoeff f := by unfold slopeCoeff; positivity
  have hl : 0 ≤ lipCoeff f w := by unfold lipCoeff; positivity
  have hd : 0 ≤ derivCoeff f w := by unfold derivCoeff; positivity
  have hj : 0 ≤ jacCoeff f w := by unfold jacCoeff; positivity
  constructor
  · exact hsρ.trans hρ.one
  · exact (mul_le_mul_of_nonneg_left hsρ (by norm_num)).trans hρ.mom
  · exact (mul_le_mul_of_nonneg_left hsρ hm).trans hρ.m
  · exact (mul_le_mul_of_nonneg_left hsρ hb).trans hρ.pair
  · exact (mul_le_mul_of_nonneg_left hsρ hv).trans hρ.vel
  · exact (mul_le_mul_of_nonneg_left hsρ (by positivity)).trans hρ.near
  · exact (mul_le_mul_of_nonneg_left hsρ (by positivity)).trans hρ.jac
  · exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs (hs.trans hsρ)).mpr hsρ) (by norm_num)).trans hρ.logdet

/-- A positive, level- and dimension-independent ρ can be chosen to bound
the grid prefactor by 9 and the Gaussian exponent by 2. -/
theorem exists_confidence_step {f w c k₀ a : ℝ} (hf : 1 ≤ f) (hw : 0 ≤ w)
    (hc : 0 < c) (hk : 0 ≤ k₀) : ∃ ρ : ℝ, 0 < ρ ∧ StepSmall f w c ρ ∧
      4*meshCoeff c*k₀*ρ ≤ 1 ∧ ρ^2*gaussCoeff f w c k₀ a ≤ 2 := by
  obtain ⟨r,hr,hrS⟩ := exists_stepSmall hf hw hc
  have hm : 0 ≤ meshCoeff c := by unfold meshCoeff; positivity
  have hj : 0 ≤ gaussCoeff f w c k₀ a := by unfold gaussCoeff; positivity
  let b := 1+4*meshCoeff c*k₀+gaussCoeff f w c k₀ a
  have hb : 0 < b := by dsimp [b]; positivity
  let s := min r b⁻¹
  have hs : 0 < s := lt_min hr (inv_pos.mpr hb)
  have hsr : s ≤ r := min_le_left ..
  have hsb : s ≤ b⁻¹ := min_le_right ..
  have hs₁ : s ≤ 1 := hsr.trans hrS.one
  have hgm : 0 ≤ 4*meshCoeff c*k₀ := by positivity
  refine ⟨s,hs,stepSmall_mono (le_trans (by norm_num) hf) hw hrS hs.le hsr,?_,?_⟩
  · calc _ ≤ (4*meshCoeff c*k₀)*b⁻¹ := mul_le_mul_of_nonneg_left hsb hgm
         _ ≤ 1 := (mul_inv_le_iff₀ hb).mpr (by dsimp [b]; linarith only [hj])
  · have h₁ : s^2 ≤ s := by nlinarith only [mul_le_mul_of_nonneg_right hs₁ hs.le]
    calc s^2*gaussCoeff f w c k₀ a ≤ b⁻¹*gaussCoeff f w c k₀ a := mul_le_mul_of_nonneg_right (h₁.trans hsb) hj
         _ = gaussCoeff f w c k₀ a*b⁻¹ := mul_comm ..
         _ ≤ 1 := (mul_inv_le_iff₀ hb).mpr (by dsimp [b]; linarith only [hgm])
         _ ≤ 2 := by norm_num

/-- The genuine worst-case dependence of this sufficient bound is linear
in k₀ at the level of the log-prefactor (not logarithmic in k₀). -/
theorem rateCoeff_le_exp {f w c k₀ a ρ : ℝ} (hc : 0 < c) (hk : 0 ≤ k₀) (hr : 0 ≤ ρ)
    (hmesh : 4*meshCoeff c*k₀*ρ ≤ 1) (hB : ρ^2*gaussCoeff f w c k₀ a ≤ 2) :
    rateCoeff f w c k₀ a ρ ≤ Real.exp ((5/4)*meshCoeff c*k₀+19) := by
  let t := (5/4)*meshCoeff c*k₀
  let B := ρ^2*gaussCoeff f w c k₀ a
  have hm : 0 ≤ meshCoeff c := by unfold meshCoeff; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hB1 : B/2 ≤ t+1 := by change B ≤ 2 at hB; linarith only [hB,ht]
  have hgrid : (2+4*meshCoeff c*k₀*ρ)^2 ≤ 9 := by
    have h3 : 2+4*meshCoeff c*k₀*ρ ≤ 3 := by linarith only [hmesh]
    nlinarith only [(sq_le_sq₀ (by positivity) (by norm_num)).mpr h3]
  have hC : max (Real.exp t) (2*Real.exp (B/2)) ≤ 2*Real.exp (t+1) := by
    apply max_le
    · have h := Real.exp_le_exp.mpr (by linarith : t ≤ t+1)
      linarith only [h,(Real.exp_pos (t+1)).le]
    · gcongr
  have h18 : (18:ℝ) ≤ Real.exp 18 := by linarith only [Real.add_one_le_exp (18:ℝ)]
  change (2+4*meshCoeff c*k₀*ρ)^2 * (max (Real.exp t) (2*Real.exp (B/2))) ≤ Real.exp (t+19)
  calc _ ≤ 9*(2*Real.exp (t+1)) := mul_le_mul hgrid hC (le_max_of_le_left (Real.exp_pos _).le) (by norm_num)
       _ = 18*Real.exp (t+1) := by ring
       _ ≤ Real.exp 18*Real.exp (t+1) := by gcongr
       _ = Real.exp (t+19) := by rw [← Real.exp_add]; congr 1; ring

/-- Once P1 supplies k₀≤k_bar C_conf, choose C_sp just once, independently
of C_conf, to absorb the cap-dependent exponential. Round and D factors are
separate and can be absorbed with `absorb_nominal` when their logs are budgeted. -/
theorem absorb_linear_cap {f w c k₀ a ρ kbar conf L₀ Csp : ℝ}
    (hc : 0 < c) (hk : 0 ≤ k₀) (hr : 0 ≤ ρ) (hbar : 0 ≤ kbar)
    (hconf : 1 ≤ conf) (hlog : 1 ≤ L₀) (hK : k₀ ≤ kbar*conf)
    (hsp : 2*((5/4)*meshCoeff c*kbar+22) ≤ Csp)
    (hmesh : 4*meshCoeff c*k₀*ρ ≤ 1) (hB : ρ^2*gaussCoeff f w c k₀ a ≤ 2) :
    let ℓ := Csp*(conf*L₀)
    rateCoeff f w c k₀ a ρ * Real.exp (3-ℓ) ≤ Real.exp (-ℓ/2) := by
  dsimp only
  have hm : 0 ≤ meshCoeff c := by unfold meshCoeff; positivity
  have hconf0 : 0 ≤ conf := le_trans (by norm_num) hconf
  have hsp0 : 0 ≤ Csp := by
    have hz : 0 ≤ (5/4)*meshCoeff c*kbar := by positivity
    linarith only [hz,hsp]
  have hs1 := mul_le_mul_of_nonneg_left hK (show 0 ≤ (5/4)*meshCoeff c by positivity)
  have hs2 := mul_le_mul_of_nonneg_right hsp hconf0
  have hs3 := mul_le_mul_of_nonneg_left hlog (mul_nonneg hsp0 hconf0)
  have ht : (5/4)*meshCoeff c*k₀+19+(3-Csp*(conf*L₀)) ≤ -(Csp*(conf*L₀))/2 := by
    nlinarith only [hs1,hs2,hs3,hconf]
  calc _ ≤ Real.exp ((5/4)*meshCoeff c*k₀+19) * Real.exp (3-Csp*(conf*L₀)) :=
         mul_le_mul_of_nonneg_right (rateCoeff_le_exp hc hk hr hmesh hB) (Real.exp_pos _).le
       _ = Real.exp (((5/4)*meshCoeff c*k₀+19)+(3-Csp*(conf*L₀))) := (Real.exp_add ..).symm
       _ ≤ _ := Real.exp_le_exp.mpr ht

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
