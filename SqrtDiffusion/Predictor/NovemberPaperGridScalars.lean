import SqrtDiffusion.Predictor.NovemberSelectedPicardTail
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Literal grid rounding and normalized scalar margins from the November
Appendix Parameters. These are arithmetic facts, independent of the
implementation of selection among the resulting candidate lengths. -/
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

/-- Fine-grid interval count: `ceil(L_u D/(4σ_h))`. -/
def paperGridCount (Lu D σ : ℝ) : ℕ := Nat.ceil (Lu*D/(4*σ))

/-- The smallest grid length exactly divides the chosen time horizon. -/
def paperFineStep (Lu D σ : ℝ) : ℝ := Lu/(paperGridCount Lu D σ : ℝ)

/-- Coarse-grid depth: the nonnegative integer floor of the base-two log. -/
def paperGridDepth (Lu D σ η : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (4*σ/(paperFineStep Lu D σ * max (η*D) (Real.sqrt D))))

/-- The actual coarse (largest) dyadic length. -/
def paperCoarseStep (Lu D σ η : ℝ) : ℝ := (2:ℝ)^(paperGridDepth Lu D σ η)*paperFineStep Lu D σ

/-- Rounding by a ceiling in the finest grid changes the target step by
at most a factor of two, and gives the exact bound on the site count. -/
theorem fine_step_rounding {Lu D σ : ℝ} (hLu : 0 < Lu) (hD : 0 < D) (hσ : 0 < σ)
    (hcount : 1 ≤ Lu*D/(4*σ)) :
    0 < paperFineStep Lu D σ ∧ (2*σ)/D ≤ paperFineStep Lu D σ ∧
      paperFineStep Lu D σ ≤ (4*σ)/D ∧ (paperGridCount Lu D σ:ℝ) ≤ 1+Lu*D/(4*σ) := by
  let x := Lu*D/(4*σ)
  let n := paperGridCount Lu D σ
  have hx : 0 ≤ x := le_trans (by norm_num) hcount
  have hxl : x ≤ (n:ℝ) := Nat.le_ceil _
  have hxu : (n:ℝ) < x+1 := Nat.ceil_lt_add_one hx
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by norm_num) (hcount.trans hxl)
  have hxn : (n:ℝ) ≤ 2*x := by linarith only [hcount,hxu]
  have hden : 0 < 4*σ := by positivity
  have hL := (div_le_iff₀ hden).mp hxl
  have hU := (le_div_iff₀ hden).mp (show (n:ℝ) ≤ (2*(Lu*D))/(4*σ) by rw [mul_div_assoc]; exact hxn)
  change 0 < Lu/(n:ℝ) ∧ 2*σ/D ≤ Lu/(n:ℝ) ∧ Lu/(n:ℝ) ≤ 4*σ/D ∧ (n:ℝ) ≤ 1+x
  exact ⟨div_pos hLu hn,(div_le_div_iff₀ hD hn).mpr (by nlinarith only [hU]),
    (div_le_div_iff₀ hn hD).mpr (by nlinarith only [hL]),by linarith only [hxu]⟩

/-- Rounding the coarsest length down to a power of two preserves the dimension
and diffusion caps, and gives the sharp smaller of the two dyadic-depth ratios. -/
theorem coarse_step_rounding {Lu D σ η : ℝ} (hLu : 0 < Lu) (hD : 1 ≤ D) (hσ : 0 < σ)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hcount : 1 ≤ Lu*D/(4*σ)) :
    let M := max (η*D) (Real.sqrt D)
    let J := paperGridDepth Lu D σ η
    let hf := paperFineStep Lu D σ
    let hc := paperCoarseStep Lu D σ η
    hf ≤ hc ∧ (2*σ)/M < hc ∧ hc ≤ (4*σ)/M ∧
      (2:ℝ)^J ≤ 2*min η⁻¹ (Real.sqrt D) := by
  dsimp only
  let M := max (η*D) (Real.sqrt D)
  let hf := paperFineStep Lu D σ
  let J := paperGridDepth Lu D σ η
  let y := 4*σ/(hf*M)
  have hd : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hD1 : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD
  have hds : 0 < Real.sqrt D := lt_of_lt_of_le (by norm_num) hD1
  have hDM : Real.sqrt D ≤ M := le_max_right ..
  have hηM : η*D ≤ M := le_max_left ..
  have hm : 0 < M := hds.trans_le hDM
  have hsD : Real.sqrt D ≤ D := by
    calc Real.sqrt D ≤ Real.sqrt D*Real.sqrt D := by
           nlinarith only [mul_le_mul_of_nonneg_left hD1 hds.le]
         _ = D := Real.mul_self_sqrt hd.le
  have hMD : M ≤ D := max_le (by nlinarith only [mul_le_mul_of_nonneg_right hη₁ hd.le]) hsD
  obtain ⟨hf0,hflo,hfhi,_⟩ := fine_step_rounding hLu hd hσ hcount
  have hfm : 0 < hf*M := mul_pos hf0 hm
  have hden : 0 < 4*σ := by positivity
  have hfmhi : hf*M ≤ 4*σ :=
    (mul_le_mul hfhi hMD hm.le (by positivity)).trans_eq (div_mul_cancel₀ _ hd.ne')
  have hy : 0 < y := div_pos hden hfm
  have hy₁ : 1 ≤ y := (le_div_iff₀ hfm).mpr (by linarith only [hfmhi])
  have hbase : 1 < (2:ℝ) := by norm_num
  have hpowLo : (2:ℝ)^J ≤ y := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le hbase hy).mp (Nat.floor_le (Real.logb_nonneg hbase hy₁))
  have hpowHi : y < 2*(2:ℝ)^J := by
    have h := (Real.logb_lt_iff_lt_rpow hbase hy).mp (Nat.lt_floor_add_one (Real.logb 2 y))
    change y < (2:ℝ)^((J:ℝ)+1) at h
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast] at h
    simpa only [mul_comm] using h
  have hpow1 : 1 ≤ (2:ℝ)^J := one_le_pow₀ hbase.le
  change hf ≤ (2:ℝ)^J*hf ∧ 2*σ/M < (2:ℝ)^J*hf ∧ (2:ℝ)^J*hf ≤ 4*σ/M ∧
    (2:ℝ)^J ≤ 2*min η⁻¹ (Real.sqrt D)
  refine ⟨by nlinarith only [mul_le_mul_of_nonneg_right hpow1 hf0.le], ?_, ?_, ?_⟩
  · exact (div_lt_iff₀ hm).mpr (by nlinarith only [(div_lt_iff₀ hfm).mp hpowHi])
  · exact (le_div_iff₀ hm).mpr (by nlinarith only [(le_div_iff₀ hfm).mp hpowLo])
  · have hbound : (2:ℝ)^J ≤ 2*D/M := by
      apply (le_div_iff₀ hm).mpr
      have hg := (div_le_iff₀ hd).mp hflo
      have hh := (le_div_iff₀ hfm).mp hpowLo
      have hl := mul_le_mul_of_nonneg_left hg (show 0 ≤ (2:ℝ)^J*M by positivity)
      have hmul : ((2:ℝ)^J*M)*(2*σ) ≤ (2*D)*(2*σ) := by
        nlinarith only [hl,mul_le_mul_of_nonneg_right hh hd.le]
      exact le_of_mul_le_mul_right hmul (by positivity)
    have huη : D/M ≤ η⁻¹ := by
      rw [← one_div η]
      apply (div_le_div_iff₀ hm hη).mpr
      nlinarith only [hηM]
    have hus : D/M ≤ Real.sqrt D := by
      apply (div_le_iff₀ hm).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hDM hds.le,Real.sq_sqrt hd.le]
    have := mul_le_mul_of_nonneg_left (le_min huη hus) (by norm_num : (0:ℝ) ≤ 2)
    exact hbound.trans (by simpa only [mul_div_assoc] using this)

/-- Every admissible length between the exact rounded endpoints supplies
all three normalized scales in `eq:optimized-parameter-check`. `h` is positive,
and the level uses the literal `4σ_h/h`; the endpoints are allowed. -/
theorem optimized_parameter_check {Lu D c_h L₁ η h : ℝ}
    (hLu : 0 < Lu) (hD : 1 ≤ D) (hch : 0 < c_h) (hL₁ : 0 < L₁) (hη : 0 < η) (hη₁ : η ≤ 1) :
    let σ := c_h/(4*L₁)
    1 ≤ Lu*D/(4*σ) → paperFineStep Lu D σ ≤ h → h ≤ paperCoarseStep Lu D σ η →
    let lev := (4*σ)/h
    0 < h ∧ (1 ≤ lev ∧ lev ≤ 2*D) ∧ L₁*h*lev = c_h ∧
      L₁*h*Real.sqrt D ≤ c_h ∧ L₁*η*h*D ≤ c_h := by
  dsimp only
  intro hcount hfh hhc
  let σ := c_h/(4*L₁)
  let M := max (η*D) (Real.sqrt D)
  let lev := 4*σ/h
  have hσ : 0 < σ := by unfold σ; positivity
  have hd : 0 < D := lt_of_lt_of_le (by norm_num) hD
  obtain ⟨hf0,hFlo,_,_⟩ := fine_step_rounding hLu hd hσ hcount
  obtain ⟨_,_,hCoarse,_⟩ := coarse_step_rounding hLu hD hσ hη hη₁ hcount
  have hh := hf0.trans_le hfh
  have hM : 0 < M := lt_of_lt_of_le (Real.sqrt_pos.2 hd) (le_max_right ..)
  have hhM : h*M ≤ 4*σ := (le_div_iff₀ hM).mp (hhc.trans hCoarse)
  have hS : h*Real.sqrt D ≤ 4*σ := by
    exact (mul_le_mul_of_nonneg_left (le_max_right (η*D) (Real.sqrt D)) hh.le).trans hhM
  have hE : h*(η*D) ≤ 4*σ := by
    exact (mul_le_mul_of_nonneg_left (le_max_left (η*D) (Real.sqrt D)) hh.le).trans hhM
  have h1 : 1 ≤ lev := (Real.one_le_sqrt.mpr hD).trans ((le_div_iff₀ hh).mpr (by nlinarith only [hS]))
  have h2 : lev ≤ 2*D := by
    apply (div_le_iff₀ hh).mpr
    nlinarith only [(div_le_iff₀ hd).mp (hFlo.trans hfh)]
  have hNorm : L₁*(4*σ) = c_h := by unfold σ; field_simp
  refine ⟨hh,⟨h1,h2⟩,?_,?_,?_⟩
  · change L₁*h*lev = c_h
    rw [← hNorm]; unfold lev; field_simp
  · nlinarith only [mul_le_mul_of_nonneg_left hS hL₁.le,hNorm]
  · nlinarith only [mul_le_mul_of_nonneg_left hE hL₁.le,hNorm]

/-- At the forced finest level the P1 `fD` cap alone supplies `f lev`.
No selector covariance certificate is needed to start the finest branch. -/
theorem fine_cap_rescale {Lu D σ f G : ℝ} (hLu : 0 < Lu) (hD : 0 < D) (hσ : 0 < σ)
    (hf : 0 ≤ f) (hcount : 1 ≤ Lu*D/(4*σ)) (hG : G ≤ f*D) :
    G ≤ f*(4*σ/paperFineStep Lu D σ) := by
  obtain ⟨hh,_,hhi,_⟩ := fine_step_rounding hLu hD hσ hcount
  have hlev : D ≤ 4*σ/paperFineStep Lu D σ := (le_div_iff₀ hh).mpr (by
    linarith only [(le_div_iff₀ hD).mp hhi])
  exact hG.trans (mul_le_mul_of_nonneg_left hlev hf)

/-- The literal logarithmic parameters in the introduction and the schedule
with `C_T=1` give the domain hypotheses for grid rounding and the Picard
log bound. In particular this uses `D=d_star+L₀`, not the ambient `d` or a
cutoff depending on the level. -/
theorem paper_log_scales {d ds η δ ξ conf ch : ℝ}
    (hd : 2 ≤ d) (hds : 1 ≤ ds) (hdsd : ds ≤ d)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1/4) (hconf : 1 ≤ conf) (hch : 0 < ch) (hch₁ : ch ≤ 1) :
    let L₀ := Real.log (d/(η*Real.sqrt δ*ξ))
    let Lu := (1/2)*Real.log (d/(δ*ξ^2))
    let D := ds+L₀
    let L₁ := conf*L₀
    let σ := ch/(4*L₁)
    2 < L₀ ∧ 1 < Lu ∧ Lu ≤ L₀ ∧ 1 ≤ D ∧ 1 ≤ L₁ ∧ Real.log (2+D) ≤ 2*L₀ ∧
      0 < σ ∧ 1 ≤ Lu*D/(4*σ) := by
  dsimp only
  let x := d/(η*Real.sqrt δ*ξ)
  let y := d/(δ*ξ^2)
  let L₀ := Real.log x
  let Lu := (1/2)*Real.log y
  let D := ds+L₀
  let L₁ := conf*L₀
  let σ := ch/(4*L₁)
  have hd0 : 0 < d := by linarith only [hd]
  have hd₁ : 1 ≤ d := by linarith only [hd]
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsδ₁ : Real.sqrt δ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ₁
  have hxden : 0 < η*Real.sqrt δ*ξ := by positivity
  have hyden : 0 < δ*ξ^2 := by positivity
  have hx0 : 0 < x := div_pos hd0 hxden
  have hy0 : 0 < y := div_pos hd0 hyden
  have hxden1 : η*Real.sqrt δ*ξ ≤ 1/4 := by
    calc η*Real.sqrt δ*ξ ≤ 1*1*(1/4) := by gcongr
         _ = _ := by ring
  have hyden1 : δ*ξ^2 ≤ 1/16 := by
    calc δ*ξ^2 ≤ 1*(1/4)^2 := by gcongr
         _ = _ := by norm_num
  have hx8 : 8 ≤ x := (le_div_iff₀ hxden).mpr (by linarith only [hxden1,hd])
  have hy8 : 8 ≤ y := (le_div_iff₀ hyden).mpr (by linarith only [hyden1,hd])
  have he1 : Real.exp 1 ≤ 11/4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have he2 : Real.exp 2 < 8 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    have he := mul_le_mul he1 he1 (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 11/4)
    linarith only [he]
  have hL₀ : 2 < L₀ := Real.exp_lt_exp.mp (by dsimp [L₀]; rw [Real.exp_log hx0]; exact he2.trans_le hx8)
  have hLu : 1 < Lu := by
    have hylog : 2 < Real.log y := Real.exp_lt_exp.mp (by rw [Real.exp_log hy0]; exact he2.trans_le hy8)
    change 1 < (1/2)*Real.log y
    linarith only [hylog]
  have hLuL₀ : Lu ≤ L₀ := by
    dsimp [Lu,L₀,x,y]
    rw [Real.log_div hd0.ne' hxden.ne',Real.log_div hd0.ne' hyden.ne',
      Real.log_mul (mul_ne_zero hη.ne' hsδ.ne') hξ.ne',Real.log_mul hη.ne' hsδ.ne',Real.log_sqrt hδ.le,
      Real.log_mul hδ.ne' (pow_ne_zero _ hξ.ne'),Real.log_pow]
    linarith only [Real.log_nonneg hd₁,Real.log_nonpos hη.le hη₁]
  have hD : 1 ≤ D := by dsimp [D]; linarith only [hds,hL₀]
  have hL₁1 : 1 ≤ L₁ := by
    change 1 ≤ conf*L₀
    have hl : 1 ≤ L₀ := by linarith only [hL₀]
    nlinarith only [mul_le_mul hconf hl (by norm_num) (show 0 ≤ conf by linarith only [hconf])]
  have hdexp : d ≤ Real.exp L₀ := by
    dsimp [L₀]; rw [Real.exp_log hx0]; apply (le_div_iff₀ hxden).mpr
    exact (mul_le_mul_of_nonneg_left (show η*Real.sqrt δ*ξ ≤ 1 by linarith only [hxden1]) hd0.le).trans_eq (mul_one d)
  have hlogD : Real.log (2+D) ≤ 2*L₀ := by
    have hAdd := Real.add_one_le_exp L₀
    have hExp : 1 ≤ Real.exp L₀ := Real.one_le_exp (by linarith only [hL₀])
    have hLE : 2+D ≤ 3*Real.exp L₀ := by dsimp [D]; linarith only [hAdd,hExp,hdsd,hdexp]
    have h3 : Real.log (3:ℝ) ≤ 2 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    calc _ ≤ Real.log (3*Real.exp L₀) := Real.log_le_log (by linarith only [hD]) hLE
         _ = Real.log 3 + L₀ := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
         _ ≤ _ := by linarith only [h3,hL₀]
  have hL₁0 : 0 < L₁ := lt_of_lt_of_le (by norm_num) hL₁1
  have hσ0 : 0 < σ := by unfold σ; positivity
  have hcount : 1 ≤ Lu*D/(4*σ) := by
    have hden : 4*σ = ch/L₁ := by unfold σ; ring
    rw [hden]
    apply (le_div_iff₀ (div_pos hch hL₁0)).mpr
    rw [one_mul]
    apply (div_le_iff₀ hL₁0).mpr
    calc ch ≤ 1 := hch₁
         _ = 1*1*1 := by norm_num
         _ ≤ Lu*D*L₁ := by gcongr
  exact ⟨hL₀,hLu,hLuL₀,hD,hL₁1,hlogD,hσ0,hcount⟩

/-- Choose the log coefficient as `b=2/C_sp` once `C_sp` is fixed. Then the
Picard count coefficient has no dependence on `C_sp` either. This avoids a
circular choice when `C_sp` also absorbs the number of tested rounds. -/
theorem picard_roundCoeff_specialize {c a Csp : ℝ} (hsp : 0 < Csp) :
    picardRoundCoeff c a (2/Csp) Csp = 3+2*picardSlackCoeff c a := by
  unfold picardRoundCoeff
  rw [div_mul_cancel₀ _ hsp.ne']
  ring

/-- The computed logarithmic `D` bound supplies `b=2/C_sp` for `ℓ=C_sp L₁`
and also the independent bound `log(2+D)≤2 L₁`. -/
theorem paper_log_bound_for_sp {D L₀ conf Csp : ℝ} (hL₀ : 0 ≤ L₀) (hconf : 1 ≤ conf)
    (hsp : 0 < Csp) (hlog : Real.log (2+D) ≤ 2*L₀) :
    Real.log (2+D) ≤ (2/Csp)*(Csp*(conf*L₀)) ∧ Real.log (2+D) ≤ 2*(conf*L₀) := by
  have h := mul_le_mul_of_nonneg_right hconf hL₀
  have hlog' : Real.log (2+D) ≤ 2*(conf*L₀) := by linarith only [hlog,h]
  refine ⟨?_,hlog'⟩
  rw [← mul_assoc,div_mul_cancel₀ _ hsp.ne']
  exact hlog'

/-- The residual per-candidate rounds and dimension factor are themselves
absorbed by the paper's confidence scale. This is a scalar, nominal site
bound and does not sum over visits or transfer to a selected path. -/
theorem round_dim_rate_le_exp {D L₁ cPic Csp : ℝ}
    (hD : 1 ≤ D) (hL : 1 ≤ L₁) (hP : 0 ≤ cPic)
    (hlog : Real.log (2+D) ≤ 2*L₁) (hsp : 4*(cPic+5) ≤ Csp) :
    let N := Nat.ceil (cPic*L₁)+1
    (N:ℝ)*D*Real.exp (-(Csp*L₁)/2) ≤ Real.exp (-(Csp*L₁)/4) := by
  let N := Nat.ceil (cPic*L₁)+1
  have hL0 : 0 ≤ L₁ := le_trans (by norm_num) hL
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hP hL0)
  have hN : (N:ℝ) ≤ (cPic+2)*L₁ := by
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [hceil,hL]
  have hd0 : 0 ≤ D := le_trans (by norm_num) hD
  have hDexp : D ≤ Real.exp (2*L₁) :=
    (by linarith : D ≤ 2+D).trans ((Real.log_le_iff_le_exp (by linarith only [hD] : 0 < 2+D)).mp hlog)
  have hC : cPic+2 ≤ Real.exp (cPic+2) := by linarith only [Real.add_one_le_exp (cPic+2)]
  have hLexp : L₁ ≤ Real.exp L₁ := by linarith only [Real.add_one_le_exp L₁]
  have hNexp : (N:ℝ) ≤ Real.exp ((cPic+2)+L₁) := by
    calc _ ≤ (cPic+2)*L₁ := hN
         _ ≤ Real.exp (cPic+2)*Real.exp L₁ := by gcongr
         _ = _ := (Real.exp_add ..).symm
  have hbudget : (cPic+2)+L₁+2*L₁+(-(Csp*L₁)/2) ≤ -(Csp*L₁)/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsp hL0,
      mul_le_mul_of_nonneg_left hL (show 0 ≤ cPic+2 by positivity)]
  calc (N:ℝ)*D*Real.exp (-(Csp*L₁)/2) ≤
      Real.exp ((cPic+2)+L₁)*Real.exp (2*L₁)*Real.exp (-(Csp*L₁)/2) := by gcongr
       _ = Real.exp ((cPic+2)+L₁+2*L₁+(-(Csp*L₁)/2)) := by
         rw [← Real.exp_add ((cPic+2)+L₁) (2*L₁),
           ← Real.exp_add ((cPic+2)+L₁+2*L₁) (-(Csp*L₁)/2)]
       _ ≤ _ := Real.exp_le_exp.mpr hbudget

open scoped ENNReal in
/-- Codomain-compatible form for the nominal bound delivered by
`measure_picardRetainedStart_exception_of_confidence_schedule`. -/
theorem round_dim_rate_le_exp_ennreal {D L₁ cPic Csp : ℝ}
    (hD : 1 ≤ D) (hL : 1 ≤ L₁) (hP : 0 ≤ cPic)
    (hlog : Real.log (2+D) ≤ 2*L₁) (hsp : 4*(cPic+5) ≤ Csp) :
    let N := Nat.ceil (cPic*L₁)+1
    (N:ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-(Csp*L₁)/2)) ≤
      ENNReal.ofReal (Real.exp (-(Csp*L₁)/4)) := by
  let N := Nat.ceil (cPic*L₁)+1
  have h := ENNReal.ofReal_le_ofReal (round_dim_rate_le_exp hD hL hP hlog hsp)
  change ENNReal.ofReal ((N:ℝ)*D*Real.exp (-(Csp*L₁)/2)) ≤ _ at h
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at h
  exact h

/-- Each integer candidate `0≤j≤J_grid` lies in the rounded interval.
The algorithm may choose a subset of these levels near the last site. -/
theorem paper_candidate_in_range {Lu D σ η : ℝ} {j : ℕ}
    (hLu : 0 < Lu) (hD : 0 < D) (hσ : 0 < σ) (hcount : 1 ≤ Lu*D/(4*σ))
    (hj : j ≤ paperGridDepth Lu D σ η) :
    let h := (2:ℝ)^j * paperFineStep Lu D σ
    paperFineStep Lu D σ ≤ h ∧ h ≤ paperCoarseStep Lu D σ η := by
  have hf := (fine_step_rounding hLu hD hσ hcount).1.le
  have hbase : (1:ℝ) ≤ 2 := by norm_num
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hbase) hf,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase hj) hf⟩

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
