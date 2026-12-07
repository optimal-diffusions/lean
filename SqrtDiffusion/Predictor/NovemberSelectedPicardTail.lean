import SqrtDiffusion.Predictor.NovemberSelectedConfidence

/-! The scalar margin in `eq:picard-finite-tail`. `lev` is the level
`4σ_h/h`, `Bv` is the uniform derivative cap and `H'` is the actual
maximum time-radius bound used by the Lean analytic Picard theorem. -/
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

/-- The actual complex-domain time width is at most `5h/4`. -/
theorem tapered_width {h γ τ : ℝ} (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hγs : γ ≤ 1/16)
    (hτ : 0 ≤ τ) (hτh : τ ≤ h) :
    0 ≤ h+2*γ*(h+τ) ∧ h+2*γ*(h+τ) ≤ (5/4)*h := by
  have hb : (1:ℝ)*h*1 ≤ (4/5)*((5/4)*h)  := by nlinarith only []
  simpa only [one_mul,mul_one] using
    tapered_step hh hτ hτh hγ hγs (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1) hb

/-- `C_ctr = (5/4) velCoeff f w` is an admissible fixed choice for the
paper's `varrho = C_ctr h lev`; it dominates the kernel's `Bv H'`. -/
theorem contraction_ratio {p h γ τ lev f w c ρ : ℝ}
    (hp : 4 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hγs : γ ≤ 1/16) (hτ : 0 ≤ τ) (hτh : τ ≤ h)
    (hlv : 0 ≤ lev) (hf : 0 ≤ f) (hw : 0 ≤ w)
    (hρ : StepSmall f w c ρ) (hbudget : p*h*lev ≤ (4/5)*ρ) :
    let H' := h+2*γ*(h+τ)
    let Bv := velCoeff f w*lev
    let varrho := (5/4)*velCoeff f w*h*lev
    0 ≤ Bv*H' ∧ Bv*H' ≤ varrho ∧ varrho ≤ 1/2 := by
  dsimp only
  obtain ⟨hH,hwidth⟩ := tapered_width hh hγ hγs hτ hτh
  have hv : 0 ≤ velCoeff f w := by unfold velCoeff; positivity
  have hh' : 4*h*lev ≤ (4/5)*ρ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hh) hlv).trans hbudget
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hwidth (mul_nonneg hv hlv)]
  · nlinarith only [mul_le_mul_of_nonneg_left hh' hv,hρ.vel]

/-- The same mesh budget used to absorb the nominal mass prefactor also
absorbs the entire `sqrt k₀` in the displacement log-modulus. This keeps
`c_P` independent of the P1 cap growth in `C_conf`. -/
theorem grid_margin_sqrt_cap {c k₀ ρ : ℝ} (hc : 0 < c) (hk₀ : 0 ≤ k₀)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hgrid : 4*meshCoeff c*k₀*ρ ≤ 1) :
    ρ*Real.sqrt k₀ ≤ 1 := by
  have hm : 1 ≤ 4*meshCoeff c := by
    unfold meshCoeff
    linarith only [show 0 ≤ 12/c from by positivity]
  have hkρ : k₀*ρ ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg hk₀ hρ),hgrid]
  have hρsq : ρ^2 ≤ ρ := by nlinarith only [mul_le_mul_of_nonneg_right hρ₁ hρ]
  have hsq : (ρ*Real.sqrt k₀)^2 ≤ (1:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt hk₀]
    nlinarith only [mul_le_mul_of_nonneg_right hρsq hk₀,hkρ]
  exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq

/-- Fixed coefficient for `sqrt D` after the factor `1/(1-r)` has been
bounded by two. It depends only on the absolute P1 scale and amplitude. -/
def picardSlackCoeff (c a : ℝ) : ℝ := 12*(8/c+4)*a

/-- Bound the actual log-modulus times the unweighted displacement scale,
before using the decay in the Picard round number. -/
theorem log_modulus_amp_le {p H lev D c k₀ a ρ : ℝ}
    (hlevD : lev ≤ 2*D)
    (hc : 0 < c) (hk₀ : 0 ≤ k₀) (ha : 0 ≤ a)
    (htrace : p*H*Real.sqrt D ≤ ρ) (hcap : ρ*Real.sqrt k₀ ≤ 1) :
    ((8/c+4)*p*Real.exp 1*Real.sqrt (k₀*D))*((a*Real.sqrt lev)*H) ≤
      6*(8/c+4)*a*Real.sqrt D := by
  have hs : Real.sqrt lev ≤ 2*Real.sqrt D := by
    have hs2 : Real.sqrt (2:ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    calc Real.sqrt lev ≤ Real.sqrt (2*D) := Real.sqrt_le_sqrt hlevD
         _ = Real.sqrt 2*Real.sqrt D := Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) D
         _ ≤ _ := by gcongr
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hP : (p*H*Real.sqrt D)*Real.sqrt k₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_right htrace (Real.sqrt_nonneg k₀)).trans hcap
  calc _ = ((8/c+4)*Real.exp 1*a*Real.sqrt lev)*((p*H*Real.sqrt D)*Real.sqrt k₀) := by
           rw [Real.sqrt_mul hk₀ D]; ring
       _ ≤ ((8/c+4)*Real.exp 1*a*Real.sqrt lev)*1 := by gcongr
       _ ≤ ((8/c+4)*3*a)*(2*Real.sqrt D) := by rw [mul_one]; gcongr
       _ = _ := by ring

/-- The geometric tail is at most `2(1/2)^N`, with a positive denominator. -/
theorem geometric_tail_le (N : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1/2) :
    r^N/(1-r) ≤ 2*(1/2:ℝ)^N := by
  apply (div_le_iff₀ (by linarith only [hr] : 0 < 1-r)).mpr
  calc r^N ≤ (1/2:ℝ)^N := by gcongr
       _ = (2*(1/2:ℝ)^N)*(1/2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hr]) (by positivity)

/-- Use a *single* logarithmic Picard count, with the literal ceiling.
`C_P≥b+2Q` suffices for `Q√D (1/2)^ceil(C_P L₁)≤1` whenever
`log(2+D)≤b L₁` and `L₁≥1`. -/
theorem geometric_ceil_le_one {L₁ D b Q cPic : ℝ}
    (hL : 1 ≤ L₁) (hD : 1 ≤ D) (hQ : 0 ≤ Q)
    (hlog : Real.log (2+D) ≤ b*L₁) (hCP : b+2*Q ≤ cPic) :
    Q*Real.sqrt D*(1/2:ℝ)^(Nat.ceil (cPic*L₁)) ≤ 1 := by
  let N := Nat.ceil (cPic*L₁)
  have hDe : D ≤ Real.exp (b*L₁) :=
    (by linarith : D ≤ 2+D).trans ((Real.log_le_iff_le_exp (by linarith only [hD] : 0 < 2+D)).mp hlog)
  have hDs : Real.sqrt D ≤ Real.exp ((b*L₁)/2) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
    rw [sq,← Real.exp_add,show (b*L₁)/2+(b*L₁)/2=b*L₁ by ring]
    exact hDe
  have hhalf : (1/2:ℝ) ≤ Real.exp (-1/2) := by linarith only [Real.add_one_le_exp (-1/2:ℝ)]
  have hpow : (1/2:ℝ)^N ≤ Real.exp ((N:ℝ)*(-1/2)) := by rw [Real.exp_nat_mul]; gcongr
  have hQE : Q ≤ Real.exp Q := by linarith only [Real.add_one_le_exp Q]
  have hn : cPic*L₁ ≤ (N:ℝ) := Nat.le_ceil _
  have he : Q+(b*L₁)/2+(N:ℝ)*(-1/2) ≤ 0 := by
    nlinarith only [mul_le_mul_of_nonneg_right hCP (by linarith only [hL] : 0 ≤ L₁),
      mul_le_mul_of_nonneg_left hL hQ,hn]
  calc _ ≤ Real.exp Q*Real.exp ((b*L₁)/2)*Real.exp ((N:ℝ)*(-1/2)) := by gcongr
       _ = Real.exp (Q+(b*L₁)/2+(N:ℝ)*(-1/2)) := by rw [Real.exp_add,Real.exp_add]
       _ ≤ 1 := by simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr he)

/-- The actual scalar gates of `centeredPicard_solution_of_retainedStart`,
with `N=K_Pic=ceil(c_P L₁)` and *not* `K_Pic+1` here. The latter is the
number of finite tests, not the power in the geometric error. -/
theorem picard_finite_tail_of_budgets {p h γ τ lev D f w c k₀ a ρ L₁ b cPic : ℝ}
    (hp : 4 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hγs : γ ≤ 1/16) (hτ : 0 ≤ τ) (hτh : τ ≤ h)
    (hlev : 0 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 0 ≤ f) (hw : 0 ≤ w) (hc : 0 < c) (hk₀ : 0 ≤ k₀) (ha : 0 ≤ a)
    (hρ : StepSmall f w c ρ) (hgrid : 4*meshCoeff c*k₀*ρ ≤ 1)
    (hlevBudget : p*h*lev ≤ (4/5)*ρ) (htraceBudget : p*h*Real.sqrt D ≤ (4/5)*ρ)
    (hL : 1 ≤ L₁) (hlog : Real.log (2+D) ≤ b*L₁)
    (hCP : b+2*picardSlackCoeff c a ≤ cPic) :
    let H' := h+2*γ*(h+τ)
    let Bv := velCoeff f w*lev
    let A := a*Real.sqrt lev
    let M := (8/c+4)*p*Real.exp 1*Real.sqrt (k₀*D)
    let KPic := Nat.ceil (cPic*L₁)
    Bv*H' < 1 ∧ M*((A*H')*((Bv*H')^KPic/(1-Bv*H'))) ≤ 1 := by
  dsimp only
  let H := h+2*γ*(h+τ)
  let r := velCoeff f w*lev*H
  let KPic := Nat.ceil (cPic*L₁)
  let Amp := a*Real.sqrt lev*H
  let M := (8/c+4)*p*Real.exp 1*Real.sqrt (k₀*D)
  have hp0 : 0 ≤ p := by linarith only [hp]
  obtain ⟨hH,htrace⟩ := tapered_step hh hτ hτh hγ hγs hp0 (Real.sqrt_nonneg D) htraceBudget
  obtain ⟨hr0,hrv,hv⟩ := contraction_ratio hp hh hγ hγs hτ hτh hlev hf hw hρ hlevBudget
  have hr : r ≤ 1/2 := hrv.trans hv
  have hcap := grid_margin_sqrt_cap hc hk₀ ((by positivity : 0 ≤ p*H*Real.sqrt D).trans htrace) hρ.one hgrid
  have hm : M*Amp ≤ 6*(8/c+4)*a*Real.sqrt D := log_modulus_amp_le hlevD hc hk₀ ha htrace hcap
  have hm0 : 0 ≤ M*Amp := by unfold M Amp; positivity
  have htail0 : 0 ≤ r^KPic/(1-r) := div_nonneg (pow_nonneg hr0 _) (by linarith only [hr])
  have htail := geometric_tail_le KPic hr0 hr
  have hQ : 0 ≤ picardSlackCoeff c a := by unfold picardSlackCoeff; positivity
  change r < 1 ∧ M*(Amp*(r^KPic/(1-r))) ≤ 1
  refine ⟨hr.trans_lt (by norm_num),?_⟩
  calc _ = (M*Amp)*(r^KPic/(1-r)) := (mul_assoc ..).symm
       _ ≤ (6*(8/c+4)*a*Real.sqrt D)*(2*(1/2:ℝ)^KPic) := by gcongr
       _ = picardSlackCoeff c a*Real.sqrt D*(1/2:ℝ)^KPic := by unfold picardSlackCoeff; ring
       _ ≤ _ := geometric_ceil_le_one hL hD hQ hlog hCP

/-- A positive admissible Picard coefficient, fixed before the cap growth,
level, confidence, dimension and step. The log-scale input is `b*C_sp`. -/
def picardRoundCoeff (c a b Csp : ℝ) : ℝ := 1+b*Csp+2*picardSlackCoeff c a

theorem picardRoundCoeff_pos {c a b Csp : ℝ}
    (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsp : 0 ≤ Csp) : 0 < picardRoundCoeff c a b Csp := by
  unfold picardRoundCoeff picardSlackCoeff
  positivity

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
