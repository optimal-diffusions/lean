import SqrtDiffusion.Predictor.NovemberSelectedMassRate

/-! Choose the fixed moment coefficient and step constant once; express the
proof inputs in the notation of the manuscript's optimized-parameter-check. -/
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

/-- A single C_amp works simultaneously for all ℓ≥1 and log(2+D)≤bℓ.
In particular this coefficient does not depend on the dimension. -/
theorem exists_moment_coefficient {a f b : ℝ} (ha : 0 < a) (hf : 0 < f) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ℓ D : ℝ}, 1 ≤ ℓ → Real.log (2+D) ≤ b*ℓ →
      let p := C*ℓ
      4 ≤ p ∧ 6*(ℓ+1+Real.log (2+D)) ≤ p ∧ ℓ/p ≤ 1/5120 ∧ ℓ/p ≤ a^2/(11520*f) := by
  let C := 5120 + 11520*f/a^2 + 6*(b+2) + 4
  have ha2 : 0 < a^2 := by positivity
  have hr : (0:ℝ) ≤ 11520*f/a^2 := by positivity
  have hC4 : 4 ≤ C := by dsimp [C]; linarith only [hr,hb]
  have hC5 : 5120 ≤ C := by dsimp [C]; linarith only [hr,hb]
  have hCr : 11520*f/a^2 ≤ C := by dsimp [C]; linarith only [hb]
  have hCl : 6*(b+2) ≤ C := by dsimp [C]; linarith only [hr]
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hC4
  refine ⟨C,hC0,?_⟩
  intro ℓ D hℓ hlog
  dsimp only
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  have hp0 := mul_pos hC0 hℓ0
  have hx : ℓ/(C*ℓ)=1/C := by field_simp
  have h1 := mul_le_mul_of_nonneg_right hC4 hℓ0.le
  have h2 := mul_le_mul_of_nonneg_right hCl hℓ0.le
  rw [hx]
  refine ⟨by linarith only [h1,hℓ], by nlinarith only [h2,hlog,hℓ], ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) hC5
  · apply (div_le_div_iff₀ hC0 (by positivity : 0 < 11520*f)).mpr
    nlinarith only [(div_le_iff₀ ha2).mp hCr]

/-- Translate the two exact scale checks of the November appendix into both
raw budgets; τ=min(h,1/(pD)) automatically supplies its three input margins. -/
theorem paper_schedules {h lev D L₁ Csp Camp ch ρ : ℝ}
    (hh : 0 < h) (hD : 0 < D) (hL : 0 < L₁) (hsp : 0 < Csp) (hamp : 0 < Camp)
    (hstep : Camp*Csp*ch ≤ (4/5)*ρ)
    (hl : L₁*h*lev = ch) (hd : L₁*h*Real.sqrt D ≤ ch) :
    let p := Camp*(Csp*L₁)
    let τ := min h (1/(p*D))
    p*h*lev ≤ (4/5)*ρ ∧ p*h*Real.sqrt D ≤ (4/5)*ρ ∧ 0 < τ ∧ τ ≤ h ∧ τ ≤ 1/(p*D) := by
  dsimp only
  have hprod := (mul_pos hamp hsp).le
  constructor
  · have := mul_le_mul_of_nonneg_left hl.le hprod
    nlinarith only [this,hstep]
  constructor
  · have := mul_le_mul_of_nonneg_left hd hprod
    nlinarith only [this,hstep]
  exact ⟨lt_min hh (by positivity), min_le_left _ _, min_le_right _ _⟩

/-- A concrete strictly positive upper budget for the manuscript's final c_h. -/
theorem exists_paper_stepsize {Camp Csp ρ : ℝ} (hamp : 0 < Camp) (hsp : 0 < Csp) (hρ : 0 < ρ) :
    ∃ ch : ℝ, 0 < ch ∧ Camp*Csp*ch ≤ (4/5)*ρ := by
  refine ⟨((4/5)*ρ)/(Camp*Csp), by positivity, ?_⟩
  apply le_of_eq
  field_simp

/-- Precise log-prefactor criterion for absorbing the scalar nominal rate.
No claim that a merely polynomial cap coefficient gives a logarithmic
prefactor: one must verify the displayed log bound or budget it in ℓ. -/
theorem absorb_nominal {x ℓ s : ℝ} (hx : 0 < x) (h : Real.log x+3+s ≤ ℓ) :
    x * Real.exp (3-ℓ) ≤ Real.exp (-s) := by
  calc x * Real.exp (3-ℓ) = Real.exp (Real.log x + (3-ℓ)) := by rw [Real.exp_add,Real.exp_log hx]
       _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith only [h])

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
