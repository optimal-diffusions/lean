import SqrtDiffusion.Predictor.NovemberSelectedSchedule

/-! Uniform control of the exponents and actual grid in the November retained-set mass bound. -/
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

/-- Keep the scale in the Jacobian bound instead of only using the final 1/5. -/
theorem jacobian_le_budget {p H lev f w ρ c : ℝ}
    (hp : 4 ≤ p) (hH : 0 ≤ H) (hlev : 1 ≤ lev) (hf : 1 ≤ f) (hw : 0 ≤ w)
    (hρ : StepSmall f w c ρ) (hbudget : p*H*lev ≤ ρ) :
    let e := Real.exp 1
    let F := f*lev
    let D' := 2*((velCoeff f w*lev)*(1+(2*H)*F)+e*F)
    let J := (4*p)*H*(4*F+2*e*D')
    0 ≤ J ∧ J ≤ jacCoeff f w*ρ := by
  dsimp only
  let e := Real.exp 1
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he3 : e ≤ 3 := Real.exp_one_lt_three.le
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hf0 : 0 ≤ f := by linarith only [hf]
  have hl0 : 0 ≤ lev := by linarith only [hlev]
  have hv : 0 ≤ velCoeff f w := by unfold velCoeff; positivity
  have hm : 0 ≤ slopeCoeff f := by unfold slopeCoeff; positivity
  have hd : 0 ≤ derivCoeff f w := by unfold derivCoeff; positivity
  have hj : 0 ≤ jacCoeff f w := by unfold jacCoeff; positivity
  have hb : 4*H*lev ≤ ρ := le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hH hl0)]) hbudget
  have hfM : f ≤ slopeCoeff f := by unfold slopeCoeff; linarith only [hf0]
  have hHF : 1+(2*H)*(f*lev) ≤ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hb hm,
      mul_le_mul_of_nonneg_right hfM (mul_nonneg hH hl0),hρ.m]
  have hDU : 2*((velCoeff f w*lev)*(1+(2*H)*(f*lev))+e*(f*lev)) ≤ derivCoeff f w*lev := by
    calc _ ≤ 2*((velCoeff f w*lev)*2+3*(f*lev)) := by gcongr
         _ = _ := by unfold derivCoeff; ring
  refine ⟨by positivity, ?_⟩
  have h3 := mul_le_mul he3 hDU (by positivity) (by norm_num)
  calc (4*p)*H*(4*(f*lev)+2*e*(2*((velCoeff f w*lev)*(1+(2*H)*(f*lev))+e*(f*lev)))) ≤
        (4*p)*H*(4*(f*lev)+6*(derivCoeff f w*lev)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith only [h3]
       _ = jacCoeff f w*(p*H*lev) := by unfold jacCoeff; ring
       _ ≤ jacCoeff f w*ρ := by gcongr

/-- Uniform upper bound on the full exponent B of the source-retention theorem.
The normalized budget in √D is essential for the trace and log-weight pieces. -/
theorem mass_exponent_le {p H lev D f w k₀ a ρ c : ℝ}
    (hp : 4 ≤ p) (hH : 0 ≤ H) (hlev : 1 ≤ lev) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hk : 0 ≤ k₀) (hc : 0 < c)
    (hρ : StepSmall f w c ρ) (hbudget : p*H*lev ≤ ρ) (htrace : p*H*Real.sqrt D ≤ ρ) :
    let e := Real.exp 1
    let scale := 4*p
    let K := k₀*D
    let A := a*Real.sqrt lev
    let F := f*lev
    let D' := 2*((velCoeff f w*lev)*(1+(2*H)*F)+e*F)
    let J := scale*H*(4*F+2*e*D')
    let W' := (4*scale+16*scale^2)*H^2
    4*scale*H^2*K+scale^2*(2*e*(A*H))^2+6*J^2+W'*K/c ≤
      ρ^2*(4*k₀+576*a^2+6*(jacCoeff f w)^2+260*k₀/c) := by
  dsimp only
  let e := Real.exp 1
  let J := (4*p)*H*(4*(f*lev)+2*e*(2*((velCoeff f w*lev)*(1+(2*H)*(f*lev))+e*(f*lev))))
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he3 : e ≤ 3 := Real.exp_one_lt_three.le
  have he9 : e^2 ≤ 9 := by nlinarith only [mul_le_mul he3 he3 he0 (by norm_num : (0:ℝ) ≤ 3)]
  have hl : 0 ≤ lev := by linarith only [hlev]
  have hd : 0 ≤ D := by linarith only [hD]
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hq : 0 ≤ p*H := by positivity
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hq hl) hbudget
  have hsD := (sq_le_sq₀ (mul_nonneg hq (Real.sqrt_nonneg D)) hρ0).mpr htrace
  rw [mul_pow,Real.sq_sqrt hd] at hsD
  have hsL := (sq_le_sq₀ (mul_nonneg hq hl) hρ0).mpr hbudget
  rw [mul_pow] at hsL
  have hqL : (p*H)^2*lev ≤ ρ^2 := le_trans (by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (p*H)); nlinarith only [mul_nonneg hl (sub_nonneg.mpr hlev)]) hsL
  have h4p : 4*p ≤ p^2 := by nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp)]
  have ht₁ : 4*(4*p)*H^2*(k₀*D) ≤ 4*k₀*ρ^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h4p (mul_nonneg (sq_nonneg H) (mul_nonneg hk hd)),
      mul_le_mul_of_nonneg_left hsD hk]
  have ht₂ : (4*p)^2*(2*e*((a*Real.sqrt lev)*H))^2 ≤ 576*a^2*ρ^2 := by
    calc _ = 64*(e^2)*(a^2*((p*H)^2*(Real.sqrt lev)^2)) := by ring
         _ = 64*(e^2)*(a^2*((p*H)^2*lev)) := by rw [Real.sq_sqrt hl]
         _ ≤ 64*9*(a^2*ρ^2) := by gcongr
         _ = _ := by ring
  obtain ⟨hJ0,hJ⟩ : 0 ≤ J ∧ J ≤ jacCoeff f w*ρ := jacobian_le_budget hp hH hlev hf hw hρ hbudget
  have ht₃ := (sq_le_sq₀ hJ0 (hJ0.trans hJ)).mpr hJ
  have hW : (4*(4*p)+16*(4*p)^2)*H^2 ≤ 260*(p*H)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h4p (sq_nonneg H)]
  have ht₄ : ((4*(4*p)+16*(4*p)^2)*H^2)*(k₀*D)/c ≤ (260*k₀/c)*ρ^2 := by
    apply (div_le_iff₀ hc).mpr
    calc _ ≤ 260*(p*H)^2*(k₀*D) := mul_le_mul_of_nonneg_right hW (mul_nonneg hk hd)
         _ = 260*k₀*((p*H)^2*D) := by ring
         _ ≤ 260*k₀*ρ^2 := by gcongr
         _ = (260*k₀/c)*ρ^2*c := by field_simp
  change 4*(4*p)*H^2*(k₀*D)+(4*p)^2*(2*e*((a*Real.sqrt lev)*H))^2+6*J^2+
    ((4*(4*p)+16*(4*p)^2)*H^2)*(k₀*D)/c ≤ _
  nlinarith only [ht₁,ht₂,ht₃,ht₄]

/-- Bound the other (short-time/chaining) exponent in the source maximum. -/
theorem short_time_exponent_le {p γ τ D c k₀ : ℝ} (hp : 0 < p)
    (hD : 0 < D) (hc : 0 < c) (hk : 0 ≤ k₀) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1/16)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1/(p*D)) :
    ((12/c+12)*p*(k₀*D)*(2*Real.exp 1+(Real.exp 1)^2))*((1+4*γ)*τ) ≤ (5/4)*meshCoeff c*k₀ := by
  have he0 := (Real.exp_pos 1).le
  have he3 := Real.exp_one_lt_three.le
  have he9 : (Real.exp 1)^2 ≤ 9 := by nlinarith only [mul_le_mul he3 he3 he0 (by norm_num : (0:ℝ) ≤ 3)]
  have he : 2*Real.exp 1+(Real.exp 1)^2 ≤ 15 := by linarith only [he3,he9]
  have hmul : 1+4*γ ≤ 5/4 := by linarith only [hγ]
  have hpD := (le_div_iff₀ (mul_pos hp hD)).mp hτ
  have hM : (12/c+12)*p*(k₀*D)*(2*Real.exp 1+(Real.exp 1)^2) ≤ meshCoeff c*p*(k₀*D) := by
    calc _ ≤ (12/c+12)*p*(k₀*D)*15 := by gcongr
         _ = _ := by unfold meshCoeff; ring
  have hm : 0 ≤ meshCoeff c := by unfold meshCoeff; positivity
  calc _ ≤ (meshCoeff c*p*(k₀*D))*((5/4)*τ) := by gcongr
       _ = (5/4)*meshCoeff c*k₀*(τ*(p*D)) := by ring
       _ ≤ (5/4)*meshCoeff c*k₀*1 := by gcongr
       _ = _ := by ring

/-- Count the actual ceiling grid (including both endpoints). This bound is
linear in D *after squaring*, as needed in the source theorem. -/
theorem grid_sq_le {H p D c k₀ ρ : ℝ}
    (hH : 0 ≤ H) (hp : 0 < p) (hD : 1 ≤ D) (hc : 0 < c)
    (hk : 0 < k₀) (htrace : p*H*Real.sqrt D ≤ ρ) :
    let mesh := (meshCoeff c*p*(k₀*D))⁻¹
    let Jnet := Nat.ceil (4*H/mesh)+1
    (Jnet:ℝ)^2 ≤ (2+4*meshCoeff c*k₀*ρ)^2*D := by
  dsimp only
  have hd0 : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hm : 0 < meshCoeff c := by unfold meshCoeff; positivity
  have h1s : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD
  have h0s := Real.sqrt_nonneg D
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) htrace
  let x := 4*H/(meshCoeff c*p*(k₀*D))⁻¹
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ (4*meshCoeff c*k₀*ρ)*Real.sqrt D := by
    calc x = (4*meshCoeff c*k₀)*(p*H)*D := by unfold x; rw [div_inv_eq_mul]; ring
         _ = (4*meshCoeff c*k₀)*(p*H)*(Real.sqrt D)^2 := by rw [Real.sq_sqrt hd0.le]
         _ = (4*meshCoeff c*k₀)*(p*H*Real.sqrt D)*Real.sqrt D := by ring
         _ ≤ _ := by gcongr
  have hj : ((Nat.ceil x+1:ℕ):ℝ) ≤ (2+4*meshCoeff c*k₀*ρ)*Real.sqrt D := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hx,hx1,h1s]
  calc ((Nat.ceil x+1:ℕ):ℝ)^2 ≤ ((2+4*meshCoeff c*k₀*ρ)*Real.sqrt D)^2 :=
         (sq_le_sq₀ (by positivity) (by positivity)).mpr hj
       _ = _ := by rw [mul_pow,Real.sq_sqrt hd0.le]

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
