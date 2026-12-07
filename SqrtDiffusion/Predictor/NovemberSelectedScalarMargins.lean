import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Scalar margins for the selected Picard level. There is no
probability-law or covariance hypothesis in these algebraic lemmas. -/

noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

/-- The manuscript uses H=h and τ=min(h,1/(pD)). No lower cutoff on h is needed. -/
theorem tapered_step {h γ τ p L ρ : ℝ}
    (hh : 0 ≤ h) (hτ : 0 ≤ τ) (hτh : τ ≤ h) (hγ : 0 ≤ γ)
    (hγs : γ ≤ 1/16) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hlev : p*h*L ≤ (4/5)*ρ) :
    0 ≤ h+2*γ*(h+τ) ∧ p*(h+2*γ*(h+τ))*L ≤ ρ := by
  have ht : h+2*γ*(h+τ) ≤ (5/4)*h := by
    calc h+2*γ*(h+τ) ≤ h+2*(1/16)*(h+h) := by gcongr
         _ = _ := by ring
  refine ⟨by positivity, ?_⟩
  calc p*(h+2*γ*(h+τ))*L ≤ p*((5/4)*h)*L := by gcongr
       _ = (5/4)*(p*h*L) := by ring
       _ ≤ (5/4)*((4/5)*ρ) := by gcongr
       _ = _ := by ring

/-- The actual concatenated exponential smallness quantity, not a bound on
an unrelated envelope. x is exactly ℓ/p; the dimension is absent. -/
theorem small_cap {x a f : ℝ} (hx : 0 ≤ x) (hf : 0 < f)
    (h₁ : x ≤ 1/5120) (h₂ : x ≤ a^2/(11520*f)) :
    let small := (2+2*Real.exp 2)*(2*Real.exp (4*x)-2)
    small ≤ 1/16 ∧ 0 ≤ 4*small ∧ 4*small ≤ 1/4 ∧ 4*small ≤ a^2/(9*f) := by
  dsimp only
  have e₁ := Real.exp_one_lt_three.le
  have e₀ := (Real.exp_pos 1).le
  have e₂ : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    nlinarith [mul_le_mul e₁ e₁ e₀ (by norm_num : (0:ℝ) ≤ 3)]
  have h4 : |4*x| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have h' := le_trans (le_abs_self (Real.exp (4*x)-1)) (Real.abs_exp_sub_one_le h4)
  rw [abs_of_nonneg (by positivity : 0 ≤ 4*x)] at h'
  have ep : 1 ≤ Real.exp (4*x) := Real.one_le_exp (by positivity)
  have hval : (2+2*Real.exp 2)*(2*Real.exp (4*x)-2) ≤ 320*x := by
    calc _ ≤ 20*(16*x) := by
           apply mul_le_mul _ _ (by linarith) (by norm_num)
           · linarith
           · linarith
         _ = _ := by ring
  have hh₂ := (le_div_iff₀ (by positivity : 0<11520*f)).mp h₂
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))
  · apply (le_div_iff₀ (by positivity : 0<9*f)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hval hf.le]

/-- High-amplitude power moment bound for the literal Tail in the source theorem. -/
theorem tail_cap {D p ℓ : ℝ} (hD : 1 ≤ D) (hℓ : 0 ≤ ℓ)
    (hp : 6*(ℓ+1+Real.log (2+D)) ≤ p) :
    Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ)) ≤ (2+D)⁻¹ := by
  have h2D : 0 < 2+D := by linarith
  have hlog : 0 ≤ Real.log (2+D) := Real.log_nonneg (by linarith)
  have hp0 : 0 ≤ p := by linarith
  have hlog43 : Real.log (4/3:ℝ) ≤ 1/3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  have he : 2-p + (Real.log (4/3:ℝ))*p + ℓ ≤ -(Real.log (2+D)) + -(Real.log (2+D)) := by
    nlinarith [mul_le_mul_of_nonneg_right hlog43 hp0]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4/3)]
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  calc _ ≤ Real.exp (-(Real.log (2+D)) + -(Real.log (2+D))) := Real.exp_le_exp.mpr he
       _ = _ := by rw [Real.exp_add, Real.exp_neg, Real.exp_log h2D, sq]

/-- Convert the source tail bound to the uniform cutoff in the complex caps. -/
theorem weighted_tail {w D T : ℝ} (hw : 0 ≤ w) (hD : 1 ≤ D)
    (hT : T ≤ (2+D)⁻¹) : w*D*T ≤ w := by
  have hd : (0:ℝ) < 2+D := by linarith
  have hx : D*(2+D)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hd]; linarith
  calc w*D*T ≤ w*D*(2+D)⁻¹ := by gcongr
       _ = w*(D*(2+D)⁻¹) := by ring
       _ ≤ w*1 := by gcongr
       _ = _ := by ring


/-- Coefficients of the large, but dimension-independent, uniform spatial budgets. -/
def absCoeff (f w : ℝ) : ℝ := 3*f+w
def velCoeff (f w : ℝ) : ℝ := 9*(4*f+w)
def pairCoeff (f w : ℝ) : ℝ := 72*(absCoeff f w+2)
def slopeCoeff (f : ℝ) : ℝ := 4*(f+1)
def lipCoeff (f w : ℝ) : ℝ := 2*(2*pairCoeff f w+3*slopeCoeff f)
def derivCoeff (f w : ℝ) : ℝ := 2*(2*velCoeff f w+3*f)
def jacCoeff (f w : ℝ) : ℝ := 4*(4*f+6*derivCoeff f w)
def meshCoeff (c : ℝ) : ℝ := (12/c+12)*15

/-- Dimension-free parameter order; the small positive constant ρ may be
chosen after all eight fixed numerical and start-cap constants. -/
structure StepSmall (f w c ρ : ℝ) : Prop where
  one : ρ ≤ 1
  mom : 96*ρ ≤ c
  m : slopeCoeff f*ρ ≤ 2
  pair : pairCoeff f w*ρ ≤ 2
  vel : velCoeff f w*ρ ≤ 2
  near : 48*lipCoeff f w*ρ ≤ 1
  jac : 5*jacCoeff f w*ρ ≤ 1
  logdet : 260*ρ^2 ≤ c

/-- The exact twelve numerical hypotheses of Dotty's finite-retention lemma. -/
structure Gates (H p e Eps c A F W k K mesh Bv Labs T j₀ : ℝ) : Prop where
  short : H ≤ 1/4
  moment : 2*p*(e+e^2)*H ≤ c/4
  amp : Real.sqrt (e^2*(F*j₀)) ≤ A
  vel : e^2*((e+j₀)*F+W*T) ≤ Bv
  abs : e*F+W*T ≤ Labs
  derivSmall : Bv*H ≤ 1/2
  pairSmall : (2*2*(2*Labs+2*2*k^2)*e^2)*H ≤ 1/2
  net : ((12/c+12)*p*K*(2*e+e^2))*mesh ≤ 1
  near : (4*p)*(2*e)*( (2*((2*2*(2*Labs+2*2*k^2)*e^2)*
      (1+(2*H)*(4*F+4*k^2))+e*(4*F+4*k^2)))*H) ≤ Eps
  far : 4*e*A ≤ Eps*k/15
  jac : (4*p)*H*(4*F+2*e*(2*(Bv*(1+(2*H)*F)+e*F))) ≤ 1/5
  weight : (4*(4*p)+16*(4*p)^2)*H^2 ≤ c

/-- Actual candidate-level cap for amplitude, including L≤2D at the fine level. -/
theorem amplitude_le_radius {a L D k₀ : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (hlevel : L ≤ 2*D) (hamp : 2*a^2 ≤ k₀) :
    a*Real.sqrt L ≤ Real.sqrt (k₀*D) := by
  have hk₀ : 0 ≤ k₀ := by nlinarith [sq_nonneg a]
  have h1 := mul_le_mul_of_nonneg_left hlevel (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right hamp hD
  have hs : (a*Real.sqrt L)^2 ≤ (Real.sqrt (k₀*D))^2 := by
    rw [mul_pow, Real.sq_sqrt hL, Real.sq_sqrt (by positivity)]
    nlinarith
  exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hs

/-- The manuscript scale pH times L suffices simultaneously for all twelve
scalar gates. T is the actual exponential tail and j₀ four times its independent
smallness quantity; preceding lemmas discharge both hypotheses at the source choices. -/
theorem gates_of_normalized_step
    {p H lev D f w k₀ a ρ c T j₀ : ℝ}
    (hp : 4 ≤ p) (hH : 0 ≤ H) (hlev : 1 ≤ lev) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hk₀ : 0 < k₀)
    (ha : 0 ≤ a) (haf : a ≤ 1/360) (hc : 0 < c)
    (hρ : StepSmall f w c ρ) (hbudget : p*H*lev ≤ ρ)
    (hT : T ≤ (2+D)⁻¹) (hT₀ : 0 ≤ T)
    (hj₀ : 0 ≤ j₀) (hj₁ : j₀ ≤ 1/4) (hjA : j₀ ≤ a^2/(9*f)) :
    Gates H p (Real.exp 1) (1/2) c (a*Real.sqrt lev) (f*lev) (w*D)
      (Real.sqrt lev) (k₀*D) (meshCoeff c*p*(k₀*D))⁻¹
      (velCoeff f w*lev) (absCoeff f w*lev) T j₀ := by
  let e := Real.exp 1
  let k := Real.sqrt lev
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k^2 = lev := Real.sq_sqrt (by linarith)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he3 : e ≤ 3 := Real.exp_one_lt_three.le
  have he9 : e^2 ≤ 9 := by nlinarith [mul_le_mul he3 he3 he (by norm_num : (0:ℝ) ≤ 3)]
  have hp0 : 0 ≤ p := by linarith
  have hf0 : 0 < f := by linarith
  have hl0 : 0 ≤ lev := by linarith
  have hd0 : 0 < D := by linarith
  have hq0 : 0 ≤ p*H*lev := by positivity
  have hr0 : 0 ≤ ρ := hq0.trans hbudget
  have hpH : p*H ≤ ρ := le_trans (by nlinarith [mul_nonneg (mul_nonneg hp0 hH) (sub_nonneg.mpr hlev)]) hbudget
  have h4 : 4*H*lev ≤ ρ := le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg hH hl0)]) hbudget
  have hH4 : 4*H ≤ ρ := le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hp) hH]) hpH
  have hv₀ : 0 ≤ velCoeff f w := by unfold velCoeff; positivity
  have hb₀ : 0 ≤ pairCoeff f w := by unfold pairCoeff absCoeff; positivity
  have hm₀ : 0 ≤ slopeCoeff f := by unfold slopeCoeff; positivity
  have hl₁ : 0 ≤ lipCoeff f w := by unfold lipCoeff; positivity
  have hd₀ : 0 ≤ derivCoeff f w := by unfold derivCoeff; positivity
  have hj₀c : 0 ≤ jacCoeff f w := by unfold jacCoeff; positivity
  have hu : w*D*T ≤ w := weighted_tail hw hD hT
  have hwlev : w ≤ w*lev := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hlev)]
  have hpB (x : ℝ) (hx : 0 ≤ x) (hh : x*ρ ≤ 2) : x*lev*H ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hx]
  let bp := 2*2*(2*(absCoeff f w*lev)+2*2*k^2)*e^2
  let m := 4*(f*lev)+4*k^2
  have hmEq : m = slopeCoeff f*lev := by dsimp [m,slopeCoeff]; rw [hk2]; ring
  have hbp0 : 0 ≤ bp := by dsimp [bp,absCoeff]; positivity
  have hbUb : bp ≤ pairCoeff f w*lev := by
    unfold bp pairCoeff
    rw [hk2]
    calc _ ≤ 2*2*(2*(absCoeff f w*lev)+2*2*lev)*9 := by
           gcongr
           unfold absCoeff
           positivity
         _ = _ := by ring
  have hBvHalf := hpB _ hv₀ hρ.vel
  have hBpHalf : bp*H ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right hbUb hH).trans (hpB _ hb₀ hρ.pair)
  have hMHalf := hpB _ hm₀ hρ.m
  have hAuxM : 1+(2*H)*m ≤ 2 := by rw [hmEq]; linarith only [show 2*H*(slopeCoeff f*lev) ≤ 1 by nlinarith only [hMHalf]]
  have hfM : f ≤ slopeCoeff f := by unfold slopeCoeff; linarith
  have hAuxF : 1+(2*H)*(f*lev) ≤ 2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfM hl0) hH
    nlinarith only [this,hMHalf]
  have hLU : 2*(bp*(1+(2*H)*m)+e*m) ≤ lipCoeff f w*lev := by
    have hM0 : 0 ≤ m := by rw [hmEq]; positivity
    have hM2 : 0 ≤ 1+(2*H)*m := by positivity
    calc _ ≤ 2*((pairCoeff f w*lev)*2+3*(slopeCoeff f*lev)) := by
           apply mul_le_mul_of_nonneg_left _ (by norm_num)
           apply add_le_add
           · exact mul_le_mul hbUb hAuxM hM2 (by positivity)
           · rw [hmEq]; gcongr
         _ = _ := by unfold lipCoeff; ring
  have hDU : 2*((velCoeff f w*lev)*(1+(2*H)*(f*lev))+e*(f*lev)) ≤ derivCoeff f w*lev := by
    calc _ ≤ 2*((velCoeff f w*lev)*2+3*(f*lev)) := by gcongr
         _ = _ := by unfold derivCoeff; ring
  have hjAmp := (le_div_iff₀ (by positivity : 0<9*f)).mp hjA
  have hExpFactor : e+e^2 ≤ 12 := by linarith
  have hExpFactor' : 2*e+e^2 ≤ 15 := by linarith
  have hNetDen : 0 < meshCoeff c*p*(k₀*D) := by unfold meshCoeff; positivity
  change Gates H p e (1/2) c (a*k) (f*lev) (w*D) k (k₀*D) _ _ _ T j₀
  constructor
  · linarith only [hH4,hρ.one]
  · nlinarith only [mul_le_mul_of_nonneg_right hExpFactor (mul_nonneg hp0 hH),hpH,hρ.mom]
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,hk2]
    have hz := mul_le_mul_of_nonneg_right he9 (mul_nonneg (mul_nonneg hf0.le hl0) hj₀)
    nlinarith only [hz,mul_le_mul_of_nonneg_right hjAmp hl0]
  · unfold velCoeff
    have hA : (e+j₀)*(f*lev) ≤ 4*(f*lev) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hB : 0 ≤ (e+j₀)*(f*lev)+w*D*T := by positivity
    have hC : (e+j₀)*(f*lev)+w*D*T ≤ 4*(f*lev)+w*lev := by linarith
    nlinarith only [mul_le_mul he9 hC hB (by norm_num : (0:ℝ) ≤ 9)]
  · unfold absCoeff
    nlinarith only [mul_le_mul_of_nonneg_right he3 (mul_nonneg hf0.le hl0), hu, hwlev]
  · exact hBvHalf
  · exact hBpHalf
  · apply (mul_inv_le_iff₀ hNetDen).mpr
    unfold meshCoeff
    have hh : 0 ≤ (12/c+12)*p*(k₀*D) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hExpFactor' hh]
  · change (4*p)*(2*e)*((2*(bp*(1+(2*H)*m)+e*m))*H) ≤ 1/2
    have hbound := mul_le_mul_of_nonneg_left hLU (mul_nonneg (mul_nonneg hp0 (mul_nonneg (by norm_num : (0:ℝ)≤ 2) he)) hH)
    have hbound' := mul_le_mul_of_nonneg_right he3 (mul_nonneg (mul_nonneg (mul_nonneg hp0 hH) hl0) hl₁)
    have hcost := mul_le_mul_of_nonneg_left hbudget hl₁
    nlinarith only [hbound,hbound',hcost,hρ.near]
  · nlinarith only [mul_le_mul he3 haf ha (by norm_num : (0:ℝ) ≤ 3) |> (mul_le_mul_of_nonneg_right · hk)]
  · have hrate : 0 ≤ (4*p)*H := by positivity
    have h3 : e*(2*((velCoeff f w*lev)*(1+(2*H)*(f*lev))+e*(f*lev))) ≤ 3*(derivCoeff f w*lev) := by
      apply mul_le_mul he3 hDU (by positivity) (by norm_num)
    calc (4*p)*H*(4*(f*lev)+2*e*(2*((velCoeff f w*lev)*(1+(2*H)*(f*lev))+e*(f*lev)))) ≤
          (4*p)*H*(4*(f*lev)+6*(derivCoeff f w*lev)) := by apply mul_le_mul_of_nonneg_left _ hrate; linarith only [h3]
         _ = jacCoeff f w*(p*H*lev) := by unfold jacCoeff; ring
         _ ≤ jacCoeff f w*ρ := by gcongr
         _ ≤ 1/5 := by linarith only [hρ.jac]
  · have hpt : 0 ≤ p*H := by positivity
    have hp4 : 4*p ≤ p^2 := by nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr hp)]
    have hw1 := mul_le_mul_of_nonneg_right hp4 (sq_nonneg H)
    have hw2 := mul_self_le_mul_self hpt hpH
    nlinarith only [hw1,hw2,hρ.logdet]

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
