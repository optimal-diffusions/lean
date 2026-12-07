import SqrtDiffusion.Algorithm.DigestionNativeClippingScalar
import SqrtDiffusion.Algorithm.DigestionLiteralLogGeometry

/-! The actual capped number of E.3 local losses has a polynomial
prefactor, with the final ℂ factor in the exponential instead of the
algorithm's clock. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion

theorem Parameters.visit_cap_le_rawBudget (p : Parameters) (d : ℕ) :
    (p.config d).cap (p.gridCount d) (p.scaleCount d) ≤ p.rawBudget d := by
  unfold Parameters.rawBudget
  calc
    _ = (p.config d).cap (p.gridCount d) (p.scaleCount d)*1 := (Nat.mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem Parameters.native_clipping_visit_envelope (p : Parameters) {d : ℕ}
    (hd : 1 ≤ d) (hds : 1 ≤ p.ds) (hdsd : p.ds ≤ d)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1)
    (hε : 0 < p.epsilon) (hε1 : p.epsilon ≤ 1)
    (hWork : (p.rawBudget d:ℝ) ≤ (Real.sqrt p.ds+p.eta*p.ds)*(p.ell d)^6)
    {localNum A rate : ℝ} (hA : 0 ≤ A) (hN : localNum ≤ A*Real.exp (-(rate*p.ell d))) :
    let c := p.config d
    let L := p.baseLog d
    let C := p.Cstar
    8*(c.cap (p.gridCount d) (p.scaleCount d):ℝ)*localNum ≤
      (16*A)*L^6*C^6*Real.exp ((1-rate*C)*L) := by
  intro c L C
  let m := c.cap (p.gridCount d) (p.scaleCount d)
  let e := p.ell d
  obtain ⟨_,_,hExp,_,_,_,_,_⟩ := p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
  have he : e = C*L := rfl
  have hdim : Real.sqrt p.ds ≤ p.ds := by
    have h1 := Real.one_le_sqrt.mpr hds
    have h₀ := Real.sqrt_nonneg p.ds
    have h := mul_le_mul_of_nonneg_right h1 h₀
    rwa [one_mul,Real.mul_self_sqrt (zero_le_one.trans hds)] at h
  have hD : Real.sqrt p.ds+p.eta*p.ds ≤ 2*Real.exp L := by
    have h := mul_le_mul_of_nonneg_right hη1 (zero_le_one.trans hds)
    nlinarith only [h,hdim,hdsd,hExp]
  have hV : (m:ℝ) ≤ 2*Real.exp L*e^6 := by
    have h : (m:ℝ) ≤ p.rawBudget d := by
      exact_mod_cast p.visit_cap_le_rawBudget d
    exact h.trans (hWork.trans (mul_le_mul_of_nonneg_right hD (by positivity)))
  calc
    _ ≤ 8*(m:ℝ)*(A*Real.exp (-(rate*e))) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ ≤ 8*(2*Real.exp L*e^6)*(A*Real.exp (-(rate*e))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num)) (by positivity)
    _ = 16*A*e^6*(Real.exp L*Real.exp (-(rate*e))) := by ring
    _ = _ := by
      rw [he, ← Real.exp_add, mul_pow]
      have hEq : L+ -(rate*(C*L)) = (1-rate*C)*L := by ring
      rw [hEq]
      ring

/-- Numerical local losses use at most one third of the terminal numerical
reserve, with a confidence multiplier chosen before the sampling data. -/
theorem native_clipping_visit_choose_confidence {A rate : ℝ} (hA : 0 ≤ A) (hrate : 0 < rate) :
    ∃ Cstar : ℝ, 2 ≤ Cstar ∧ ∀ (p : Parameters) {d : ℕ}, Cstar ≤ p.Cstar →
    1 ≤ d → 1 ≤ p.ds → p.ds ≤ d → 0 < p.eta → p.eta ≤ 1 → 0 < p.delta → p.delta ≤ 1 →
    0 < p.epsilon → p.epsilon ≤ 1 →
    (p.rawBudget d:ℝ) ≤ (Real.sqrt p.ds+p.eta*p.ds)*(p.ell d)^6 →
    ∀ {localNum : ℝ}, localNum ≤ A*Real.exp (-(rate*p.ell d)) →
    8*((p.config d).cap (p.gridCount d) (p.scaleCount d):ℝ)*localNum ≤ p.epsilon^2/12 := by
  obtain ⟨Cstar,hCstar,hBound⟩ := terminal_numerical_absorbs (a:=rate) (A:=48*A) (B:=1)
    hrate (by positivity) 6 6
  refine ⟨Cstar,hCstar,?_⟩
  intro p d hC hd hds hdsd hη hη1 hδ hδ1 hε hε1 hWork localNum hNum
  obtain ⟨hL,hAccuracy,_,_,_,_,_,_⟩ := p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
  have hg := p.native_clipping_visit_envelope hd hds hdsd hη hη1 hδ hδ1 hε hε1 hWork hA hNum
  have hn := hBound hC hL hε hAccuracy
  have hNext := mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ 3 by norm_num)
  linarith only [hNext,hn]

end SqrtDiffusion.Algorithm.Digestion
