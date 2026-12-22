import DiffusionLower.CurrentManuscript.OccupationLiteralRate

/-! The literal cap-3q Markov step keeps the boundary event and yields exp(-2q). -/
noncomputable section
open MeasureTheory Real Set
namespace DiffusionLower.CurrentManuscript

theorem occupation_tail_cap_three {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → ℝ) (mS : Measurable S)
    {q rate : ℝ} (hq : 2≤q) (hr : 0<rate)
    (hm : (∫ω,exp (min (rate*S ω) (3*q)) ∂P)≤2*exp (q/2)) :
    P.real {ω | 3*q/rate≤S ω}≤exp (-2*q) := by
  let W := fun ω => exp (min (rate*S ω) (3*q))
  have mW : Measurable W := ((measurable_const.mul mS).min measurable_const).exp
  have iW : Integrable W P := (integrable_const (exp (3*q))).mono' mW.aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (exp_pos _).le).le.trans
      (exp_le_exp.2 (min_le_right _ _)))
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=W)
    (ae_of_all _ fun _ => (exp_pos _).le) iW (exp (3*q))
  have hIncl : {ω | 3*q/rate≤S ω}⊆{ω | exp (3*q)≤W ω} := by
    intro ω hω
    apply exp_le_exp.2
    exact le_min (by have hh := (div_le_iff₀ hr).1 hω; nlinarith only [hh]) le_rfl
  have hMass := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=P) hIncl) (exp_pos (3*q)).le).trans
    (hMarkov.trans hm)
  have hTwo : 2≤exp (q/2) := by linarith [Real.add_one_le_exp (q/2)]
  apply le_of_mul_le_mul_left (a:=exp (3*q)) _ (exp_pos _)
  apply hMass.trans
  calc
    _ ≤ exp (q/2)*exp (q/2) := mul_le_mul_of_nonneg_right hTwo (exp_pos _).le
    _ = exp (3*q)*exp (-2*q) := by rw [←exp_add,←exp_add]; congr 1; ring

theorem occupation_literal_threshold {T d q C₁ c : ℝ} (hT : 0≤T) (hd : 0≤d)
    (hq : 0<q) (hC : 1≤C₁) (hc : 0<c) :
    3*q/occupationLiteralRate T q (C₁*(d+q)) c≤
      (3*sqrt C₁/c)*(sqrt (T*(q+T)*(d+q))+q) := by
  have hC0 : 0≤C₁ := by linarith
  let X := T*(q+T)*(C₁*(d+q))
  have hX : 0≤X := by dsimp [X]; positivity
  have hR : 0<sqrt (X+q^2) := sqrt_pos.2 (by positivity)
  have hEq : 3*q/occupationLiteralRate T q (C₁*(d+q)) c=3/c*sqrt (X+q^2) := by
    dsimp [occupationLiteralRate,X]
    field_simp
  rw [hEq]
  have hSplit : sqrt (X+q^2)≤sqrt X+q := by
    apply sqrt_le_iff.2 ⟨by positivity,?_⟩
    nlinarith only [sq_sqrt hX,mul_nonneg (sqrt_nonneg X) hq.le]
  have hFactor : sqrt X=sqrt C₁*sqrt (T*(q+T)*(d+q)) := by
    dsimp [X]
    rw [show T*(q+T)*(C₁*(d+q))=C₁*(T*(q+T)*(d+q)) by ring,sqrt_mul hC0]
  have hOne : 1≤sqrt C₁ := one_le_sqrt.2 hC
  have hh := mul_le_mul_of_nonneg_right hOne hq.le
  have hRoot : sqrt (X+q^2)≤sqrt C₁*(sqrt (T*(q+T)*(d+q))+q) := by
    rw [hFactor] at hSplit
    nlinarith only [hSplit,hh]
  exact (mul_le_mul_of_nonneg_left hRoot (by positivity : 0≤3/c)).trans_eq (by ring)

theorem occupation_literal_tail_from_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → ℝ) (mS : Measurable S)
    {T d q C₁ c : ℝ} (hT : 0<T) (hd : 0≤d) (hq : 2≤q) (hC : 1≤C₁) (hc : 0<c)
    (hm : (∫ω,exp (min (occupationLiteralRate T q (C₁*(d+q)) c*S ω) (3*q)) ∂P)≤2*exp (q/2)) :
    P.real {ω | (3*sqrt C₁/c)*(sqrt (T*(q+T)*(d+q))+q)≤S ω}≤exp (-2*q) := by
  have hq0 : 0<q := by linarith
  have hr : 0<occupationLiteralRate T q (C₁*(d+q)) c := by
    dsimp [occupationLiteralRate]
    positivity
  have hTail := occupation_tail_cap_three P S mS hq hr hm
  apply (measureReal_mono (μ:=P) ?_).trans hTail
  intro ω hω
  exact (occupation_literal_threshold hT.le hd hq0 hC hc).trans hω

end DiffusionLower.CurrentManuscript
