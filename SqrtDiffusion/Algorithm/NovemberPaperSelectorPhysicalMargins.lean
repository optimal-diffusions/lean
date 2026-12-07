import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Trial precision of the actual adaptive selector. Only scalar reserves
remain, not a separate estimate for each site of the realized grid. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem paper_selector_physical_margins
    {H L₁ D η cs ch k floor rate CBank L T U c : ℝ}
    (hH : 0 < H) (hL₁ : 1 ≤ L₁) (hD : 1 ≤ D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hcs : 0 < cs) (hch : 0 < ch) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hUnit : cs*ch ≤ 1)
    (hLower : ch/(2*L₁*D) ≤ H) (hUpper : H ≤ ch/L₁)
    (hDim : L₁*η*H*D ≤ ch)
    (hPrec : (cs*ch)*(k/L₁) ≤ T) (hBank : (cs*ch)*(k/L₁) ≤ U)
    (hFloor : Real.exp (-floor*k) ≤ cs*η*ch/(2*L₁*D))
    (hAmp : Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ 1/96)
    (hShift : L*(cs*(ch/(4*L₁)))^2 ≤ 576*c) :
    let σa := cs*η
    let σh := ch/(4*L₁)
    let u := σa*H
    let TOL := σh/(8*H)
    let r := Real.sqrt u*(TOL/3)
    u ≤ 1 ∧ Real.exp (-floor*k) ≤ u ∧ u*k*D ≤ T ∧ u*k*D ≤ U ∧
    r^2 ≤ D ∧ Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ TOL/3 ∧ u*r^2*L ≤ c := by
  dsimp only
  let A := cs*η
  let S := ch/(4*L₁)
  let u := A*H
  let tol := S/(8*H)
  let r := Real.sqrt u*(tol/3)
  change u ≤ 1 ∧ Real.exp (-floor*k) ≤ u ∧ u*k*D ≤ T ∧ u*k*D ≤ U ∧
    r^2 ≤ D ∧ Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ tol/3 ∧ u*r^2*L ≤ c
  have hL₁p : 0 < L₁ := by linarith only [hL₁]
  have hDp : 0 < D := by linarith only [hD]
  have hA : 0 < A := mul_pos hcs hη
  have hS : 0 < S := by dsimp [S]; positivity
  have hu : 0 < u := mul_pos hA hH
  have hAD : u*k*D ≤ (cs*ch)*(k/L₁) := by
    calc
      _ = (cs*(k/L₁))*(L₁*η*H*D) := by
        dsimp [u,A]; field_simp
      _ ≤ (cs*(k/L₁))*ch := mul_le_mul_of_nonneg_left hDim (by positivity)
      _ = _ := by ring
  have hAupper : A ≤ cs := by
    dsimp [A]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hη1 hcs.le
  have hHupper : H ≤ ch := hUpper.trans (div_le_self hch.le hL₁)
  have hU : u ≤ 1 :=
    (mul_le_mul hAupper hHupper hH.le hcs.le).trans hUnit
  have hF : Real.exp (-floor*k) ≤ u := hFloor.trans (by
    have H := mul_le_mul_of_nonneg_left hLower hA.le
    simpa only [A,u,mul_div_assoc] using H)
  have hTol : (1:ℝ)/32 ≤ tol := by
    have hh := (le_div_iff₀ hL₁p).1 hUpper
    have hX : H/4 ≤ S := by
      apply (le_div_iff₀ (by positivity : 0 < 4*L₁)).2
      nlinarith only [hh]
    apply (le_div_iff₀ (by positivity : 0 < 8*H)).2
    linarith only [hX]
  have hr : r^2 = A*S^2/(576*H) := by
    dsimp [r,tol,u]
    rw [mul_pow,Real.sq_sqrt hu.le]
    field_simp
    ring
  have hmul : ch ≤ 2*L₁*D*H := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*L₁*D)).1 hLower
    simpa only [mul_comm H] using h
  have hRad : r^2 ≤ D := by
    rw [hr]
    apply (div_le_iff₀ (by positivity : 0 < 576*H)).2
    have hSch : S = ch/(4*L₁) := rfl
    have hb : A*S^2 ≤ cs*S^2 := mul_le_mul_of_nonneg_right hAupper (sq_nonneg S)
    have hSL : 4*L₁*S = ch := by rw [hSch]; field_simp
    have hSL₁ : 4*S ≤ ch := by
      have h := mul_le_mul_of_nonneg_right hL₁ hS.le
      nlinarith only [h,hSL]
    have hCS : cs*S ≤ 1/4 := by
      have h := mul_le_mul_of_nonneg_left hSL₁ hcs.le
      nlinarith only [h,hUnit]
    have hSD : S ≤ D*H/2 := by
      dsimp [S]
      apply (div_le_iff₀ (show 0 < 4*L₁ by positivity)).2
      nlinarith only [hmul]
    calc
      _ ≤ cs*S^2 := hb
      _ = (cs*S)*S := by ring
      _ ≤ (1/4)*S := mul_le_mul_of_nonneg_right hCS hS.le
      _ ≤ D*(576*H) := by nlinarith only [hSD,mul_pos hDp hH]
  have hShift' : u*r^2*L ≤ c := by
    rw [hr]
    have H : A^2*S^2 ≤ cs^2*S^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hAupper 2) (sq_nonneg S)
    have h : L*(A^2*S^2) ≤ 576*c := by
      calc
        _ ≤ L*(cs^2*S^2) := mul_le_mul_of_nonneg_left H hL
        _ = L*(cs*S)^2 := by ring
        _ ≤ _ := hShift
    calc
      _ = (L*(A^2*S^2))/576 := by dsimp [u]; field_simp
      _ ≤ c := (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm c] using h)
  exact ⟨hU,hF,hAD.trans hPrec,hAD.trans hBank,hRad,hAmp.trans (by linarith only [hTol]),hShift'⟩

theorem paper_selector_inverse_scale {η cs ch L₁ : ℝ}
    (hη : 0 < η) (hcs : 0 < cs) (hch : 0 < ch) (hL₁ : 0 < L₁) :
    576/((cs*η)*(ch/(4*L₁))^2) = 9216*L₁^2/(cs*ch^2*η) := by
  field_simp
  ring

end SqrtDiffusion.NovemberGridPadding.SinglePath
