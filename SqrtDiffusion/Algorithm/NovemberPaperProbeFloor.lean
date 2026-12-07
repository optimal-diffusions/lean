import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomially small calibrated step is compatible with the
probe's exponential precision floor at the very same confidence. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem paper_selector_precision_floor_of_inverse_step
    {f cs A C L : ℝ} (hf : 0 < f) (hcs : 0 < cs) (hA : 0 < A)
    (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hR : 2*(max 0 (Real.log (4*A/cs))+3)/f ≤ C)
    (hS : (16/f)^2 ≤ C) :
    Real.exp (-(f*C*L)) ≤ cs*Real.exp (-L)/(4*A*C^4*L^2) := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let K := max 0 (Real.log (4*A/cs))
  have hK : 0 ≤ K := le_max_left _ _
  have hK' : Real.log (4*A/cs) ≤ K := le_max_right _ _
  have hR' := (div_le_iff₀ hf).mp hR
  have hS' : 16/f ≤ Real.sqrt C := (Real.le_sqrt (by positivity) hCp.le).mpr hS
  have hS'' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hf).mp hS')
    (Real.sqrt_nonneg C)
  have hS''' : 16*Real.sqrt C ≤ C*f := calc
    _ ≤ Real.sqrt C * f * Real.sqrt C := hS''
    _ = (Real.sqrt C)^2*f := by ring
    _ = _ := by rw [Real.sq_sqrt hCp.le]
  have hlogC : Real.log C ≤ 2*Real.sqrt C := by
    have h := Real.log_le_rpow_div hCp.le (show (0:ℝ)<1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith only [h]
  have hlogL : Real.log L ≤ L := by
    linarith only [Real.log_le_sub_one_of_pos hLp]
  have hHalf : 4*Real.log C ≤ f*C/2 := by nlinarith only [hlogC,hS''']
  have hHalfL : 4*Real.log C ≤ f*C*L/2 := by
    have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ f*C/2 by positivity)
    linarith only [hHalf,h]
  have hRest : K+L+2*Real.log L ≤ f*C*L/2 := by
    have hKL := mul_le_mul_of_nonneg_left hL hK
    have hR'' := mul_le_mul_of_nonneg_right hR' hLp.le
    linarith only [hKL,hR'',hlogL]
  have hExp : -(f*C*L) ≤
      -(Real.log (4*A/cs)+L+4*Real.log C+2*Real.log L) := by
    linarith only [hHalfL,hRest,hK']
  calc
    _ ≤ Real.exp (-(Real.log (4*A/cs)+L+4*Real.log C+2*Real.log L)) :=
      Real.exp_le_exp.mpr hExp
    _ = _ := by
      rw [neg_add, neg_add, neg_add]
      have h4 := Real.exp_nat_mul (Real.log C) 4
      have h2 := Real.exp_nat_mul (Real.log L) 2
      simp only [Nat.cast_ofNat, Real.exp_log hCp] at h4
      simp only [Nat.cast_ofNat, Real.exp_log hLp] at h2
      simp only [Real.exp_add, Real.exp_neg, Real.exp_log
        (show 0 < 4*A/cs by positivity), h4, h2]
      field_simp

theorem paper_selector_precision_floor_for_probe
    {f cs A C L η D ch u : ℝ}
    (hf : 0 < f) (hcs : 0 < cs) (hA : 0 < A)
    (hC : 1 ≤ C) (hL : 1 ≤ L) (hη : 0 < η) (hD : 0 < D) (hch : 0 < ch)
    (hR : 2*(max 0 (Real.log (4*A/cs))+3)/f ≤ C)
    (hS : (16/f)^2 ≤ C)
    (hInv : 1/ch ≤ A*C^3) (hDimension : D/η ≤ 2*L*Real.exp L)
    (hu : cs*η*ch/(2*C*L*D) ≤ u) :
    Real.exp (-(f*C*L)) ≤ u := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hDim := (div_le_iff₀ hη).mp hDimension
  have hStep : 1 ≤ A*C^3*ch := (div_le_iff₀ hch).mp hInv
  have hDom : 2*C*L*D ≤ 4*A*C^4*L^2*Real.exp L*η*ch := by
    calc
      _ ≤ (2*C*L)*(2*L*Real.exp L*η) :=
        mul_le_mul_of_nonneg_left hDim (by positivity)
      _ = (4*C*L^2*Real.exp L*η)*1 := by ring
      _ ≤ (4*C*L^2*Real.exp L*η)*(A*C^3*ch) :=
        mul_le_mul_of_nonneg_left hStep (by positivity)
      _ = _ := by ring
  refine (paper_selector_precision_floor_of_inverse_step hf hcs hA hC hL hR hS).trans ?_
  refine le_trans ?_ hu
  rw [Real.exp_neg]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hDom (mul_nonneg hcs.le (inv_nonneg.mpr (Real.exp_nonneg L)))
  convert h using 1
  field_simp

/-- The logarithm used by the manuscript controls the dimension divided by
the diffusion coefficient, even when those parameters vary independently. -/
theorem paper_dimension_over_diffusion
    {d dstar η r ξ L : ℝ} (hd : 1 ≤ d) (hstar : dstar ≤ d) (hL : 1 ≤ L)
    (hη : 0 < η) (hr : 0 < r) (hr1 : r ≤ 1) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hLog : L = Real.log (d/(η*r*ξ))) :
    (dstar+L)/η ≤ 2*L*Real.exp L := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hDen : 0 < η*r*ξ := by positivity
  have hDenLe : η*r*ξ ≤ η := by
    calc
      _ ≤ η*r*1 := mul_le_mul_of_nonneg_left hξ1 (by positivity)
      _ = η*r := mul_one _
      _ ≤ η*1 := mul_le_mul_of_nonneg_left hr1 hη.le
      _ = _ := mul_one _
  have hE : d/η ≤ Real.exp L := by
    rw [hLog,Real.exp_log (div_pos hd0 hDen)]
    exact div_le_div_of_nonneg_left hd0.le hDen hDenLe
  have hI : 1/η ≤ Real.exp L :=
    (div_le_div_of_nonneg_right hd hη.le).trans hE
  have hS : dstar/η ≤ Real.exp L :=
    (div_le_div_of_nonneg_right hstar hη.le).trans hE
  calc
    _ = dstar/η+L*(1/η) := by ring
    _ ≤ Real.exp L+L*Real.exp L :=
      add_le_add hS (mul_le_mul_of_nonneg_left hI hL0)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hL (Real.exp_pos L).le]

/-- Direct supplier of the floor hypothesis in the physical selector lemma
when `L₁ = k = C*L₀` and `r = sqrt δ`. -/
theorem paper_selector_precision_floor_at_paper_dimension
    {f cs A C L η d dstar r ξ ch : ℝ}
    (hf : 0 < f) (hcs : 0 < cs) (hA : 0 < A)
    (hC : 1 ≤ C) (hL : 1 ≤ L) (hη : 0 < η) (hD : 0 < dstar+L) (hch : 0 < ch)
    (hd : 1 ≤ d) (hstar : dstar ≤ d) (hr : 0 < r) (hr1 : r ≤ 1)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hLog : L = Real.log (d/(η*r*ξ)))
    (hR : 2*(max 0 (Real.log (4*A/cs))+3)/f ≤ C) (hS : (16/f)^2 ≤ C)
    (hInv : 1/ch ≤ A*C^3) :
    Real.exp (-f*(C*L)) ≤ cs*η*ch/(2*(C*L)*(dstar+L)) := by
  have H := paper_selector_precision_floor_for_probe hf hcs hA hC hL hη hD hch hR hS hInv
    (paper_dimension_over_diffusion hd hstar hL hη hr hr1 hξ hξ1 hLog) le_rfl
  convert H using 1 <;> ring_nf

/-- A further fixed quadratic reserve maintains a uniform inverse-cube
envelope. This can be used to enforce independent corrector or cap reserves. -/
theorem paper_shrink_step_inverse_cube {s b A C : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hC : 1 ≤ C) (hInv : 1/s ≤ A*C^3) :
    let q := min s (b/C^2)
    0 < q ∧ q ≤ s ∧ q ≤ b/C^2 ∧ 1/q ≤ max A (1/b)*C^3 := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hbC : 0 < b/C^2 := by positivity
  have hPow : C^2 ≤ C^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hC (sq_nonneg C)]
  refine ⟨lt_min hs hbC, min_le_left _ _, min_le_right _ _, ?_⟩
  by_cases h : s ≤ b/C^2
  · rw [min_eq_left h]
    exact hInv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [min_eq_right (le_of_not_ge h), one_div_div]
    calc
      _ ≤ C^3/b := div_le_div_of_nonneg_right hPow hb.le
      _ = (1/b)*C^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SqrtDiffusion.NovemberGridPadding.SinglePath
