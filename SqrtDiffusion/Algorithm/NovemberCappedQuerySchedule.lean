module

public import SqrtDiffusion.Algorithm.NovemberCappedQueryScale
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp

/-! Literal November query-budget ceilings and constant choices. This file
takes the rounded coarse-grid inequalities as inputs; a separate small scalar
rounding lemma can supply them without importing the sampler. -/

@[expose] public noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

def paperQueryLog (ambient η δ ξ : ℝ) : ℝ :=
  Real.log (ambient / (η * Real.sqrt δ * ξ))

def paperQueryHorizon (ambient δ ξ : ℝ) : ℝ :=
  Real.log (ambient / (δ * ξ^2)) / 2

/-- Actual base log; sufficient lower bound `1`, ambient exponential control,
and the two bounds on the log used by the predictor. -/
theorem paper_query_log_bounds {ambient η δ ξ : ℝ}
    (hAmbient : 1 ≤ ambient) (hη : 0 < η) (hη1 : η ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 < ξ) (hξ4 : ξ < 1 / 4) :
    let L0 := paperQueryLog ambient η δ ξ
    1 ≤ L0 ∧ ambient ≤ Real.exp L0 ∧
      1 ≤ Real.log (Real.exp 1 / η) ∧ Real.log (Real.exp 1 / η) ≤ 2 * L0 := by
  have hA0 : 0 < ambient := lt_of_lt_of_le zero_lt_one hAmbient
  have hs0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hs1 : Real.sqrt δ ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ1
  have hηs : η * Real.sqrt δ ≤ η := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 hη.le
  have hden : 0 < η * Real.sqrt δ * ξ := by positivity
  have hbξ : η * Real.sqrt δ * ξ ≤ ξ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hηs.trans hη1) hξ.le
  have hratio : 4 ≤ ambient / (η * Real.sqrt δ * ξ) := by
    apply (le_div_iff₀ hden).2
    linarith only [hAmbient, hbξ, hξ4]
  have hlog1 : 1 ≤ paperQueryLog ambient η δ ξ := by
    apply (Real.le_log_iff_exp_le (div_pos hA0 hden)).2
    linarith only [Real.exp_one_lt_three, hratio]
  have hAmbientExp : ambient ≤ Real.exp (paperQueryLog ambient η δ ξ) := by
    rw [paperQueryLog, Real.exp_log (div_pos hA0 hden)]
    apply (le_div_iff₀ hden).2
    have hden1 : η * Real.sqrt δ * ξ ≤ 1 := by linarith only [hbξ, hξ4]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hden1 hA0.le
  have hdenη : η * Real.sqrt δ * ξ ≤ η := by
    calc
      η * Real.sqrt δ * ξ ≤ η * ξ := mul_le_mul_of_nonneg_right hηs hξ.le
      _ ≤ η := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show ξ ≤ 1 by linarith only [hξ4]) hη.le
  have hηinv : 1 / η ≤ ambient / (η * Real.sqrt δ * ξ) := by
    apply (div_le_div_iff₀ hη hden).2
    simpa only [one_mul] using hdenη.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hAmbient hη.le)
  have hηlog : Real.log (1 / η) ≤ paperQueryLog ambient η δ ξ :=
    Real.log_le_log (one_div_pos.mpr hη) hηinv
  have hEq : Real.log (Real.exp 1 / η) = 1 + Real.log (1 / η) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hη.ne', Real.log_div one_ne_zero hη.ne',
      Real.log_exp, Real.log_one]
    ring
  have hηinv1 : 1 ≤ 1 / η := (le_div_iff₀ hη).2 (by simpa only [one_mul] using hη1)
  exact ⟨hlog1, hAmbientExp, by rw [hEq]; linarith only [Real.log_nonneg hηinv1],
    by rw [hEq]; linarith only [hlog1, hηlog]⟩

/-- The literal clock span for `C_T=1` supplies the paper's horizon bound. -/
theorem paper_query_horizon_bounds {ambient η δ ξ : ℝ}
    (hAmbient : 1 ≤ ambient) (hη : 0 < η) (hη1 : η ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    0 ≤ paperQueryHorizon ambient δ ξ ∧
      paperQueryHorizon ambient δ ξ ≤ paperQueryLog ambient η δ ξ := by
  have hAn : ambient ≠ 0 := (lt_of_lt_of_le zero_lt_one hAmbient).ne'
  have hξ2 : ξ^2 ≠ 0 := pow_ne_zero _ hξ.ne'
  have hs0 : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hA := Real.log_nonneg hAmbient
  have hE := Real.log_nonpos hη.le hη1
  have hΔ := Real.log_nonpos hδ.le hδ1
  have hX := Real.log_nonpos hξ.le hξ1
  unfold paperQueryHorizon paperQueryLog
  rw [Real.log_div hAn (mul_ne_zero hδ.ne' hξ2), Real.log_mul hδ.ne' hξ2,
    Real.log_pow, Real.log_div hAn (mul_ne_zero (mul_ne_zero hη.ne' hs0.ne') hξ.ne'),
    Real.log_mul (mul_ne_zero hη.ne' hs0.ne') hξ.ne', Real.log_mul hη.ne' hs0.ne',
    Real.log_sqrt hδ.le]
  constructor <;> norm_num <;> linarith only [hA, hE, hΔ, hX]

/-- Literal nested predictor ceilings (predictor level count and mesh, not
the coarse-grid level count). -/
def paperPredictorCells (CJ Cr Cm η : ℝ) : ℕ :=
  let x := Real.log (Real.exp 1 / η)
  let r : ℕ := ⌈Cr * x⌉₊
  (⌈CJ * x⌉₊ + 1) * ⌈Cm * (r : ℝ)^2⌉₊

def paperPredictorCubic (CJ Cr Cm : ℝ) : ℝ :=
  8 * (CJ + 2) * (Cm * (Cr + 1)^2 + 1)

theorem paper_predictor_cells_le_cubic {CJ Cr Cm η L0 : ℝ}
    (hCJ : 0 ≤ CJ) (hCr : 0 ≤ Cr) (hCm : 0 ≤ Cm)
    (hx1 : 1 ≤ Real.log (Real.exp 1 / η))
    (hxL : Real.log (Real.exp 1 / η) ≤ 2 * L0) :
    (paperPredictorCells CJ Cr Cm η : ℝ) ≤ paperPredictorCubic CJ Cr Cm * L0^3 := by
  let x := Real.log (Real.exp 1 / η)
  let r : ℕ := ⌈Cr * x⌉₊
  have hx : 1 ≤ x := hx1
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hjceil := (Nat.ceil_lt_add_one (mul_nonneg hCJ hx0)).le
  have hrceil := (Nat.ceil_lt_add_one (mul_nonneg hCr hx0)).le
  have hmceil := (Nat.ceil_lt_add_one (mul_nonneg hCm (sq_nonneg (r : ℝ)))).le
  have hj : (⌈CJ * x⌉₊ : ℝ) + 1 ≤ (CJ + 2) * x := by linarith only [hjceil, hx]
  have hr : (r : ℝ) ≤ (Cr + 1) * x := by
    change (⌈Cr * x⌉₊ : ℝ) ≤ _
    linarith only [hrceil, hx]
  have hr2 := pow_le_pow_left₀ (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ)) hr 2
  have hm : (⌈Cm * (r : ℝ)^2⌉₊ : ℝ) ≤ (Cm * (Cr + 1)^2 + 1) * x^2 := by
    have h := mul_le_mul_of_nonneg_left hr2 hCm
    linarith only [h, hmceil, (one_le_pow₀ hx (n := 2))]
  have hX3 : x^3 ≤ (2 * L0)^3 := pow_le_pow_left₀ hx0 hxL 3
  change (((⌈CJ * x⌉₊ + 1) * ⌈Cm * (r : ℝ)^2⌉₊ : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    ((⌈CJ * x⌉₊ : ℝ) + 1) * (⌈Cm * (r : ℝ)^2⌉₊ : ℝ)
      ≤ ((CJ + 2) * x) * ((Cm * (Cr + 1)^2 + 1) * x^2) :=
        mul_le_mul hj hm (Nat.cast_nonneg _) (by positivity)
    _ = ((CJ + 2) * (Cm * (Cr + 1)^2 + 1)) * x^3 := by ring
    _ ≤ ((CJ + 2) * (Cm * (Cr + 1)^2 + 1)) * (2 * L0)^3 :=
      mul_le_mul_of_nonneg_left hX3 (by positivity)
    _ = _ := by unfold paperPredictorCubic; ring

theorem paper_coarse_inverse_le {η D L1 ch hc : ℝ}
    (hD : 1 ≤ D) (hL1 : 0 < L1) (hch : 0 < ch)
    (hround : 2 * (ch / (4 * L1)) / max (η * D) (Real.sqrt D) ≤ hc) :
    0 < hc ∧ hc⁻¹ ≤ (2 / ch) * L1 * max (η * D) (Real.sqrt D) := by
  let R := max (η * D) (Real.sqrt D)
  have hR : 0 < R := (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hD)).trans_le (le_max_right _ _)
  have hr : 0 < 2 * (ch / (4 * L1)) / R := by positivity
  refine ⟨hr.trans_le hround, ?_⟩
  change hc⁻¹ ≤ (2 / ch) * L1 * R
  rw [← one_div]
  calc
    1 / hc ≤ 1 / (2 * (ch / (4 * L1)) / R) := one_div_le_one_div_of_le hr hround
    _ = _ := by
      field_simp [hR.ne', hL1.ne', hch.ne']
      ring

theorem paper_grid_depth_le {d L0 : ℝ} {J : ℕ}
    (hd : 0 ≤ d) (hL0 : 1 ≤ L0) (he : d ≤ Real.exp L0)
    (hpow : (2 : ℝ)^J ≤ 2 * Real.sqrt (d + L0)) :
    (J : ℝ) ≤ (2 + 1 / Real.log 2) * L0 := by
  have hD : 1 ≤ d + L0 := by linarith only [hd, hL0]
  have hDE : d + L0 ≤ 2 * Real.exp L0 := by linarith only [he, Real.add_one_le_exp L0]
  have hS := Real.sqrt_le_self_iff.mpr (Or.inr hD)
  have hw : (2 : ℝ)^J ≤ 4 * Real.exp L0 := by linarith only [hpow, hS, hDE]
  have hLog := Real.log_le_log (show 0 < (2 : ℝ)^J by positivity) hw
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_pow, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_pos L0).ne',
    Real.log_exp, hLog4] at hLog
  calc
    (J : ℝ) ≤ (2 * Real.log 2 + L0) / Real.log 2 := (le_div_iff₀ hLog2).2 hLog
    _ = 2 + L0 / Real.log 2 := by field_simp [hLog2.ne']
    _ ≤ 2 * L0 + L0 / Real.log 2 := by linarith only [hL0]
    _ = _ := by ring

def paperCappedVisitBudget (CM L1 L hc d : ℝ) (J : ℕ) : ℕ :=
  ⌈CM * (1 + L / hc + (J : ℝ) + L1 * L * (Real.sqrt d + L))⌉₊

def paperLocalVisitBudget (Cloc L1 : ℝ) (NP : ℕ) : ℕ :=
  ⌈Cloc * (L1 + (NP : ℝ))⌉₊

/-- A fixed common reserve. In particular the local-budget term uses
`Cloc*Cconf+1` rather than trying to absorb `Cloc*A+1` back into `A`. -/
def paperQueryReserve (CM Cloc Cconf ch : ℝ) : ℝ :=
  max 1 (max Cconf (max CM (max ((2 / ch) * Cconf)
    (max (2 + 1 / Real.log 2) (Cloc * Cconf + 1)))))

/-- Exact prescribed `M` and `Nloc` ceilings without any dimension-accuracy
relation. The assumed grid inequalities are the paper's lower coarse
rounding bound and dyadic-depth upper bound. -/
theorem capped_query_scale_of_paper_ceilings
    {ambient d η δ ξ CM Cloc Cconf ch hc : ℝ} {J NP Q : ℕ}
    (hAmbient : 1 ≤ ambient) (hd : 0 ≤ d) (hdA : d ≤ ambient)
    (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hξ : 0 < ξ) (hξ4 : ξ < 1 / 4)
    (hCM : 0 ≤ CM) (hCloc : 0 ≤ Cloc) (hCconf : 1 ≤ Cconf) (hch : 0 < ch)
    (hround : let L0 := paperQueryLog ambient η δ ξ
      2 * (ch / (4 * (Cconf * L0))) / max (η * (d + L0)) (Real.sqrt (d + L0)) ≤ hc)
    (hdepth : (2 : ℝ)^J ≤ 2 * Real.sqrt (d + paperQueryLog ambient η δ ξ))
    (hQ : let L0 := paperQueryLog ambient η δ ξ
      let L := paperQueryHorizon ambient δ ξ
      Q ≤ paperCappedVisitBudget CM (Cconf * L0) L hc d J *
        paperLocalVisitBudget Cloc (Cconf * L0) NP) :
    let L0 := paperQueryLog ambient η δ ξ
    let A := paperQueryReserve CM Cloc Cconf ch
    (Q : ℝ) ≤ 6 * A^5 * (L0 + (NP : ℝ)) * L0^2 * cappedQueryShape d η L0 := by
  let L0 := paperQueryLog ambient η δ ξ
  let A := paperQueryReserve CM Cloc Cconf ch
  let L1 := Cconf * L0
  let L := paperQueryHorizon ambient δ ξ
  have hs := paper_query_log_bounds hAmbient hη hη1 hδ hδ1 hξ hξ4
  have hL0 : 1 ≤ L0 := hs.1
  have hL00 : 0 ≤ L0 := zero_le_one.trans hL0
  have hsL := paper_query_horizon_bounds hAmbient hη hη1 hδ hδ1 hξ (by linarith only [hξ4])
  have hL : 0 ≤ L := hsL.1
  have hCconf0 : 0 ≤ Cconf := zero_le_one.trans hCconf
  have hL1 : 0 < L1 := mul_pos (zero_lt_one.trans_le hCconf) (zero_lt_one.trans_le hL0)
  have hD : 1 ≤ d + L0 := by linarith only [hL0, hd]
  obtain ⟨hhc, hInv⟩ := paper_coarse_inverse_le hD hL1 hch hround
  have hJ := paper_grid_depth_le hd hL0 (hdA.trans hs.2.1) hdepth
  have hA : 1 ≤ A := le_max_left _ _
  have hAconf : Cconf ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hACM : CM ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAI : (2 / ch) * Cconf ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hAJ : 2 + 1 / Real.log 2 ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hALoc : Cloc * Cconf + 1 ≤ A :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hAL : L0 ≤ A * L0 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hL00
  have hInvA : hc⁻¹ ≤ A * L0 * max (η * (d + L0)) (Real.sqrt (d + L0)) := by
    have hR : 0 ≤ max (η * (d + L0)) (Real.sqrt (d + L0)) :=
      (Real.sqrt_nonneg _).trans (le_max_right _ _)
    refine hInv.trans ?_
    change (2 / ch) * (Cconf * L0) * _ ≤ _
    rw [← mul_assoc (2 / ch) Cconf L0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAI hL00) hR
  have hJnon : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
  have hM0 : 0 ≤ 1 + L / hc + (J : ℝ) + L1 * L * (Real.sqrt d + L) := by positivity
  have hM : (paperCappedVisitBudget CM L1 L hc d J : ℝ) ≤
      A * (1 + L / hc + (J : ℝ) + L1 * L * (Real.sqrt d + L)) + 1 := by
    have hm := (Nat.ceil_lt_add_one (mul_nonneg hCM hM0)).le
    change (⌈CM * (1 + L / hc + (J : ℝ) + L1 * L * (Real.sqrt d + L))⌉₊ : ℝ) ≤ _
    linarith only [hm, mul_le_mul_of_nonneg_right hACM hM0]
  have hLoc : (paperLocalVisitBudget Cloc L1 NP : ℝ) ≤ A * (L0 + (NP : ℝ)) := by
    have hN0 : 0 ≤ (NP : ℝ) := Nat.cast_nonneg NP
    have h := (Nat.ceil_lt_add_one (mul_nonneg hCloc (add_nonneg hL1.le hN0))).le
    have hC : Cloc ≤ Cloc * Cconf + 1 := by
      nlinarith only [mul_nonneg hCloc (sub_nonneg.mpr hCconf)]
    change (⌈Cloc * (L1 + (NP : ℝ))⌉₊ : ℝ) ≤ _
    dsimp only [L1] at h ⊢
    linarith only [h, hL0, mul_le_mul_of_nonneg_right hALoc hL00,
      mul_le_mul_of_nonneg_right (hC.trans hALoc) hN0]
  exact capped_query_scale hA hL0 hL1.le hL hd hη.le hη1 hhc
    (mul_le_mul_of_nonneg_right hAconf hL00) (hsL.2.trans hAL) hInvA
    (hJ.trans (mul_le_mul_of_nonneg_right hAJ hL00)) hM hLoc hQ

/-- Literal query cost, with all three types of ceilings and the exact
base logarithm, implying the manuscript's fifth logarithmic power. -/
theorem capped_query_scale_log5_of_paper_ceilings
    {ambient d η δ ξ CM Cloc Cconf ch hc CJ Cr Cm : ℝ} {J Q : ℕ}
    (hAmbient : 1 ≤ ambient) (hd : 0 ≤ d) (hdA : d ≤ ambient)
    (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hξ : 0 < ξ) (hξ4 : ξ < 1 / 4)
    (hCM : 0 ≤ CM) (hCloc : 0 ≤ Cloc) (hCconf : 1 ≤ Cconf) (hch : 0 < ch)
    (hCJ : 0 ≤ CJ) (hCr : 0 ≤ Cr) (hCm : 0 ≤ Cm)
    (hround : let L0 := paperQueryLog ambient η δ ξ
      2 * (ch / (4 * (Cconf * L0))) / max (η * (d + L0)) (Real.sqrt (d + L0)) ≤ hc)
    (hdepth : (2 : ℝ)^J ≤ 2 * Real.sqrt (d + paperQueryLog ambient η δ ξ))
    (hQ : let L0 := paperQueryLog ambient η δ ξ
      let L := paperQueryHorizon ambient δ ξ
      Q ≤ paperCappedVisitBudget CM (Cconf * L0) L hc d J *
        paperLocalVisitBudget Cloc (Cconf * L0) (paperPredictorCells CJ Cr Cm η)) :
    let L0 := paperQueryLog ambient η δ ξ
    let A := paperQueryReserve CM Cloc Cconf ch
    (Q : ℝ) ≤ 6 * A^5 * (1 + paperPredictorCubic CJ Cr Cm) * L0^5 * cappedQueryShape d η L0 := by
  let A := paperQueryReserve CM Cloc Cconf ch
  have hA : 1 ≤ A := le_max_left _ _
  have hs := paper_query_log_bounds hAmbient hη hη1 hδ hδ1 hξ hξ4
  have hNP := paper_predictor_cells_le_cubic hCJ hCr hCm hs.2.2.1 hs.2.2.2
  have hQuery := capped_query_scale_of_paper_ceilings hAmbient hd hdA hη hη1 hδ hδ1 hξ hξ4
    hCM hCloc hCconf hch hround hdepth hQ
  exact capped_query_scale_log5 hd hη.le hs.1 (by positivity : 0 ≤ 6 * A^5) hNP hQuery

end SqrtDiffusion.NovemberGridPadding.SinglePath
