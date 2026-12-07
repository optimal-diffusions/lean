module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Deterministic scalar end of the November capped-score query bound. -/

@[expose] public noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

/-- The common dimensional factor in the November query estimate. Here `d` is
the intrinsic dimension bound, not the dimension inside the logarithm. -/
def cappedQueryShape (d η L0 : ℝ) : ℝ := η * d + Real.sqrt d + L0

theorem one_le_cappedQueryShape {d η L0 : ℝ} (hd : 0 ≤ d) (hη : 0 ≤ η) (hL0 : 1 ≤ L0) :
    1 ≤ cappedQueryShape d η L0 := by
  unfold cappedQueryShape
  linarith only [mul_nonneg hη hd, Real.sqrt_nonneg d, hL0]

/-- Enlarge the two coarse-grid dimension terms by the same factor, without
relating the intrinsic dimension and the diffusion parameter. -/
theorem coarse_dimension_le_cappedQueryShape {d η L0 : ℝ}
    (hd : 0 ≤ d) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hL0 : 1 ≤ L0) :
    max (η * (d + L0)) (Real.sqrt (d + L0)) ≤ cappedQueryShape d η L0 := by
  have hL00 : 0 ≤ L0 := by linarith only [hL0]
  have hsd := Real.sqrt_nonneg d
  have hsl := Real.sqrt_nonneg L0
  have ht : Real.sqrt L0 ≤ L0 := Real.sqrt_le_self_iff.mpr (Or.inr hL0)
  have hs : Real.sqrt (d + L0) ≤ Real.sqrt d + Real.sqrt L0 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨add_nonneg hsd hsl, ?_⟩
    nlinarith only [Real.sq_sqrt hd, Real.sq_sqrt hL00, mul_nonneg hsd hsl]
  have hηL : η * L0 ≤ L0 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hη1 hL00
  unfold cappedQueryShape
  apply max_le
  · rw [mul_add]
    linarith only [hηL, hsd]
  · linarith only [hs, ht, mul_nonneg hη hd]

/-- The expanded manuscript rate from a deterministic raw count, the literal
prescribed cap estimate, and simultaneous scalar schedule bounds. -/
theorem capped_query_scale {L0 L1 L d η A hc : ℝ} {J M Nloc NP Q : ℕ}
    (hA : 1 ≤ A) (hL0 : 1 ≤ L0) (_hL1 : 0 ≤ L1) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hhc : 0 < hc)
    (hL1up : L1 ≤ A * L0) (hLup : L ≤ A * L0)
    (hInv : hc⁻¹ ≤ A * L0 * max (η * (d + L0)) (Real.sqrt (d + L0)))
    (hJ : (J : ℝ) ≤ A * L0)
    (hM : (M : ℝ) ≤ A * (1 + L / hc + (J : ℝ) + L1 * L * (Real.sqrt d + L)) + 1)
    (hLoc : (Nloc : ℝ) ≤ A * (L0 + (NP : ℝ)))
    (hQ : Q ≤ M * Nloc) :
    (Q : ℝ) ≤ 6 * A^5 * (L0 + (NP : ℝ)) * L0^2 * cappedQueryShape d η L0 := by
  let B := cappedQueryShape d η L0
  let P := A ^ 3 * L0 ^ 2 * B
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hL00 : 0 ≤ L0 := by linarith only [hL0]
  have hB : 1 ≤ B := one_le_cappedQueryShape hd hη hL0
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hAL0 : 0 ≤ A * L0 := mul_nonneg hA0 hL00
  have hAL : 1 ≤ A * L0 := by
    simpa only [one_mul] using mul_le_mul hA hL0 (show (0 : ℝ) ≤ 1 by norm_num) hA0
  have hAB : 1 ≤ A * B := by
    simpa only [one_mul] using mul_le_mul hA hB (show (0 : ℝ) ≤ 1 by norm_num) hA0
  have hPform : P = (A * L0) * (A * L0) * (A * B) := by dsimp [P]; ring
  have hAA : 1 ≤ (A * L0) * (A * L0) := by
    simpa only [one_mul] using mul_le_mul hAL hAL (show (0 : ℝ) ≤ 1 by norm_num) hAL0
  have hP : 1 ≤ P := by
    rw [hPform]
    simpa only [one_mul] using
      mul_le_mul hAA hAB (show (0 : ℝ) ≤ 1 by norm_num) (mul_nonneg hAL0 hAL0)
  have hAP : 1 ≤ A * P := by
    simpa only [one_mul] using mul_le_mul hA hP (show (0 : ℝ) ≤ 1 by norm_num) hA0
  have hJP : (J : ℝ) ≤ P := by
    calc
      (J : ℝ) ≤ A * L0 := hJ
      _ ≤ (A * L0) * (A * L0) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hAL hAL0
      _ ≤ P := by
        rw [hPform]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hAB (mul_nonneg hAL0 hAL0)
  have hInvB : hc⁻¹ ≤ A * L0 * B :=
    hInv.trans (mul_le_mul_of_nonneg_left (coarse_dimension_le_cappedQueryShape hd hη hη1 hL0) hAL0)
  have hABscale : B ≤ A * B := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hB0
  have hCoarse : L / hc ≤ P := by
    rw [div_eq_mul_inv, hPform]
    calc
      L * hc⁻¹ ≤ (A * L0) * (A * L0 * B) := mul_le_mul hLup hInvB (inv_nonneg.mpr hhc.le) hAL0
      _ = ((A * L0) * (A * L0)) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hABscale (mul_nonneg hAL0 hAL0)
  have hSum : Real.sqrt d + L ≤ A * B := by
    have h1 : Real.sqrt d ≤ A * Real.sqrt d := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg d)
    dsimp [B, cappedQueryShape]
    nlinarith only [h1, hLup, mul_nonneg hA0 (mul_nonneg hη hd)]
  have hOcc : L1 * L * (Real.sqrt d + L) ≤ P := by
    rw [hPform]
    exact mul_le_mul (mul_le_mul hL1up hLup hL hAL0) hSum
      (add_nonneg (Real.sqrt_nonneg d) hL) (mul_nonneg hAL0 hAL0)
  have hInner : 1 + L / hc + (J : ℝ) + L1 * L * (Real.sqrt d + L) ≤ 4 * P := by
    linarith only [hP, hCoarse, hJP, hOcc]
  have hMC : (M : ℝ) ≤ 6 * A * P := by
    have h := mul_le_mul_of_nonneg_left hInner hA0
    linarith only [hM, h, hAP]
  have hQ' : (Q : ℝ) ≤ (M : ℝ) * (Nloc : ℝ) := by exact_mod_cast hQ
  calc
    (Q : ℝ) ≤ (M : ℝ) * (Nloc : ℝ) := hQ'
    _ ≤ (6 * A * P) * (A * (L0 + (NP : ℝ))) :=
      mul_le_mul hMC hLoc (Nat.cast_nonneg _) (by positivity)
    _ = _ := by dsimp [P, B]; ring

/-- Substituting the cubic predictor-cell count gives the fifth logarithmic
power in the headline November query bound. -/
theorem capped_query_scale_log5 {Q NP : ℕ} {d η L0 C CP : ℝ}
    (hd : 0 ≤ d) (hη : 0 ≤ η) (hL0 : 1 ≤ L0) (hC : 0 ≤ C)
    (hNP : (NP : ℝ) ≤ CP * L0^3)
    (hQ : (Q : ℝ) ≤ C * (L0 + (NP : ℝ)) * L0^2 * cappedQueryShape d η L0) :
    (Q : ℝ) ≤ C * (1 + CP) * L0^5 * cappedQueryShape d η L0 := by
  have hL00 : 0 ≤ L0 := by linarith only [hL0]
  have hB : 0 ≤ cappedQueryShape d η L0 := (one_le_cappedQueryShape hd hη hL0).trans' zero_le_one
  have hLc : L0 ≤ L0^3 := by
    calc
      L0 ≤ L0^2 := by nlinarith only [mul_nonneg hL00 (sub_nonneg.mpr hL0)]
      _ ≤ L0^3 := by nlinarith only [mul_nonneg (sq_nonneg L0) (sub_nonneg.mpr hL0)]
  have hA : L0 + (NP : ℝ) ≤ (1 + CP) * L0^3 := by
    linarith only [hLc, hNP]
  refine hQ.trans ?_
  calc
    C * (L0 + (NP : ℝ)) * L0^2 * cappedQueryShape d η L0
      ≤ C * ((1 + CP) * L0^3) * L0^2 * cappedQueryShape d η L0 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC) (sq_nonneg L0)) hB
    _ = _ := by ring

end SqrtDiffusion.NovemberGridPadding.SinglePath
