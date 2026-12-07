import SqrtDiffusion.Algorithm.V3ComparisonMain
import SqrtDiffusion.Parameters.RetainedCalibrationMargins
import SqrtDiffusion.Parameters.ReservationLogBounds

/-! # `thm:main`: the final arithmetic

`top_down_proof.tex`, Section 4.4, paragraph *Conclusion*; `docs/implementation/V3-comparison.md`.

`main_final` turns `main_tv_le` into
`TV(π̂, π_δ) ≤ 5ξ + 4 B ε_sc + 3 n₀ L_c / N`
(`eq:tv-bound`, with `L_c = 𝔏₀^𝖼` in the document), under the arithmetic hypotheses of the proof:

* `LC/η ≤ B²` and `C_A L_u/η ≤ B²` (`B = C_B √(𝔡⋆/n₀) 𝔏₀^𝖻`: `retainedCal_B_sq_margin`, `Common.reservation_window_le_linear`:
  `B_margin_*`), so that the squared-error terms are absorbed (`B²ε² ≤ Bε` unless `Bε ≥ 1`, when the bound is trivial);
* `ξ ≤ 1`, `ε_init ≤ ξ²`, `W a_loc ≤ ξ²`, `1 ≤ C_x W` (the choice of the constants of the document: the exponentially small
  terms of `eq:local-error` and `ξ²/(C W)` are at most `ξ²`);
* `W₀ ≤ n₀ L_c`, `V₀ ≤ (n₀ L_c)²` (Claim D), and the cases `N ≤ 2 n₀ L_c` (trivial bound `TV ≤ 1`) and `N > 2 n₀ L_c`
  (Chebyshev with `N - W₀ ≥ N/2`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace SqrtDiffusion.Algorithm.V3Comparison

/-- The elementary inequality of the conclusion of the proof of `thm:main`. -/
theorem final_arith {ξ B ε M N T Lu CAη LCη εinit Waloc V0 W0 : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hN : 0 < N)
    (hT1 : T ≤ 1)
    (hB1 : LCη ≤ B ^ 2) (hB2 : CAη * Lu ≤ B ^ 2) (hinit : εinit ≤ ξ ^ 2) (hloc : Waloc ≤ ξ ^ 2)
    (hV0 : V0 ≤ M ^ 2) (hV0n : 0 ≤ V0) (hW0 : W0 ≤ M)
    (hmain : W0 < N → T ≤ (LCη * ε ^ 2 + ξ ^ 2 + V0 / (N - W0) ^ 2) +
      Real.sqrt (7 * (εinit + Waloc + CAη * (ε ^ 2 * Lu)))) :
    T ≤ 5 * ξ + 4 * (B * ε) + 3 * M / N := by
  have hBe0 : 0 ≤ B * ε := mul_nonneg hB hε
  by_cases hBe : 1 ≤ B * ε
  · have : 0 ≤ 3 * M / N := by positivity
    nlinarith
  · push Not at hBe
    by_cases hN2 : N ≤ 2 * M
    · have hMpos : 0 < M := by linarith
      have h1 : 1 ≤ 3 * M / N := by
        rw [le_div_iff₀ hN]
        linarith
      nlinarith
    · push Not at hN2
      have hWN : W0 < N := by linarith
      have hmain' := hmain hWN
      have hBe2 : B ^ 2 * ε ^ 2 ≤ B * ε := by nlinarith
      have hxi2 : ξ ^ 2 ≤ ξ := by nlinarith
      -- the score error terms
      have hL1 : LCη * ε ^ 2 ≤ B * ε := by
        have : LCη * ε ^ 2 ≤ B ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right hB1 (sq_nonneg ε)
        linarith
      have hL2 : CAη * (ε ^ 2 * Lu) ≤ B ^ 2 * ε ^ 2 := by
        have : CAη * (ε ^ 2 * Lu) = CAη * Lu * ε ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hB2 (sq_nonneg ε)
      -- the square root
      have hsq : Real.sqrt (7 * (εinit + Waloc + CAη * (ε ^ 2 * Lu))) ≤ 4 * ξ + 3 * (B * ε) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_nonneg hξ0 hBe0]
      -- the cap term
      have hd : N / 2 ≤ N - W0 := by linarith
      have hNpos2 : 0 < (N / 2) ^ 2 := by positivity
      have hV : V0 / (N - W0) ^ 2 ≤ 4 * M ^ 2 / N ^ 2 := by
        have h1 : V0 / (N - W0) ^ 2 ≤ V0 / (N / 2) ^ 2 :=
          div_le_div_of_nonneg_left hV0n hNpos2
            (pow_le_pow_left₀ (by positivity) hd 2)
        have h2 : V0 / (N / 2) ^ 2 = 4 * V0 / N ^ 2 := by
          field_simp
          norm_num
        have h3 : 4 * V0 / N ^ 2 ≤ 4 * M ^ 2 / N ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hr : 2 * M / N ≤ 1 := by
        rw [div_le_one hN]
        linarith
      have h4 : 4 * M ^ 2 / N ^ 2 ≤ 2 * M / N := by
        have : 4 * M ^ 2 / N ^ 2 = (2 * M / N) * (2 * M / N) := by field_simp; ring
        rw [this]
        have h0 : 0 ≤ 2 * M / N := by positivity
        nlinarith
      have h5 : 2 * M / N ≤ 3 * M / N := by
        apply div_le_div_of_nonneg_right (by linarith) hN.le
      linarith

section Final

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace.CountablyGenerated (X i)]
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure (Π i : Iic 0, X i)} [IsProbabilityMeasure μ]
  {κc : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))} [∀ i, IsMarkovKernel (κc i)] {n : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ → Measure E} {uMin uMax : ℝ}
  {R : ComparisonRun P q uMin uMax μ κc n} {K : R.Markov}
  {κi : (i : ℕ) → Kernel (Π j : Iic i, X j) (X (i + 1))} [∀ i, IsMarkovKernel (κi i)]
  {σ : (i : ℕ) → (Π j : Iic i, X j) → Bool} {φ : ℝ → E → ℝ≥0∞}
  {η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx : ℝ}

/-- **`thm:main` from the four claims** (`eq:tv-bound`): the output `π̂` of the implementation, the law of the output of
the comparison process being the target `π_δ` (`hcomp`, from `ComparisonRun.terminal_law`), satisfies
`TV(π̂, π_δ) ≤ 5ξ + 4 B ε_sc + 3 n₀ L_c/N`.  See the module header for the arithmetic hypotheses. -/
theorem main_final
    (C : MainClaims R K κi σ φ η ξ εsc W N W0 V0 n0 Lc CA aLoc εinit LC Cx)
    (a : ∀ i, X i) (hσ : ∀ i, Measurable (σ i)) (haLoc : 0 ≤ aLoc) (hW : 0 ≤ W) (hεinit : 0 ≤ εinit)
    (hη : 0 < η) (hCA : 0 ≤ CA) (hu : uMin ≤ uMax)
    {F : Type*} [MeasurableSpace F] (out : Hist X n → F) (hout : Measurable out)
    (πδ : Measure F) [IsProbabilityMeasure πδ] (hcomp : (finiteHistoryLaw μ κc n).map out = πδ)
    (B : ℝ) (hB : 0 ≤ B) (hεsc : 0 ≤ εsc) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hN : 0 < N) (hW0 : 0 ≤ W0)
    (hB1 : LC / η ≤ B ^ 2) (hB2 : CA / η * (uMax - uMin) ≤ B ^ 2)
    (hinit : εinit ≤ ξ ^ 2) (hloc : W * aLoc ≤ ξ ^ 2) (hxW : ξ ^ 2 / (Cx * W) ≤ ξ ^ 2) :
    totalVariationDistance ((finiteHistoryLaw μ κi n).map out) πδ ≤
      5 * ξ + 4 * (B * εsc) + 3 * (n0 * Lc) / N := by
  subst hcomp
  rw [totalVariationDistance_comm]
  have hT1 := totalVariationDistance_le_one ((finiteHistoryLaw μ κc n).map out)
    ((finiteHistoryLaw μ κi n).map out)
  refine final_arith (LCη := LC / η) (CAη := CA / η) (Lu := uMax - uMin) (εinit := εinit)
    (Waloc := W * aLoc) (V0 := V0) (W0 := W0) (M := n0 * Lc) hξ0 hξ1 hB hεsc ?_ hN hT1 hB1 hB2
    hinit hloc C.V0_le C.V0_nonneg ?_ ?_
  · have h := C.W0_le
    have := C.V0_le
    nlinarith [C.V0_nonneg, sq_nonneg (n0 * Lc)]
  · exact C.W0_le
  · intro hWN
    have h := main_tv_le C a hσ haLoc hW hεinit hη hCA hu hWN out hout
    refine h.trans ?_
    have e : LC * εsc ^ 2 / η = LC / η * εsc ^ 2 := by ring
    rw [e]
    gcongr

/-- `thm:main` assembled from the four claims (the name of the plan). -/
alias main_of_claims := main_final

end Final

section Margins

open SqrtDiffusion.Parameters

variable {c : Constants} {data : ProblemData} (p : ReferenceSchedule c data)

/-- `L_u ≲ 𝔏₁` and the margin: `C_A L_u/η ≤ B²`, with `B = C_B √(𝔡⋆/n₀) 𝔏₀^𝖻`, once `C_A (C_T + C_{𝔏₂} + C_W + 8) ≤ 𝔏₂`
(the document: *`L_u ≲ 𝔏₀` because `log(T/δ) = log(C_T d W/(ξ²δ))` and `W` is polynomial*; here the explicit window bound
`Common.reservation_window_le_linear`). -/
theorem B_margin_window (CA : ℝ) (hCA : 0 ≤ CA)
    (hbig : CA * (c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8) ≤ p.common.L2) (b : ℕ) (CB : ℝ)
    (hb : c.CL2 * (2 + 1) ≤ 2 * b) (hCB : c.CL1 ^ (c.CL2 * (2 + 1)) ≤ CB ^ 2) :
    CA / p.eta * (p.common.uMax - p.common.uMin) ≤
      (CB * Real.sqrt (data.dstar / p.n0) * p.common.L0 ^ b) ^ 2 := by
  have hη := p.eta_pos
  have hw := Common.reservation_window_le_linear p.common
  have hL1 : p.common.L1 ≤ p.common.L2 := by
    have h1 := p.common.one_lt_L1
    exact le_self_pow₀ h1.le (Nat.ne_zero_of_lt c.one_le_CL2)
  have hL1p := p.common.L1_pos
  have hmarg := p.retainedCal_B_sq_margin 2 b CB hb hCB
  refine le_trans ?_ hmarg
  have hKu : 0 ≤ c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8 := by
    have := c.one_le_CT
    positivity
  calc CA / p.eta * (p.common.uMax - p.common.uMin)
      ≤ CA / p.eta * ((c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8) * p.common.L1) :=
        mul_le_mul_of_nonneg_left hw (div_nonneg hCA hη.le)
    _ = (CA * (c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8)) * p.common.L1 / p.eta := by ring
    _ ≤ p.common.L2 * p.common.L2 / p.eta := by
        apply div_le_div_of_nonneg_right _ hη.le
        exact mul_le_mul hbig hL1 hL1p.le p.common.L2_pos.le
    _ = p.common.L2 ^ 2 / p.eta := by ring

end Margins

end SqrtDiffusion.Algorithm.V3Comparison
