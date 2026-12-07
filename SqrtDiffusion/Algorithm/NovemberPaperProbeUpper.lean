import SqrtDiffusion.Posterior.TiltConditioningRadiusDischarge

/-! The selector's upper precision requirements at the same fixed
confidence as its lower precision floor. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Posterior

theorem paper_selector_radius_growth {c rate C : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) :
    conditioningRadiusCoefficient c (16+C) rate ≤
      C*conditioningRadiusCoefficient c 17 rate := by
  have hn : 0 ≤ C := zero_le_one.trans hC
  have h17 : 16+C ≤ C*17 := by linarith only [hC]
  have hMax (x y X Y : ℝ) (hx : x ≤ C*X) (hy : y ≤ C*Y) :
      max x y ≤ C*max X Y :=
    max_le (hx.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hn))
      (hy.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hn))
  let R := max 0 (Real.log (conditioningRawEnvelopeConstant c))
  let Q := max 0 (Real.log (conditioningPolynomialConstant c))
  let S := max rate (1/2:ℝ)
  have hR : 0 ≤ R := le_max_left _ _
  have hQ : 0 ≤ Q := le_max_left _ _
  have hS : 0 ≤ S := (show (0:ℝ) ≤ 1/2 by norm_num).trans (le_max_right _ _)
  have hSum : (16+C)+R+Q ≤ C*(17+R+Q) := by
    nlinarith only [h17,mul_le_mul_of_nonneg_right hC hR,mul_le_mul_of_nonneg_right hC hQ]
  have hS' : S ≤ C*S := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hS
  have hCoeff := mul_le_mul_of_nonneg_left (hMax _ _ _ _ hSum hS')
    (show (0:ℝ) ≤ 8/(3*c) by positivity)
  unfold conditioningRadiusCoefficient
  change max 1 (max (16+C) ((8/(3*c))*max ((16+C)+R+Q) S)) ≤
    C*max 1 (max 17 ((8/(3*c))*max (17+R+Q) S))
  apply hMax
  · simpa only [mul_one] using hC
  · apply hMax _ _ _ _ h17
    simpa only [mul_left_comm C] using hCoeff

/-- A fixed reserve suffices for the unit bound and both bank precision
thresholds at `k=L₁`, `κ=16+C`, and `bOrd=C`. -/
theorem paper_selector_upper_precision_reserve {cs floor rate CBank : ℝ}
    (hcs : 0 < cs) (hfloor : 0 ≤ floor) (hBank : 0 < CBank) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {C ch : ℝ}, 1 ≤ C → 0 < ch → ch ≤ ρ/C^2 →
      let R := conditioningRadiusCoefficient (1/32) (16+C) rate*(1+floor)*(1+C)
      cs*ch ≤ 1 ∧ cs*ch ≤ min (1/(32*R)) ((1/32)/(8*C)) ∧
        cs*ch ≤ (1/8:ℝ)^2/(72^2*2*CBank*R) := by
  let A := conditioningRadiusCoefficient (1/32) 17 rate
  have hA : 0 < A := zero_lt_one.trans_le
    (conditioningRadiusCoefficient_control (C₀ := 17) (rate := rate) (by norm_num : (0:ℝ)<1/32)).1
  let B := 2*(1+floor)*A
  have hB : 0 < B := by dsimp [B]; positivity
  let ρ := min (1/cs) (min (1/(32*cs*B)) (min (1/(256*cs)) ((1/8:ℝ)^2/(72^2*2*CBank*B*cs))))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ρ,hρ,?_⟩
  intro C ch hC hch hstep R
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hC2 : 1 ≤ C^2 := one_le_pow₀ hC
  have hC2' : C ≤ C^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hC hCp.le]
  have hR0 : 0 < R := by
    have hA' : 0 < conditioningRadiusCoefficient (1/32) (16+C) rate :=
      zero_lt_one.trans_le (conditioningRadiusCoefficient_control (by norm_num : (0:ℝ)<1/32)).1
    dsimp [R]
    positivity
  have hR : R ≤ B*C^2 := by
    have hAC : conditioningRadiusCoefficient (1/32) (16+C) rate ≤ C*A :=
      paper_selector_radius_growth (by norm_num) hC
    have hCplus : 1+C ≤ 2*C := by linarith only [hC]
    calc
      _ ≤ (C*A)*(1+floor)*(2*C) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hAC (by positivity)) hCplus
          (by dsimp [R] at hR0; have := (conditioningRadiusCoefficient_control (C₀ := 16+C) (rate := rate)
            (by norm_num : (0:ℝ)<1/32)).1; positivity) (by positivity)
      _ = _ := by dsimp [B]; ring
  have hstep' := (le_div_iff₀ (sq_pos_of_pos hCp)).mp hstep
  have hOne : ch ≤ ρ := by nlinarith only [hstep',mul_le_mul_of_nonneg_left hC2 hch.le]
  have hCstep : ch*C ≤ ρ := (mul_le_mul_of_nonneg_left hC2' hch.le).trans hstep'
  have hRstep : ch*R ≤ ρ*B := by
    calc
      _ ≤ ch*(B*C^2) := mul_le_mul_of_nonneg_left hR hch.le
      _ = (ch*C^2)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hstep' hB.le
  have hρ1 : ρ ≤ 1/cs := min_le_left _ _
  have hρ2 : ρ ≤ 1/(32*cs*B) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ 1/(256*cs) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ (1/8:ℝ)^2/(72^2*2*CBank*B*cs) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, le_min ?_ ?_, ?_⟩
  · have h := (le_div_iff₀ hcs).mp (hOne.trans hρ1)
    linarith only [h]
  · apply (le_div_iff₀ (by positivity)).mpr
    have ha := (le_div_iff₀ (show 0 < 32*cs*B by positivity)).mp hρ2
    nlinarith only [ha,mul_le_mul_of_nonneg_left hRstep (show 0 ≤ 32*cs by positivity)]
  · apply (le_div_iff₀ (by positivity)).mpr
    have ha := (le_div_iff₀ (show 0 < 256*cs by positivity)).mp hρ3
    nlinarith only [ha,mul_le_mul_of_nonneg_right hCstep (show 0 ≤ 256*cs by positivity)]
  · apply (le_div_iff₀ (by positivity)).mpr
    have ha := (le_div_iff₀ (show 0 < 72^2*2*CBank*B*cs by positivity)).mp hρ4
    nlinarith only [ha,mul_le_mul_of_nonneg_right hRstep (show 0 ≤ 72^2*2*CBank*cs by positivity)]

end SqrtDiffusion.NovemberGridPadding.SinglePath
