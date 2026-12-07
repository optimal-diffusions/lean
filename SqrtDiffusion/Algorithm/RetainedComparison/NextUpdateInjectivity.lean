import SqrtDiffusion.Algorithm.RetainedComparison.NextUpdateDistortion

/-!
# Injectivity of the new nominal-point maps of the next update (Track E2, part 5)

Source: `prop:approximate-exact-counterpart`(a) and `app:scaled-coefficients-injectivity`
(snapshot 7498; the collision equation `Δz + (v₁−1)Δm = −σωΔβ`).

For the next update `k + 1`, on the good set `{z | RetainedCmpCertified … z k …}` the following maps are
injective (`retainedCmp_injOn_nextAuxMap`, `…_nextAuxSegment`, `…_nextCandidate`):

* the auxiliary points and the points of the equal-time test segments, `z ↦ Z^E(u₊)(z) + a β_g(z)`,
  `|a| ≤ sinh(3h)`;
* the candidate values `z ↦ Z^{[k+2]}_{s+τ}(z)`, `0 < τ ≤ h`.

The proof uses the **endpoint-certificate** forms of `AuxInjectivity.lean`: the secants and Hellinger
budgets of a hypothetically colliding pair are derived from the collision and the pointwise
certificates (covariance `|C|_F ≤ L_hull`, own-start Hellinger budget `η = 64 C(2) Q`, rows
`Z^{[0]}, …, Z^{[k+1]}`), as in `injOn_posteriorPicard_of_endpoint_certificates`.  No chord bound of
`lem:trajectory-neighborhood`(c) and no two-start hull is used.

The numerical guards (`retainedCmp_auxInj_guards`, `retainedCmp_candInj_guards`) are consequences of
the structure `RetainedTrajectoryScale` (`retainedCmp_delta_sq_le_h`: `δ² ≤ h/10⁶`;
`retainedCmp_eta_le`: `η ≤ 1/256`; `retainedCmp_kappa_guards`).
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RetainedComparison
open SqrtDiffusion.Predictor SqrtDiffusion.Posterior SqrtDiffusion.Parameters

section Guards

variable {N : ℕ} {h b d1 L ℓ Cs cρ : ℝ}
variable (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
include hS

/-- `δ² ≤ h / 10⁶`: the displacement budget is small against the look-ahead `3h`. -/
theorem retainedCmp_delta_sq_le_h :
    retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ ^ 2 ≤ h / 1000000 := by
  set C2 := interpolationRemainderConstant 2 with hC2
  set S := Cs * Real.exp cρ with hSdef
  set J : ℝ := ((N + 1 : ℕ) : ℝ) with hJ
  set Lam := retainedTrajScaleLam (N + 1) with hLam
  have hb := hS.b_pos
  have hh := hS.step_pos
  have hC := one_le_interpolationRemainderConstant_two
  have hS4 := hS.S_ge
  have hl := hS.loss
  have hJ2 := hS.J_real
  have hLam2 : Lam ^ 2 ≤ 9 * J ^ 2 := hS.Lam_sq_le
  have hY := hS.mono_le 1 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_one] at hY
  have hprod := hS.product
  rw [hS.delta_sq_eq]
  set Y := C2 * S ^ 2 * ℓ ^ 2 * J ^ 5 with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have h1 : C2 * S ^ 2 * J ^ 3 * Lam ^ 2 * ℓ ^ 2 ≤ 9 * Y := by
    have : C2 * S ^ 2 * J ^ 3 * Lam ^ 2 * ℓ ^ 2 ≤ C2 * S ^ 2 * J ^ 3 * (9 * J ^ 2) * ℓ ^ 2 := by
      gcongr
    calc _ ≤ _ := this
      _ = 9 * Y := by rw [hYdef]; ring
  have h2 : 73728 * C2 * S ^ 2 * J ^ 3 * Lam ^ 2 * ℓ ^ 2 * (h ^ 2 * L / b) ≤
      73728 * (9 * Y) * (h ^ 2 * L / b) := by
    have : 0 ≤ h ^ 2 * L / b := by
      have := hS.tolerance_one
      positivity
    have h3 : 73728 * C2 * S ^ 2 * J ^ 3 * Lam ^ 2 * ℓ ^ 2 = 73728 * (C2 * S ^ 2 * J ^ 3 * Lam ^ 2 * ℓ ^ 2) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) this
  refine h2.trans ?_
  have hb1 : 1 ≤ b := hS.one_le_b
  have hL1 : h ^ 2 * L / b = h * (h * L) / b := by ring
  rw [hL1]
  have hhL : h * (h * L) / b ≤ h * (1 / b ^ 4) / b := by
    apply div_le_div_of_nonneg_right _ hb.le
    exact mul_le_mul_of_nonneg_left hprod hh.le
  have hbpow : 1 ≤ b ^ 4 := one_le_pow₀ hb1
  have hrest : h * (1 / b ^ 4) / b ≤ h / b := by
    have : 1 / b ^ 4 ≤ 1 := by rw [div_le_one (by positivity)]; exact hbpow
    have := mul_le_mul_of_nonneg_left this hh.le
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  have hYb : Y ≤ b / 1000000000000 := by linarith
  calc 73728 * (9 * Y) * (h * (h * L) / b)
      ≤ 73728 * (9 * (b / 1000000000000)) * (h / b) := by
        have h4 : 0 ≤ h * (h * L) / b := by
          have := hS.tolerance_one; positivity
        calc 73728 * (9 * Y) * (h * (h * L) / b) ≤ 73728 * (9 * Y) * (h / b) :=
              mul_le_mul_of_nonneg_left (hhL.trans hrest) (by positivity)
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              nlinarith
    _ = 663552 / 1000000000000 * h := by field_simp; norm_num
    _ ≤ h / 1000000 := by nlinarith


/-- The squared Hellinger budget `η = 64 C(2) Q` of the certified rows is tiny: `η ≤ 1/256`. -/
theorem retainedCmp_eta_le :
    64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ ≤ 1 / 256 := by
  have hb := hS.b_pos
  have hY := hS.mono_le 1 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_one, pow_zero, mul_one] at hY
  unfold retainedTrajScaleQ
  have hC := one_le_interpolationRemainderConstant_two
  have hl := hS.loss
  have hJ := hS.J_real
  have h1 : 64 * interpolationRemainderConstant 2 * (2 * ((N + 1 : ℕ) : ℝ) * ℓ / b) =
      128 * (interpolationRemainderConstant 2 * ℓ * ((N + 1 : ℕ) : ℝ)) / b := by
    field_simp; ring
  rw [h1, div_le_iff₀ hb]
  nlinarith

/-- Combination of the two guards of the endpoint-certificate injectivity theorems. -/
theorem retainedCmp_guard_of_le {η X : ℝ} (hη : η ≤ 1 / 256) (hX : X ≤ 1 / 256) :
    2 * Real.sqrt η + Real.sqrt X ≤ 1 / 4 := by
  have h1 : Real.sqrt η ≤ 1 / 16 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have h2 : Real.sqrt X ≤ 1 / 16 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  linarith

/-- The two-starting-point factor is at most `2` when `Λ h C ≤ 1/8` and `(e^h − 1) C ≤ 1/8`. -/
theorem retainedCmp_twoStartFactor_le {Λ h' C : ℝ} (hΛ : 0 ≤ Λ) (hh : 0 ≤ h') (hC : 0 ≤ C)
    (hκ : Λ * h' * C ≤ 1 / 8) (hexp : Real.exp h' ≤ 2) (hA : (Real.exp h' - 1) * C ≤ 1 / 8) :
    twoStartFactor Λ h' C ≤ 2 := by
  unfold twoStartFactor
  have hpos : 0 < 1 - Λ * h' * C := by linarith
  rw [div_le_iff₀ hpos]
  have hE : Real.exp h' - 1 ≥ 0 := by linarith [Real.add_one_le_exp h']
  have hκ0 : 0 ≤ Λ * h' * C := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hexp hκ0]


/-- `Λ_lf · h · 2 L_hull ≤ 1/8` and `(e^h − 1) · 2 L_hull ≤ 1/8`. -/
theorem retainedCmp_kappa_guards :
    retainedOperatorConstantLogFree N h * h * (2 * retainedTrajScaleHullCov ℓ L) ≤ 1 / 8 ∧
      (Real.exp h - 1) * (2 * retainedTrajScaleHullCov ℓ L) ≤ 1 / 8 := by
  have hh := hS.step_pos
  have hH := hS.hullCov_nonneg
  have h1 := retainedCmp_logFree_le_kop hS
  have h2 : retainedTrajScaleKop (N + 1) h * h * retainedTrajScaleHullCov ℓ L ≤ 1 / 16 :=
    hS.kappa_le_sixteenth
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hh.le) hH
  have h4 := hS.hLhull_le
  have h5 := hS.inv_cube_le
  have h6 := hS.exp_h_sub_one_le
  constructor
  · nlinarith
  · have := mul_le_mul_of_nonneg_right h6 hH
    nlinarith

/-- The explicit constants of the endpoint-certificate injectivity theorem for the auxiliary map. -/
theorem retainedCmp_auxInj_guards {a : ℝ} (ha : |a| ≤ Real.sinh (3 * h)) :
    2 * Real.sqrt (64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ) +
        Real.sqrt ((|a| * (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) *
          retainedTrajScaleNode (N + 1) b ℓ L)) ^ 2 / (Real.exp (3 * h) - 1)) ≤ 1 / 4 ∧
      retainedOperatorConstantLogFree N h * h * (2 * retainedTrajScaleHullCov ℓ L) < 1 ∧
      |a| * (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) *
        ((2 * retainedTrajScaleHullCov ℓ L) *
          (twoStartFactor (retainedOperatorConstantLogFree N h) h
            (2 * retainedTrajScaleHullCov ℓ L) + Real.exp h)) < 1 := by
  have hh := hS.step_pos
  have hH := hS.hullCov_nonneg
  have hΛ0 := retainedOperatorConstantLogFree_nonneg N h
  obtain ⟨hk1, hk2⟩ := retainedCmp_kappa_guards hS
  have hsinh0 : 0 ≤ Real.sinh (3 * h) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hsinh6 := retainedTrajScale_sinh_le hh.le hS.three_h_le_log_two
  have ha0 := abs_nonneg a
  have hSJ : 0 ≤ 8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) := by
    have := hS.S_ge; have := hS.J_pos; have := hS.aux_scale
    positivity
  have hNode0 : 0 ≤ retainedTrajScaleNode (N + 1) b ℓ L := RetainedTrajectoryScale.node_nonneg
  have hb := hS.b_pos
  have hB : |a| * (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) *
      retainedTrajScaleNode (N + 1) b ℓ L) ≤ retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ := by
    have h8 := retainedCmp_eight_le_two_lam hS
    have h9 : 8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleNode (N + 1) b ℓ L ≤
        retainedTrajScaleCoeff (N + 1) b ℓ L Cs cρ := by
      unfold retainedTrajScaleCoeff
      exact mul_le_mul_of_nonneg_right h8 hNode0
    calc |a| * (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleNode (N + 1) b ℓ L)
        ≤ Real.sinh (3 * h) * retainedTrajScaleCoeff (N + 1) b ℓ L Cs cρ :=
          mul_le_mul ha h9 (by positivity) hsinh0
      _ ≤ _ := hS.sinh_coeff_le
  refine ⟨?_, by linarith, ?_⟩
  · refine retainedCmp_guard_of_le hS (retainedCmp_eta_le hS) ?_
    have hd := retainedCmp_delta_sq_le_h hS
    have hB0 : 0 ≤ |a| * (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) *
        retainedTrajScaleNode (N + 1) b ℓ L) := by positivity
    have hsq := pow_le_pow_left₀ hB0 hB 2
    have hexp : 3 * h ≤ Real.exp (3 * h) - 1 := by linarith [Real.add_one_le_exp (3 * h)]
    have hpos : 0 < 3 * h := by linarith
    calc (|a| * (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * retainedTrajScaleNode (N + 1) b ℓ L)) ^ 2 /
          (Real.exp (3 * h) - 1) ≤
        retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ ^ 2 / (3 * h) :=
          div_le_div₀ (sq_nonneg _) hsq hpos hexp
      _ ≤ (h / 1000000) / (3 * h) := div_le_div_of_nonneg_right hd hpos.le
      _ = 1 / 3000000 := by field_simp; norm_num
      _ ≤ 1 / 256 := by norm_num
  · have hfac := retainedCmp_twoStartFactor_le hS hΛ0 hh.le (by positivity) hk1 hS.exp_h_le_two hk2
    have hsf0 : 0 ≤ twoStartFactor (retainedOperatorConstantLogFree N h) h
        (2 * retainedTrajScaleHullCov ℓ L) :=
      twoStartFactor_nonneg hΛ0 hh.le (by positivity) (by linarith)
    have hexp2 := hS.exp_h_le_two
    have h6 : (twoStartFactor (retainedOperatorConstantLogFree N h) h
        (2 * retainedTrajScaleHullCov ℓ L) + Real.exp h) ≤ 4 := by linarith
    have hprod : (2 * retainedTrajScaleHullCov ℓ L) *
        (twoStartFactor (retainedOperatorConstantLogFree N h) h
          (2 * retainedTrajScaleHullCov ℓ L) + Real.exp h) ≤
        8 * retainedTrajScaleHullCov ℓ L := by
      have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * retainedTrajScaleHullCov ℓ L)
      linarith
    have hSJ' : (N + 1 : ℕ) * (Cs * Real.exp cρ) ≤ b / 1000000000000 := by
      have := hS.mono_le 0 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simp only [pow_zero, one_mul, pow_one] at this
      linarith
    have hhL := hS.hLhull_le
    have hb1 := hS.one_le_b
    have hHnn : 0 ≤ retainedTrajScaleHullCov ℓ L := hH
    -- |a| ≤ 6h
    have ha6 : |a| ≤ 6 * h := ha.trans hsinh6
    have : |a| * (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) *
        ((2 * retainedTrajScaleHullCov ℓ L) *
          (twoStartFactor (retainedOperatorConstantLogFree N h) h
            (2 * retainedTrajScaleHullCov ℓ L) + Real.exp h)) ≤
        (6 * h) * (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) * (8 * retainedTrajScaleHullCov ℓ L) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ha6 hSJ) hprod (by positivity) (by positivity)
    refine this.trans_lt ?_
    have e : (6 * h) * (8 * Cs * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) * (8 * retainedTrajScaleHullCov ℓ L) =
        384 * (((N + 1 : ℕ) : ℝ) * (Cs * Real.exp cρ)) * (h * retainedTrajScaleHullCov ℓ L) := by ring
    rw [e]
    have hinv : h * retainedTrajScaleHullCov ℓ L ≤ 1 / b ^ 3 := hhL
    have hb3 : 1 / b ^ 3 ≤ 1 / b := by
      apply one_div_le_one_div_of_le hb
      exact le_self_pow₀ hb1 (by norm_num)
    have hSJ0 : 0 ≤ ((N + 1 : ℕ) : ℝ) * (Cs * Real.exp cρ) := by
      have := hS.S_ge; have := hS.J_pos; positivity
    calc 384 * (((N + 1 : ℕ) : ℝ) * (Cs * Real.exp cρ)) * (h * retainedTrajScaleHullCov ℓ L)
        ≤ 384 * (b / 1000000000000) * (1 / b) := by
          have hh0 : 0 ≤ h * retainedTrajScaleHullCov ℓ L := by positivity
          calc _ ≤ 384 * (b / 1000000000000) * (h * retainedTrajScaleHullCov ℓ L) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSJ' (by norm_num)) hh0
            _ ≤ _ := mul_le_mul_of_nonneg_left (hinv.trans hb3) (by positivity)
      _ = 384 / 1000000000000 := by field_simp
      _ < 1 := by norm_num


/-- The explicit constants of the endpoint-certificate injectivity theorem for the candidate values
`Z^{[k+2]}_{s+τ}`, `0 < τ ≤ h`. -/
theorem retainedCmp_candInj_guards {τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) :
    2 * Real.sqrt (64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ) +
        Real.sqrt ((retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L * τ) ^ 2 /
          (Real.exp τ - 1)) ≤ 1 / 4 ∧
      retainedOperatorConstantLogFree N h * τ * (2 * retainedTrajScaleHullCov ℓ L) *
        (twoStartFactor (retainedOperatorConstantLogFree N h) h
          (2 * retainedTrajScaleHullCov ℓ L) + Real.exp h) < 1 := by
  have hh := hS.step_pos
  have hH := hS.hullCov_nonneg
  have hΛ0 := retainedOperatorConstantLogFree_nonneg N h
  have hΛ := retainedCmp_logFree_le_kop hS
  obtain ⟨hk1, hk2⟩ := retainedCmp_kappa_guards hS
  have hNode0 : 0 ≤ retainedTrajScaleNode (N + 1) b ℓ L := RetainedTrajectoryScale.node_nonneg
  refine ⟨retainedCmp_guard_of_le hS (retainedCmp_eta_le hS) ?_, ?_⟩
  · have hd := retainedCmp_delta_sq_le_h hS
    have hKop0 := (RetainedTrajectoryScale.Kop_nonneg (J := N + 1) (h := h))
    have hexp : τ ≤ Real.exp τ - 1 := by linarith [Real.add_one_le_exp τ]
    have hcd := hS.cand_disp_le_delta
    have hB0 : 0 ≤ retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L * τ :=
      by positivity
    have hB : retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L * τ ≤
        retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ := by
      refine le_trans ?_ hcd
      calc retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L * τ
          ≤ retainedTrajScaleKop (N + 1) h * retainedTrajScaleNode (N + 1) b ℓ L * h :=
            mul_le_mul (mul_le_mul_of_nonneg_right hΛ hNode0) hτh hτ.le
              (mul_nonneg hKop0 hNode0)
        _ = _ := by ring
    have hsq := pow_le_pow_left₀ hB0 hB 2
    -- `(Λ Node τ)² / (e^τ − 1) ≤ (Λ Node τ)² / τ ≤ (Λ Node)² h`: use the displacement bound
    -- `Kop Node h ≤ δ`, i.e. `(Λ Node τ)² ≤ δ²`, together with `τ ≥ ...`; the quotient needs `τ`
    -- in the denominator, so use `(Λ Node τ)²/τ = (Λ Node)² τ ≤ (Kop Node)² h = (Kop Node h)²/h`.
    have hΛN : 0 ≤ retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L := by
      positivity
    calc (retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L * τ) ^ 2 /
          (Real.exp τ - 1)
        ≤ (retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L * τ) ^ 2 / τ :=
          div_le_div_of_nonneg_left (sq_nonneg _) hτ hexp
      _ = (retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L) ^ 2 * τ := by
          field_simp
      _ ≤ (retainedTrajScaleKop (N + 1) h * retainedTrajScaleNode (N + 1) b ℓ L) ^ 2 * h := by
          have h1 : retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L ≤
              retainedTrajScaleKop (N + 1) h * retainedTrajScaleNode (N + 1) b ℓ L :=
            mul_le_mul_of_nonneg_right hΛ hNode0
          exact mul_le_mul (pow_le_pow_left₀ hΛN h1 2) hτh hτ.le (by positivity)
      _ = (retainedTrajScaleKop (N + 1) h * h * retainedTrajScaleNode (N + 1) b ℓ L) ^ 2 / h := by
          field_simp
      _ ≤ retainedTrajScaleDelta (N + 1) b ℓ h L Cs cρ ^ 2 / h := by
          apply div_le_div_of_nonneg_right _ hh.le
          exact pow_le_pow_left₀ (by positivity) hcd 2
      _ ≤ (h / 1000000) / h := div_le_div_of_nonneg_right hd hh.le
      _ = 1 / 1000000 := by field_simp
      _ ≤ 1 / 256 := by norm_num
  · have hfac := retainedCmp_twoStartFactor_le hS hΛ0 hh.le (by positivity) hk1 hS.exp_h_le_two hk2
    have hsf0 : 0 ≤ twoStartFactor (retainedOperatorConstantLogFree N h) h
        (2 * retainedTrajScaleHullCov ℓ L) :=
      twoStartFactor_nonneg hΛ0 hh.le (by positivity) (by linarith)
    have hexp2 := hS.exp_h_le_two
    have h6 : (twoStartFactor (retainedOperatorConstantLogFree N h) h
        (2 * retainedTrajScaleHullCov ℓ L) + Real.exp h) ≤ 4 := by linarith
    have h7 : retainedOperatorConstantLogFree N h * τ * (2 * retainedTrajScaleHullCov ℓ L) ≤
        retainedOperatorConstantLogFree N h * h * (2 * retainedTrajScaleHullCov ℓ L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτh hΛ0) (by positivity)
    have h8 : 0 ≤ retainedOperatorConstantLogFree N h * τ * (2 * retainedTrajScaleHullCov ℓ L) := by
      positivity
    calc retainedOperatorConstantLogFree N h * τ * (2 * retainedTrajScaleHullCov ℓ L) *
          (twoStartFactor (retainedOperatorConstantLogFree N h) h
            (2 * retainedTrajScaleHullCov ℓ L) + Real.exp h)
        ≤ (1 / 8) * 4 := mul_le_mul (h7.trans hk1) h6 (by linarith [Real.exp_pos h]) (by norm_num)
      _ < 1 := by norm_num

end Guards


section Injectivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {hN : 0 < N} {s : ℝ} {x : Fin (M + 1) → ℝ} {k : ℕ}
variable (hm : RetainedMeshHyp s h x) (hS : RetainedTrajectoryScale (N + 1) b d1 h L ℓ Cs cρ)
  (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)

include hm hS hc1

/-- **Injectivity of the new auxiliary maps on the good set** (`prop:approximate-exact-counterpart`(a),
auxiliary points and equal-time test segments; `app:scaled-coefficients-injectivity`).  For the next
update `k + 1`, every `a` with `|a| ≤ ω_{u₊} = sinh(3h)` (`a = ±ω_{u₊}`, or `±θ ω_{u₊}`, `0 ≤ θ ≤ 1`, on
the segments), the map `z ↦ Z^E(u₊)(z) + a β_g(z)` is injective on `{z | RetainedCmpCertified … z k …}`.

No chord bound of `lem:trajectory-neighborhood`(c) is used or assumed: the endpoint-certificate form
`retainedCmp_injOn_retainedAuxMap_rhoJ_of_endpoint_certificates` derives the Hellinger budget of two
colliding starting points from the collision itself, from the covariance bounds `|C|_F ≤ L_hull` and the
own-start Hellinger budgets `η = 64 C(2) Q` of the rows `Z^{[0]}, …, Z^{[k+1]}` (each hypothesis is
pointwise in `z`, supplied by `RetainedCmpCertified`). -/
theorem retainedCmp_injOn_nextAuxMap (hp : MemLp id 2 prior) {a : ℝ} (ha : |a| ≤ Real.sinh (3 * h))
    (i : Fin M) (r : Fin (N + 1)) :
    Set.InjOn (retainedCmpAuxMap prior hN s x (3 * h) a Cs (rhoJ cρ (N + 1)) (k + 1) i r)
      (retainedCmpGood prior hN s h Cs cρ x k b d1 L ℓ) := by
  have hh := hS.step_pos
  obtain ⟨hg1, hg2, hg3⟩ := retainedCmp_auxInj_guards hS ha
  refine retainedCmp_injOn_retainedAuxMap_rhoJ_of_endpoint_certificates prior hm hp
    (by linarith [hS.aux_scale]) hS.rho_nonneg hh.le hS.hullCov_nonneg (by linarith) (k + 2) (k + 1)
    (by omega) i r (L := retainedTrajScaleHullCov ℓ L)
    (η := 64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ)
    (B := retainedTrajScaleNode (N + 1) b ℓ L) ?_ ?_ ?_ ?_ hg1 hg2 hg3
  · intro z hz
    exact (hz.start_cov prior hm).trans (retainedCmp_ellL_le_hullCov hS)
  · intro z hz j hj p
    exact (retainedCmp_row prior hm hS hc1 hz (r := j) (by omega) p.1 p.2).cov
  · intro z hz j hj p
    exact (retainedCmp_row prior hm hS hc1 hz (r := j) (by omega) p.1 p.2).hellinger
  · intro z hz k' _ j
    exact retainedCmp_nodeField_norm_le prior hm hS hc1 hz (r := k + 1) le_rfl k' j

/-- The segment of an equal-time test, `Z^E(u₊) + θσω_{u₊} β_g`, `0 ≤ θ ≤ 1`, `|σ| ≤ 1`
(`retainedCmpAuxSegment`, with `ω_{u₊} = sinh(3h)`). -/
theorem retainedCmp_injOn_nextAuxSegment (hp : MemLp id 2 prior) {σ θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hσ : |σ| ≤ 1) (i : Fin M) (r : Fin (N + 1)) :
    Set.InjOn (retainedCmpAuxSegment prior hN s x (3 * h) σ (Real.sinh (3 * h)) θ Cs
      (rhoJ cρ (N + 1)) (k + 1) i r) (retainedCmpGood prior hN s h Cs cρ x k b d1 L ℓ) := by
  have hh := hS.step_pos
  have hsinh0 : 0 ≤ Real.sinh (3 * h) := Real.sinh_nonneg_iff.mpr (by linarith)
  have ha : |θ * (σ * Real.sinh (3 * h))| ≤ Real.sinh (3 * h) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hθ.1, abs_of_nonneg hsinh0]
    have h1 : |σ| * Real.sinh (3 * h) ≤ 1 * Real.sinh (3 * h) :=
      mul_le_mul_of_nonneg_right hσ hsinh0
    calc θ * (|σ| * Real.sinh (3 * h)) ≤ 1 * (1 * Real.sinh (3 * h)) :=
          mul_le_mul hθ.2 h1 (mul_nonneg (abs_nonneg σ) hsinh0) zero_le_one
      _ = _ := by ring
  exact retainedCmp_injOn_nextAuxMap prior hm hS hc1 hp ha i r

/-- **Injectivity of the candidate map** `z ↦ Z^{[k+2]}_{s+τ}(z)`, `0 < τ ≤ h`, on the good set
(`prop:approximate-exact-counterpart`(a), candidate values).  Same mechanism as for the auxiliary points:
endpoint certificates on the rows `Z^{[0]}, …, Z^{[k+1]}` and the displacement bound
`|Z^{[k+2]}_{s+τ} − Z^E(s+τ)| ≤ Λ_lf Node τ`. -/
theorem retainedCmp_injOn_nextCandidate (hp : MemLp id 2 prior) {τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) :
    Set.InjOn (retainedCmpPicard prior hN s x (k + 2) (s + τ))
      (retainedCmpGood prior hN s h Cs cρ x k b d1 L ℓ) := by
  have hh := hS.step_pos
  obtain ⟨hg1, hg2⟩ := retainedCmp_candInj_guards hS hτ hτh
  refine retainedCmp_injOn_retainedPicard_of_endpoint_certificates prior hm hp (k + 2) (k + 2)
    le_rfl hS.hullCov_nonneg hτ hτh (L := retainedTrajScaleHullCov ℓ L)
    (η := 64 * interpolationRemainderConstant 2 * retainedTrajScaleQ (N + 1) b ℓ)
    (Bτ := retainedOperatorConstantLogFree N h * retainedTrajScaleNode (N + 1) b ℓ L * τ)
    ?_ ?_ ?_ ?_ hg1 ?_ hg2
  · intro z hz
    exact (hz.start_cov prior hm).trans (retainedCmp_ellL_le_hullCov hS)
  · intro z hz j hj p
    exact (retainedCmp_row prior hm hS hc1 hz (r := j) (by omega) p.1 p.2).cov
  · intro z hz j hj p
    exact (retainedCmp_row prior hm hS hc1 hz (r := j) (by omega) p.1 p.2).hellinger
  · intro z hz
    have hmem : s + τ ∈ Icc s (s + h) := ⟨by linarith, by linarith⟩
    have := retainedCmp_perturbation_succ_norm_le prior hm hS hc1 hz (r := k + 1) le_rfl hmem
    simpa using this
  · have := (retainedCmp_kappa_guards hS).1
    linarith

end Injectivity

end SqrtDiffusion.RetainedComparison
