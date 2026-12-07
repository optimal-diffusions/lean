import SqrtDiffusion.Predictor.PicardJacobian

noncomputable section
open Set
namespace SqrtDiffusion.Predictor
variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-horizon variant: only covariance rows below K are required. -/
theorem norm_picardJacobian_sub_one_le_finite (node : ι → ℝ) (coeff : ι → ℝ → ℝ) (s h : ℝ) (z : E)
    (F : ℝ → E → E) (C : ℝ → E → E →L[ℝ] E) {Λ L : ℝ} (hh : 0 ≤ h) (hΛ0 : 0 ≤ Λ) (hL : 0 ≤ L)
    (hnode : ∀ p, node p ∈ Icc s (s + h))
    (hΛ : ∀ (v : ι → (E →L[ℝ] E)) (B : ℝ), 0 ≤ B → (∀ p, ‖v p‖ ≤ B) →
      ∀ u ∈ Icc s (s + h), ‖linOp coeff v u‖ ≤ Λ * B * (u - s))
    (hCs : ‖C s z‖ ≤ L)
    (K : ℕ) (hC : ∀ k < K, ∀ p, ‖C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))‖ ≤ L)
    (hκ : Λ * h * L < 1) (k : ℕ) (hk : k ≤ K) :
    ∀ u ∈ Icc s (s + h), ‖picardJacobian node coeff s z F C k u - 1‖ ≤
      ((Real.exp h - 1) * L + Λ * h * L * (1 + Real.exp h)) / (1 - Λ * h * L) := by
  set κ := Λ * h * L with hκdef
  set c := (Real.exp h - 1) * L + Λ * h * L * (1 + Real.exp h) with hc
  have hκ0 : 0 ≤ κ := mul_nonneg (mul_nonneg hΛ0 hh) hL
  have hpos : 0 < 1 - κ := by linarith
  have hexp1 : 0 ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
  have hexp_u : ∀ u ∈ Icc s (s + h), Real.exp (u - s) ≤ Real.exp h := fun u hu =>
    Real.exp_le_exp.mpr (by linarith [hu.2])
  have hexp_u1 : ∀ u ∈ Icc s (s + h), 0 ≤ Real.exp (u - s) - 1 := fun u hu => by
    have : 0 ≤ u - s := by linarith [hu.1]
    linarith [Real.add_one_le_exp (u - s)]
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Λ * h * L * (1 + Real.exp h) := by
      have := Real.exp_pos h
      positivity
    have : 0 ≤ (Real.exp h - 1) * L := mul_nonneg hexp1 hL
    linarith
  -- the Euler part
  have hEul : ∀ u ∈ Icc s (s + h),
      ‖(Real.exp (u - s) - 1) • C s z‖ ≤ (Real.exp h - 1) * L := fun u hu => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hexp_u1 u hu)]
    exact mul_le_mul (by linarith [hexp_u u hu]) hCs (norm_nonneg _) hexp1
  induction k with
  | zero =>
    intro u hu
    have : picardJacobian node coeff s z F C 0 u - 1 = (Real.exp (u - s) - 1) • C s z := by
      simp [picardJacobian]
    rw [this]
    refine (hEul u hu).trans ?_
    rw [le_div_iff₀ hpos]
    have : 0 ≤ (Real.exp h - 1) * L * κ := mul_nonneg (mul_nonneg hexp1 hL) hκ0
    nlinarith [mul_nonneg (mul_nonneg hΛ0 hh) hL, mul_nonneg (mul_nonneg (mul_nonneg hΛ0 hh) hL)
      (Real.exp_pos h).le]
  | succ k ih =>
    intro u hu
    set D := c / (1 - κ) with hD
    have hnodeB : ∀ p, ‖(C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))).comp
        (picardJacobian node coeff s z F C k (node p)) - Real.exp (node p - s) • C s z‖ ≤
        L * (1 + D) + Real.exp h * L := by
      intro p
      have hj : ‖picardJacobian node coeff s z F C k (node p)‖ ≤ 1 + D := by
        have h1 := ih (by omega) (node p) (hnode p)
        calc ‖picardJacobian node coeff s z F C k (node p)‖
            = ‖(picardJacobian node coeff s z F C k (node p) - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ ‖picardJacobian node coeff s z F C k (node p) - 1‖ + ‖(1 : E →L[ℝ] E)‖ :=
              norm_add_le _ _
          _ ≤ D + 1 := add_le_add h1 ContinuousLinearMap.norm_id_le
          _ = 1 + D := by ring
      have hD0 : 0 ≤ D := div_nonneg hc0 hpos.le
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hC k (by omega) p) hj (norm_nonneg _) hL)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hexp_u _ (hnode p)) hCs (norm_nonneg _) (Real.exp_pos h).le
    have hB0 : 0 ≤ L * (1 + D) + Real.exp h * L := by
      have hD0 : 0 ≤ D := div_nonneg hc0 hpos.le
      have := Real.exp_pos h
      positivity
    have hop := hΛ _ _ hB0 hnodeB u hu
    have hid : picardJacobian node coeff s z F C (k + 1) u - 1 = (Real.exp (u - s) - 1) • C s z +
        linOp coeff (fun p => (C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))).comp
          (picardJacobian node coeff s z F C k (node p)) - Real.exp (node p - s) • C s z) u := by
      simp only [picardJacobian]; abel
    rw [hid]
    have hus : u - s ≤ h := by linarith [hu.2]
    have hus0 : 0 ≤ u - s := by linarith [hu.1]
    have hD0 : 0 ≤ D := div_nonneg hc0 hpos.le
    refine (norm_add_le _ _).trans ((add_le_add (hEul u hu) hop).trans ?_)
    have hBnn : 0 ≤ Λ * (L * (1 + D) + Real.exp h * L) :=
      mul_nonneg hΛ0 hB0
    have h1 : Λ * (L * (1 + D) + Real.exp h * L) * (u - s) ≤
        Λ * (L * (1 + D) + Real.exp h * L) * h := mul_le_mul_of_nonneg_left hus hBnn
    have h2 : (Real.exp h - 1) * L + Λ * (L * (1 + D) + Real.exp h * L) * h = c + κ * D := by
      simp only [hc, hκdef]; ring
    have h3 : c + κ * D = D := by
      rw [hD]; field_simp; ring
    linarith

end SqrtDiffusion.Predictor
