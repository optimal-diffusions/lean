import SqrtDiffusion.Predictor.PicardJacobianFinite
import SqrtDiffusion.Predictor.FrobeniusTransport

noncomputable section
namespace SqrtDiffusion.Predictor

theorem hs_picardJacobian_sub_euler_le
    {d α : Type*} [Fintype d] [DecidableEq d] [Fintype α]
    (node : α → ℝ) (coeff : α → ℝ → ℝ)
    (s h : ℝ) (z : EuclideanSpace ℝ d)
    (F : ℝ → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (C : ℝ → EuclideanSpace ℝ d →
      EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
    (K : ℕ)
    {Λop ΛF Lop LF : ℝ}
    (hh : 0 ≤ h)
    (hΛop : 0 ≤ Λop) (hΛF : 0 ≤ ΛF)
    (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hnode : ∀ p, node p ∈ Set.Icc s (s + h))
    (hUop : ∀ (A : α →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B → (∀ p, ‖A p‖ ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          ‖linOp coeff A u‖ ≤ Λop * B * (u - s))
    (hUF : ∀ (A : α →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B →
        (∀ p, Real.sqrt (Posterior.clmFrobeniusSq (A p)) ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          Real.sqrt (Posterior.clmFrobeniusSq (linOp coeff A u))
            ≤ ΛF * B * (u - s))
    (hCsop : ‖C s z‖ ≤ Lop)
    (hCsF : Real.sqrt (Posterior.clmFrobeniusSq (C s z)) ≤ LF)
    (hCop : ∀ r < K, ∀ p,
      ‖C (node p)
        (nodalPicard node (linOp coeff) s z (F s z) F r (node p))‖
        ≤ Lop)
    (hCF : ∀ r < K, ∀ p,
      Real.sqrt (Posterior.clmFrobeniusSq
        (C (node p)
          (nodalPicard node (linOp coeff) s z (F s z) F r (node p))))
        ≤ LF)
    (hκ : Λop * h * Lop < 1)
    (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Set.Icc s (s + h)) :
    Real.sqrt (Posterior.clmFrobeniusSq
      (picardJacobian node coeff s z F C k u -
        (1 + (Real.exp (u - s) - 1) • C s z))) ≤
      ΛF * (u - s) * LF *
        (1 +
          ((Real.exp h - 1) * Lop +
            Λop * h * Lop * (1 + Real.exp h)) /
              (1 - Λop * h * Lop) +
          Real.exp h) := by
  let D := ((Real.exp h - 1) * Lop + Λop * h * Lop * (1 + Real.exp h)) /
    (1 - Λop * h * Lop)
  have hD : 0 ≤ D := by
    have he : 0 ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
    dsimp [D]
    exact div_nonneg (add_nonneg (mul_nonneg he hLop)
      (mul_nonneg (mul_nonneg (mul_nonneg hΛop hh) hLop) (by positivity))) (by linarith)
  have he : 0 ≤ Real.exp h := (Real.exp_pos h).le
  have hu0 : 0 ≤ u - s := sub_nonneg.mpr hu.1
  cases k with
  | zero =>
    simp only [picardJacobian, sub_self]
    have hz : Posterior.clmFrobeniusSq (0 : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d) = 0 := by
      simp [Posterior.clmFrobeniusSq_eq_sum]
    rw [hz, Real.sqrt_zero]
    change 0 ≤ ΛF * (u - s) * LF * (1 + D + Real.exp h)
    positivity
  | succ k =>
    have hJ : ∀ p, ‖picardJacobian node coeff s z F C k (node p)‖ ≤ 1 + D := by
      intro p
      have hb := norm_picardJacobian_sub_one_le_finite node coeff s h z F C
        hh hΛop hLop hnode hUop hCsop K hCop hκ k (by omega) (node p) (hnode p)
      calc
        _ = ‖(picardJacobian node coeff s z F C k (node p) - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖picardJacobian node coeff s z F C k (node p) - 1‖ + ‖(1 : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)‖ := norm_add_le _ _
        _ ≤ D + 1 := add_le_add hb ContinuousLinearMap.norm_id_le
        _ = 1 + D := by ring
    have hnodal : ∀ p, Real.sqrt (Posterior.clmFrobeniusSq
        ((C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))).comp
          (picardJacobian node coeff s z F C k (node p)) -
            Real.exp (node p - s) • C s z)) ≤ LF * (1 + D + Real.exp h) := by
      intro p
      have hc := hCF k (by omega) p
      have hexp : Real.exp (node p - s) ≤ Real.exp h :=
        Real.exp_le_exp.mpr (by linarith [(hnode p).2])
      calc
        _ ≤ Real.sqrt (Posterior.clmFrobeniusSq
            ((C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))).comp
            (picardJacobian node coeff s z F C k (node p)))) +
            Real.sqrt (Posterior.clmFrobeniusSq (Real.exp (node p - s) • C s z)) :=
          sqrt_clmFrobeniusSq_sub_le _ _
        _ ≤ (LF * (1 + D)) + Real.exp h * LF := add_le_add
          ((sqrt_clmFrobeniusSq_comp_le _ _).trans
            (mul_le_mul hc (hJ p) (norm_nonneg _) hLF))
          (by rw [sqrt_clmFrobeniusSq_smul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul hexp hCsF (Real.sqrt_nonneg _) he)
        _ = LF * (1 + D + Real.exp h) := by ring
    have hb : 0 ≤ LF * (1 + D + Real.exp h) := by positivity
    have hop := hUF _ _ hb hnodal u hu
    have hid : picardJacobian node coeff s z F C (k + 1) u -
        (1 + (Real.exp (u - s) - 1) • C s z) =
        linOp coeff (fun p =>
          (C (node p) (nodalPicard node (linOp coeff) s z (F s z) F k (node p))).comp
            (picardJacobian node coeff s z F C k (node p)) -
            Real.exp (node p - s) • C s z) u := by
      simp only [picardJacobian]; abel
    rw [hid]
    change _ ≤ ΛF * (u - s) * LF * (1 + D + Real.exp h)
    convert hop using 1; ring


theorem hs_picardJacobian_sub_euler_le_uniform
    {d α : Type*} [Fintype d] [DecidableEq d] [Fintype α]
    (node : α → ℝ) (coeff : α → ℝ → ℝ)
    (s h : ℝ) (z : EuclideanSpace ℝ d)
    (F : ℝ → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (C : ℝ → EuclideanSpace ℝ d →
      EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
    (K : ℕ)
    {Λop ΛF Lop LF : ℝ}
    (hh : 0 ≤ h)
    (hΛop : 0 ≤ Λop) (hΛF : 0 ≤ ΛF)
    (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hnode : ∀ p, node p ∈ Set.Icc s (s + h))
    (hUop : ∀ (A : α →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B → (∀ p, ‖A p‖ ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          ‖linOp coeff A u‖ ≤ Λop * B * (u - s))
    (hUF : ∀ (A : α →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B →
        (∀ p, Real.sqrt (Posterior.clmFrobeniusSq (A p)) ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          Real.sqrt (Posterior.clmFrobeniusSq (linOp coeff A u))
            ≤ ΛF * B * (u - s))
    (hCsop : ‖C s z‖ ≤ Lop)
    (hCsF : Real.sqrt (Posterior.clmFrobeniusSq (C s z)) ≤ LF)
    (hCop : ∀ r < K, ∀ p,
      ‖C (node p)
        (nodalPicard node (linOp coeff) s z (F s z) F r (node p))‖
        ≤ Lop)
    (hCF : ∀ r < K, ∀ p,
      Real.sqrt (Posterior.clmFrobeniusSq
        (C (node p)
          (nodalPicard node (linOp coeff) s z (F s z) F r (node p))))
        ≤ LF)
    (hκ : Λop * h * Lop < 1)
    (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Set.Icc s (s + h)) :
    Real.sqrt (Posterior.clmFrobeniusSq
      (picardJacobian node coeff s z F C k u -
        (1 + (Real.exp (u - s) - 1) • C s z))) ≤
      ΛF * h * LF *
        (1 +
          ((Real.exp h - 1) * Lop +
            Λop * h * Lop * (1 + Real.exp h)) /
              (1 - Λop * h * Lop) +
          Real.exp h) := by
  have hb := hs_picardJacobian_sub_euler_le node coeff s h z F C K hh hΛop hΛF hLop hLF hnode hUop hUF hCsop hCsF hCop hCF hκ k hk u hu
  refine hb.trans ?_
  have hD : 0 ≤ ((Real.exp h - 1) * Lop + Λop * h * Lop * (1 + Real.exp h)) /
      (1 - Λop * h * Lop) := by
    have he : 0 ≤ Real.exp h - 1 := by linarith [Real.add_one_le_exp h]
    positivity
  gcongr
  linarith [hu.2]


theorem clmFrobeniusSq_picardJacobian_sub_euler_le_quarter
    {d α : Type*} [Fintype d] [DecidableEq d] [Fintype α]
    (node : α → ℝ) (coeff : α → ℝ → ℝ)
    (s h : ℝ) (z : EuclideanSpace ℝ d)
    (F : ℝ → EuclideanSpace ℝ d → EuclideanSpace ℝ d)
    (C : ℝ → EuclideanSpace ℝ d →
      EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
    (K : ℕ)
    {Λop ΛF Lop LF : ℝ}
    (hh : 0 ≤ h)
    (hΛop : 0 ≤ Λop) (hΛF : 0 ≤ ΛF)
    (hLop : 0 ≤ Lop) (hLF : 0 ≤ LF)
    (hnode : ∀ p, node p ∈ Set.Icc s (s + h))
    (hUop : ∀ (A : α →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B → (∀ p, ‖A p‖ ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          ‖linOp coeff A u‖ ≤ Λop * B * (u - s))
    (hUF : ∀ (A : α →
        EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)
        (B : ℝ), 0 ≤ B →
        (∀ p, Real.sqrt (Posterior.clmFrobeniusSq (A p)) ≤ B) →
        ∀ u ∈ Set.Icc s (s + h),
          Real.sqrt (Posterior.clmFrobeniusSq (linOp coeff A u))
            ≤ ΛF * B * (u - s))
    (hCsop : ‖C s z‖ ≤ Lop)
    (hCsF : Real.sqrt (Posterior.clmFrobeniusSq (C s z)) ≤ LF)
    (hCop : ∀ r < K, ∀ p,
      ‖C (node p)
        (nodalPicard node (linOp coeff) s z (F s z) F r (node p))‖
        ≤ Lop)
    (hCF : ∀ r < K, ∀ p,
      Real.sqrt (Posterior.clmFrobeniusSq
        (C (node p)
          (nodalPicard node (linOp coeff) s z (F s z) F r (node p))))
        ≤ LF)
    (hκ : Λop * h * Lop < 1)
    (k : ℕ) (hk : k ≤ K) (u : ℝ)
    (hu : u ∈ Set.Icc s (s + h))
    (hmargin : ΛF * h * LF * (1 + ((Real.exp h - 1) * Lop + Λop * h * Lop * (1 + Real.exp h)) / (1 - Λop * h * Lop) + Real.exp h) ≤ 1 / 2) :
    Posterior.clmFrobeniusSq
      (picardJacobian node coeff s z F C k u -
        (1 + (Real.exp (u - s) - 1) • C s z)) ≤ 1 / 4 := by
  have hb := (hs_picardJacobian_sub_euler_le_uniform node coeff s h z F C K hh hΛop hΛF hLop hLF hnode hUop hUF hCsop hCsF hCop hCF hκ k hk u hu).trans hmargin
  have hn := Real.sqrt_nonneg (Posterior.clmFrobeniusSq
      (picardJacobian node coeff s z F C k u - (1 + (Real.exp (u-s)-1) • C s z)))
  have hs := Real.sq_sqrt (Posterior.frobeniusSq_nonneg (Posterior.clmMatrix
      (picardJacobian node coeff s z F C k u - (1 + (Real.exp (u-s)-1) • C s z))))
  change Real.sqrt (Posterior.clmFrobeniusSq _) ^ 2 = Posterior.clmFrobeniusSq _ at hs
  nlinarith

end SqrtDiffusion.Predictor
