import DiffusionLower.Cloud.Barrier
import SqrtDiffusion.Channel.GaussianNormSquareMGF

/-!
# The Gaussian potential and its barrier perturbations

Source: `main_lower.tex`, Lemma `lem:reference-posterior`.

`gaussPotential c σ y = ‖y - c‖²/(2σ²)` is the potential of `N(c, σ² I)`.  Its
Hessian is the constant form `σ^{-2}‖v‖²`, so adding any nonnegative multiple of
the convex `ballBarrier` keeps the curvature lower bound `σ^{-2}` while leaving
the upper bound finite.  Every member of the resulting family is therefore an
`IsRegularPotential` with the *same* lower bound, which is what makes the
`k → ∞` limit of the convex-domain argument work.
-/

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace DiffusionLower.Cloud

variable {m : ℕ}

/-! ### Second derivatives of sums -/

/-- The Hessian quadratic form of `f + k • g`. -/
theorem secondFDeriv_add_const_mul
    {f g : Euc m → ℝ} {F' G' : Euc m →L[ℝ] (Euc m →L[ℝ] ℝ)} {y : Euc m} {k : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hF : HasFDerivAt (fderiv ℝ f) F' y) (hG : HasFDerivAt (fderiv ℝ g) G' y) (v : Euc m) :
    fderiv ℝ (fderiv ℝ (fun z => f z + k * g z)) y v v
      = fderiv ℝ (fderiv ℝ f) y v v + k * fderiv ℝ (fderiv ℝ g) y v v := by
  have hfd : fderiv ℝ (fun z => f z + k * g z)
      = fun z => fderiv ℝ f z + k • fderiv ℝ g z := by
    funext z
    exact ((hf z).hasFDerivAt.add (((hg z).hasFDerivAt).const_mul k)).fderiv
  have hsum : HasFDerivAt (fun z => fderiv ℝ f z + k • fderiv ℝ g z) (F' + k • G') y :=
    hF.add (hG.const_smul k)
  rw [hfd, hsum.fderiv, hF.fderiv, hG.fderiv]
  simp

/-! ### The Gaussian potential -/

/-- The potential of `N(c, σ² I)`. -/
noncomputable def gaussPotential (c : Euc m) (σ : ℝ) (y : Euc m) : ℝ :=
  (2 * σ ^ 2)⁻¹ * ‖y - c‖ ^ 2

theorem contDiff_gaussPotential (c : Euc m) (σ : ℝ) :
    ContDiff ℝ ∞ (gaussPotential c σ) :=
  contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))

theorem hasFDerivAt_gaussPotential {σ : ℝ} (hσ : σ ≠ 0) (c y : Euc m) :
    HasFDerivAt (gaussPotential c σ) ((σ ^ 2)⁻¹ • innerCLM m (y - c)) y := by
  have hbase : HasFDerivAt (fun z : Euc m => ‖z - c‖ ^ 2)
      ((2 : ℝ) • innerCLM m (y - c)) y := by
    have h := (hasStrictFDerivAt_norm_sq (y - c)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const c)
    refine h.congr_fderiv ?_
    ext v
    have hsl : ∀ a b : Euc m, (innerSL ℝ a) b = ⟪a, b⟫ := fun _ _ => rfl
    simp [innerCLM, two_smul, hsl]
  have h := hbase.const_mul ((2 * σ ^ 2)⁻¹)
  refine h.congr_fderiv ?_
  ext v
  have hσ2 : (σ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  simp
  field_simp

theorem differentiable_gaussPotential {σ : ℝ} (hσ : σ ≠ 0) (c : Euc m) :
    Differentiable ℝ (gaussPotential c σ) :=
  fun y => (hasFDerivAt_gaussPotential hσ c y).differentiableAt

theorem fderiv_gaussPotential {σ : ℝ} (hσ : σ ≠ 0) (c y : Euc m) :
    fderiv ℝ (gaussPotential c σ) y = (σ ^ 2)⁻¹ • innerCLM m (y - c) :=
  (hasFDerivAt_gaussPotential hσ c y).fderiv

theorem hasFDerivAt_fderiv_gaussPotential {σ : ℝ} (hσ : σ ≠ 0) (c y : Euc m) :
    HasFDerivAt (fderiv ℝ (gaussPotential c σ)) ((σ ^ 2)⁻¹ • innerCLM m) y := by
  have hfun : fderiv ℝ (gaussPotential c σ)
      = fun z : Euc m => (σ ^ 2)⁻¹ • innerCLM m (z - c) := by
    funext z; exact fderiv_gaussPotential hσ c z
  rw [hfun]
  have hlin : HasFDerivAt (fun z : Euc m => innerCLM m (z - c)) (innerCLM m) y := by
    have h := (ContinuousLinearMap.hasFDerivAt (innerCLM m)).comp y
      ((hasFDerivAt_id y).sub_const c)
    refine h.congr_fderiv ?_
    ext v
    simp
  exact hlin.const_smul ((σ ^ 2)⁻¹)

theorem secondFDeriv_gaussPotential {σ : ℝ} (hσ : σ ≠ 0) (c y v : Euc m) :
    fderiv ℝ (fderiv ℝ (gaussPotential c σ)) y v v = (σ ^ 2)⁻¹ * ‖v‖ ^ 2 := by
  rw [(hasFDerivAt_fderiv_gaussPotential hσ c y).fderiv]
  simp only [smul_apply, innerCLM_apply, smul_eq_mul]
  rw [real_inner_self_eq_norm_sq]

theorem integrable_exp_neg_gaussPotential {σ : ℝ} (hσ : 0 < σ) (c : Euc m) :
    Integrable (fun y : Euc m => Real.exp (-gaussPotential c σ y)) := by
  have hb : (0 : ℝ) < (2 * σ ^ 2)⁻¹ := by positivity
  have h := SqrtDiffusion.Channel.integrable_exp_neg_norm_sq (ι := Fin m) _ hb
  have h' := h.comp_sub_right c
  refine h'.congr ?_
  filter_upwards with y
  rw [gaussPotential]
  congr 1
  ring

/-! ### The barrier perturbations -/

/-- `V₀ + k · ballBarrier R`: the Gaussian potential pushed up outside the ball. -/
noncomputable def barrierPotential (c : Euc m) (σ R k : ℝ) (y : Euc m) : ℝ :=
  gaussPotential c σ y + k * ballBarrier R y

theorem contDiff_barrierPotential (c : Euc m) (σ R k : ℝ) :
    ContDiff ℝ ∞ (barrierPotential c σ R k) :=
  (contDiff_gaussPotential c σ).add (contDiff_const.mul (contDiff_ballBarrier R))

theorem secondFDeriv_barrierPotential {σ : ℝ} (hσ : σ ≠ 0) (c : Euc m) (R k : ℝ)
    (y v : Euc m) :
    fderiv ℝ (fderiv ℝ (barrierPotential c σ R k)) y v v
      = (σ ^ 2)⁻¹ * ‖v‖ ^ 2
        + k * (2 * Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) * ‖v‖ ^ 2
          + 4 * deriv Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) * ⟪y, v⟫ ^ 2) := by
  have h := secondFDeriv_add_const_mul (k := k)
    (differentiable_gaussPotential hσ c)
    (fun z => (hasFDerivAt_ballBarrier R z).differentiableAt)
    (hasFDerivAt_fderiv_gaussPotential hσ c y)
    (hasFDerivAt_fderiv_ballBarrier R y) v
  rw [show barrierPotential c σ R k
      = fun z => gaussPotential c σ z + k * ballBarrier R z from rfl, h,
    secondFDeriv_gaussPotential hσ, secondFDeriv_ballBarrier]

/-- **Every barrier perturbation is a regular potential, with a curvature lower
bound that does not depend on `k`.** -/
theorem isRegularPotential_barrierPotential {σ : ℝ} (hσ : 0 < σ) (c : Euc m) (R : ℝ)
    {k : ℝ} (hk : 0 ≤ k) :
    ∃ t' : ℝ, OAI.LeanBlast.KLS.IsRegularPotential
      (barrierPotential c σ R k) ((σ ^ 2)⁻¹) t' := by
  obtain ⟨C, hC0, hC⟩ := secondFDeriv_ballBarrier_le (m := m) R
  refine ⟨(σ ^ 2)⁻¹ + k * C, ?_⟩
  have hσ' : σ ≠ 0 := ne_of_gt hσ
  have hpos : (0 : ℝ) < (σ ^ 2)⁻¹ := by positivity
  refine ⟨contDiff_barrierPotential c σ R k, hpos, by nlinarith, ?_, ?_⟩
  · intro y v
    rw [secondFDeriv_barrierPotential hσ' c R k y v]
    have hnn : 0 ≤ 2 * Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) * ‖v‖ ^ 2
        + 4 * deriv Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) * ⟪y, v⟫ ^ 2 := by
      have h := secondFDeriv_ballBarrier_nonneg (m := m) R y v
      rwa [secondFDeriv_ballBarrier R y v] at h
    nlinarith
  · intro y v
    rw [secondFDeriv_barrierPotential hσ' c R k y v]
    have hle : 2 * Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) * ‖v‖ ^ 2
        + 4 * deriv Real.smoothTransition (‖y‖ ^ 2 - R ^ 2) * ⟪y, v⟫ ^ 2 ≤ C * ‖v‖ ^ 2 := by
      have h := hC y v
      rwa [secondFDeriv_ballBarrier R y v] at h
    nlinarith [sq_nonneg ‖v‖]

end DiffusionLower.Cloud
