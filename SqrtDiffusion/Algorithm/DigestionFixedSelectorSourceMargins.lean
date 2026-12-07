import SqrtDiffusion.Algorithm.DigestionPaidRows

/-!
# Fixed precision source margins for Appendix F

The old pointwise Gaussian-bank proof can be specialized at a single site
with relative coefficient `a_sel/H`. The identities here are pointwise:
they do not identify the old globally rescaled selector history with the new
fixed-precision history.
-/

noncomputable section
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.GaussianSelector

namespace SqrtDiffusion.Algorithm.Digestion

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem fixedPaidSelectorAt_eq_siteScaled {N J i q : ℕ} (hi : i < N) {hf : ℝ}
    (hhf : 0 < hf) (a σ s : ℝ) (z : E) (g : Fin q → E) :
    fixedPaidSelectorAt (J:=J) hi hf a σ s z g =
      paidSelectorAt (J:=J) hi hf (a / step hf (capacity J i hi)) σ s z g := by
  simp only [fixedPaidSelectorAt,paidSelectorAt,div_mul_cancel₀ _ (step_pos hhf _).ne']

/-- This relative coefficient only transports a pointwise source gate.
The algorithm itself still uses one fixed physical precision. -/
theorem selector_siteCoefficient_le {σ ell D H : ℝ}
    (hell : 1 ≤ ell) (hD : 0 < D) (hH : 0 < H)
    (hcoarse : σ / (2*D) ≤ H) :
    selectorPrecision σ ell D / H ≤ 2 := by
  unfold selectorPrecision
  apply (div_le_iff₀ hH).2
  apply (div_le_iff₀ (mul_pos (lt_of_lt_of_le zero_lt_one hell) hD)).2
  have h1 : σ ≤ H*(2*D) := (div_le_iff₀ (by positivity : 0 < 2*D)).mp hcoarse
  have h2 : 2*H*D ≤ 2*H*(ell*D) :=
    mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hell hD.le)
      (by positivity)
  calc
    σ ≤ 2*H*D := h1.trans_eq (by ring)
    _ ≤ 2*H*(ell*D) := h2

/-- The exact fixed-precision denominator of the Appendix-F MSE charge.
Here the anchor/probe tolerance is `√a σ/(24 H)`, as in the existing
generic normalized Gaussian-bank receiver. -/
theorem selector_fixed_inverse_threshold {σ ell D H : ℝ}
    (hσ : 0 < σ) (hell : 0 < ell) (hD : 0 < D) (hH : 0 < H) :
    ((Real.sqrt (selectorPrecision σ ell D) * (σ/(8*H)/3))^2)⁻¹ =
      576*ell*D*H^2/σ^3 := by
  rw [mul_pow, Real.sq_sqrt (by unfold selectorPrecision; positivity), selectorPrecision]
  field_simp [ne_of_gt hσ,ne_of_gt hell,ne_of_gt hD,ne_of_gt hH]; ring

theorem selector_fixed_inverse_threshold_charge {σ ell D H eta : ℝ}
    (hσ : 0 < σ) (hell : 0 < ell) (hD : 0 < D) (hH : 0 < H) (heta : 0 < eta)
    (hclock : eta*H*D ≤ σ) :
    ((Real.sqrt (selectorPrecision σ ell D) * (σ/(8*H)/3))^2)⁻¹ ≤
      576*ell*H/(eta*σ^2) := by
  rw [selector_fixed_inverse_threshold hσ hell hD hH]
  calc
    _ = (576*ell*H)*(eta*H*D)/(eta*σ^3) := by
      field_simp [ne_of_gt hσ,ne_of_gt heta]
    _ ≤ (576*ell*H)*σ/(eta*σ^3) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hclock (by positivity)) (by positivity)
    _ = _ := by field_simp [ne_of_gt hσ,ne_of_gt heta]

end SqrtDiffusion.Algorithm.Digestion
