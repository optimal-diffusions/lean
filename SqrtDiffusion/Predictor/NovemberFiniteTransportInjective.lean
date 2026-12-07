import Mathlib.Analysis.InnerProductSpace.Basic
import SqrtDiffusion.Channel.CovarianceDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Two-regime injectivity for the finite-iterate signed transport map.
The near-start and far-start bounds do not require a segment to remain
inside the retained set. -/
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A monotone drift gives distance controls for both the original start and
the drift variation. -/
theorem monotone_drift_difference (x u : E) (a : ℝ) (ha : 0 ≤ a)
    (hu : 0 ≤ ⟪x,u⟫) :
    ‖x‖ ≤ ‖x + a • u‖ ∧ a * ‖u‖ ≤ ‖x + a • u‖ := by
  have hs : ‖x+a • u‖^2 = ‖x‖^2 + 2*a*⟪x,u⟫ + (a*‖u‖)^2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha, real_inner_smul_right]
    ring
  have hp : 0 ≤ 2*a*⟪x,u⟫ := by positivity
  constructor
  · apply (sq_le_sq₀ (norm_nonneg x) (norm_nonneg _)).mp
    nlinarith only [hs,hp,sq_nonneg (a*‖u‖)]
  · apply (sq_le_sq₀ (mul_nonneg ha (norm_nonneg u)) (norm_nonneg _)).mp
    nlinarith only [hs,hp,sq_nonneg ‖x‖]

/-- The signed map is injective on the retained starts whenever the near
bound is relative to the original start and the far bound is relative
to the monotone drift. Here `b` already includes the signed scaling. -/
theorem injOn_signed_finiteTransport (R : Set E) (m b : E → E)
    (constant : E) (a cutoff ε : ℝ) (ha : 0 ≤ a) (hε : ε < 1) (hε₀ : 0 ≤ ε)
    (hmono : ∀ x₀ ∈ R, ∀ x₁ ∈ R, 0 ≤ ⟪x₁-x₀,m x₁-m x₀⟫)
    (hnear : ∀ x₀ ∈ R, ∀ x₁ ∈ R, ‖m x₁-m x₀‖ ≤ cutoff →
      ‖b x₁-b x₀‖ ≤ ε*‖x₁-x₀‖)
    (hfar : ∀ x₀ ∈ R, ∀ x₁ ∈ R, cutoff < ‖m x₁-m x₀‖ →
      ‖b x₁-b x₀‖ ≤ ε*(a*‖m x₁-m x₀‖)) :
    InjOn (fun x => x + a • m x + b x + constant) R := by
  intro x₀ h₀ x₁ h₁ he
  let q := (x₁-x₀) + a • (m x₁-m x₀)
  have hb := monotone_drift_difference (x₁-x₀) (m x₁-m x₀) a ha (hmono x₀ h₀ x₁ h₁)
  have heq : q = -(b x₁-b x₀) := by
    change x₀+a • m x₀+b x₀+constant = x₁+a • m x₁+b x₁+constant at he
    have hh : q + (b x₁-b x₀) = 0 := calc
      _ = (x₁+a • m x₁+b x₁+constant)-(x₀+a • m x₀+b x₀+constant) := by
        dsimp [q]
        rw [smul_sub]
        abel
      _ = _ := sub_eq_zero.mpr he.symm
    exact eq_neg_of_add_eq_zero_left hh
  have hbound : ‖b x₁-b x₀‖ ≤ ε*‖q‖ := by
    by_cases hcut : ‖m x₁-m x₀‖ ≤ cutoff
    · exact (hnear x₀ h₀ x₁ h₁ hcut).trans (mul_le_mul_of_nonneg_left hb.1 hε₀)
    · exact (hfar x₀ h₀ x₁ h₁ (lt_of_not_ge hcut)).trans
        (mul_le_mul_of_nonneg_left hb.2 hε₀)
  have hs : ‖q‖ ≤ ε*‖q‖ := by
    convert hbound using 1
    rw [heq, norm_neg]
  have hq : ‖q‖ = 0 := by
    by_contra h
    have hp : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm h)
    exact (not_lt_of_ge hs) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hε hp)
  rw [norm_eq_zero] at hq
  have hz : ‖x₁-x₀‖ ≤ ‖q‖ := hb.1
  have hdiff : x₁-x₀ = 0 := by
    rw [hq, norm_zero] at hz
    exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
  exact (sub_eq_zero.mp hdiff).symm


open MeasureTheory

/-- The actual channel mean is monotone along start differences by its
positive semidefinite derivative. -/
theorem channelPosteriorMean_monotone {ι : Type} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hp : MemLp id 2 prior) (s : ℝ) (x₀ x₁ : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x₁-x₀,Channel.posteriorMean prior s x₁-Channel.posteriorMean prior s x₀⟫ := by
  let v := x₁-x₀
  let line := fun t : ℝ => x₀+t • v
  let f := fun t : ℝ => ⟪v,Channel.posteriorMean prior s (line t)⟫
  have hD (t : ℝ) : HasDerivAt f
      ⟪v,Channel.posteriorCovariance prior s (line t) v⟫ t := by
    have hs : HasDerivAt (fun t : ℝ => t • v) ((1:ℝ) • v) t :=
      (hasDerivAt_id t).smul_const v
    rw [one_smul] at hs
    have hl : HasDerivAt line v t := hs.const_add x₀
    have hd : HasDerivAt (Channel.posteriorMean prior s ∘ line)
        (Channel.posteriorCovariance prior s (line t) v) t :=
      (Channel.hasFDerivAt_posteriorMean prior hp s (line t)).comp_hasDerivAt t hl
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hd
  have hm : Monotone f :=
    monotone_of_deriv_nonneg (fun t => (hD t).differentiableAt) (fun t => by
      rw [(hD t).deriv, real_inner_comm]
      exact Channel.posteriorCovariance_nonneg prior s (line t) v)
  have h := hm (show (0:ℝ) ≤ 1 by norm_num)
  have h0 : line 0 = x₀ := by simp [line]
  have h1 : line 1 = x₁ := by simp [line,v]
  change ⟪v,Channel.posteriorMean prior s (line 0)⟫ ≤
    ⟪v,Channel.posteriorMean prior s (line 1)⟫ at h
  rw [h0,h1] at h
  rw [inner_sub_right]
  exact sub_nonneg.mpr h

end SqrtDiffusion.Predictor.NovemberCausal
