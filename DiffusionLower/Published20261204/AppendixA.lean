import DiffusionLower.SquareRoot.RevisedLipschitz
import DiffusionLower.Dense.RevisedSpatialRegularity
import DiffusionLower.Cloud.RevisedPointwiseDilation
import DiffusionLower.Ambiguity.RevisedCommonRisk
import DiffusionLower.Ambiguity.RevisedCommonFieldRegular
import DiffusionLower.Main.RevisedAmbientAccuracy

/-! Appendix A of the posted December 4 lower-bound PDF (pp. 27–29).
No separate preprocessing protocol from the expanded December 3 manuscript is imported. -/

noncomputable section
open MeasureTheory

namespace DiffusionLower.Published20261204

/-- Appendix A.1: the exact score, at every positive queried variance, for
any of the physical compact priors after its radius is bounded by √(δd). -/
theorem appendix_A1_exact_spatial {d : ℕ} (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hπ : ∀ᵐ x ∂π, ‖x‖ ≤ Real.sqrt (δ*(d:ℝ))) (x y : Euc d) :
    ‖exactScore π t x-exactScore π t y‖ ≤ (t⁻¹+4*(δ*(d:ℝ))/t^2)*‖x-y‖ := by
  have hδd : 0 ≤ δ*(d:ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
  have h := norm_sub_exactPhysicalScore_le π (Real.sqrt_nonneg (δ*(d:ℝ))) ht hπ x y
  rwa [Real.sq_sqrt hδd] at h

section Sparse
open SquareRoot.Revised
variable {d N : ℕ}

/-- Appendix A.1 for the actual score of Construction 3.3 after dilation.
In particular the bound applies also to legal queries t below δ. -/
theorem appendix_A1_sparse_spatial (hd : 1 ≤ d) (hN : 0 < N) (S : Cloud d N)
    {δ t esc M : ℝ} (hδ : 0 < δ) (ht : 0 < t) (he : 0 < esc) (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) (x y : Euc d) :
    ‖Cloud.dilateField (Real.sqrt δ) (oracle S esc) t x -
      Cloud.dilateField (Real.sqrt δ) (oracle S esc) t y‖ ≤
      (t⁻¹+δ*((13+40*M)*(d:ℝ))/t^2)*‖x-y‖ :=
  Cloud.Revised.spatial_dilate hδ (oracle S esc)
    (fun _ hu x y => oracle_spatialLipschitz hd hN S hu he hM hχ x y) ht x y

end Sparse

section Dense
open DiffusionLower.Dense.Revised
variable {d M : ℕ}

/-- Appendix A.1 for the actual score of Construction 4.3 after dilation.
The estimate does not depend on the book size or on the mass/cutoff parameters. -/
theorem appendix_A1_dense_spatial (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {δ t β K : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1/2) (hK : 0 < K) (E : ℝ) (x y : Euc d) :
    ‖Cloud.dilateField (Real.sqrt δ) (oracle C β K E) t x -
      Cloud.dilateField (Real.sqrt δ) (oracle C β K E) t y‖ ≤
      (t⁻¹+δ*((4+correctionDerivativeConstant)*(d:ℝ))/t^2)*‖x-y‖ :=
  Cloud.Revised.spatial_dilate hδ (oracle C β K E)
    (fun _ hu x y => norm_sub_oracle_le hd hM C hβ hβ1 hK hu E x y) ht x y

end Dense

section Common
open Ambiguity.Revised
variable {d : ℕ}

/-- The reference score half of Lemma A.2, for the actual two-atom prior
and the same switching time used by Construction 5.3. -/
theorem appendix_A2_reference_spatial (hd : 0 < d) {β t : ℝ}
    (hβ : 0 < β) (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1)
    (htT : blendTime d β ≤ t) (x y : Euc d) :
    let P := twoAtoms hd β (anchor d β) hβ.le hβ1
    ‖exactScore P.prior t x-exactScore P.prior t y‖ ≤
      (t⁻¹+262144*(β*oddsLog β^2)/(d:ℝ))*‖x-y‖ := by
  dsimp only
  let b := anchor d β
  let T := blendTime d β
  let P := twoAtoms hd β b hβ.le hβ1
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hb : 0 < b := by unfold b anchor radius; positivity
  have hT : 0 < T := blendTime_pos hd hβ hβcap
  have ht : 0 < t := hT.trans_le htT
  have hb2 : b^2 = (d:ℝ)/(4*β) := by
    unfold b anchor
    rw [div_pow,radius_sq hβ,div_div]
    ring
  have hExact : 4*b^2/T^2 = 262144*(β*oddsLog β^2)/(d:ℝ) := by
    change 4*b^2/(b^2/(128*oddsLog β))^2 = _
    have hℓ := oddsLog_ge_one hβ hβcap
    rw [hb2]
    field_simp [hdR.ne',hβ.ne',show oddsLog β ≠ 0 by linarith]
    ring
  have he := norm_sub_exactPhysicalScore_le P.prior (abs_nonneg b) ht
    (ae_norm_prior_le hd (a:=b) hβ.le hβ1) x y
  rw [abs_of_pos hb] at he
  change ‖exactScore P.prior t x-exactScore P.prior t y‖ ≤ _
  refine he.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) ?_) (norm_nonneg _))
  rw [← hExact]
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hT)
    (pow_le_pow_left₀ hT.le htT 2)

/-- Lemma A.2's normalized squared-score error under the moved atom. -/
alias appendix_A2_reference_risk := largeNoise_risk

/-- Equation (5.2): the same common field covers the entire switching range. -/
alias appendix_A2_common_risk := common_score_risk

/-- Equation (5.3): all-positive-variance physical Lipschitz estimate. -/
alias appendix_A2_common_spatial := twoAtomCommonField_spatial

end Common


/-- Proposition A.3 under the simultaneous smooth approximate and exact
spatial Lipschitz caps, for either fixed KL order, with the exponential
remainder. All paid calls still allow arbitrary positive variance. -/
alias published_proposition_A_3 := RevisedPadding.revised_proposition_A_3

/-- The stated inverse-polynomial tolerance consequence of Proposition A.3. -/
alias published_proposition_A_3_polynomial := RevisedPadding.ambient_main_either_kl

/-- Intrinsic-dimension, remainder-bearing reduction of the same bound. -/
alias published_proposition_A_3_intrinsic := RevisedPadding.intrinsic_query_both_kl

end DiffusionLower.Published20261204
