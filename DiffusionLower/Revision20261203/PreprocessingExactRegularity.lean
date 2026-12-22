import DiffusionLower.Revision20261203.PreprocessingExactCenters
import DiffusionLower.Model.RevisedPromises
import DiffusionLower.Model.RevisedScoreDerivative
import DiffusionLower.Smoothness.Kernel

/-! Admissibility of the actual exact-score signed family. -/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace DiffusionLower.Revision20261203
noncomputable section

variable {N M d : ℕ}

theorem signedPairExact_smooth (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (zPlus zMinus : Fin M → Euc d) (u : Euc M) (hu : ∀ i, |u i| ≤ B) :
    IsSmoothField d (exactScore (signedPairPrior zPlus zMinus B u.ofLp)) := by
  intro q hq0
  have hq : 0 < q.1 := hq0
  let g := fun p : Query d =>
    affineScoreBase zPlus zMinus p.1 p.2 + ∑ i, u i • affineScoreCoeff zPlus zMinus B p.1 p.2 i
  have hF (y : Euc d) : ContDiffAt ℝ ∞ (fun p : Query d => affineScoreFeature p.1 p.2 y) q := by
    unfold affineScoreFeature
    have hk := contDiffAt_gaussianKernel_sub hq y
    exact hk.prodMk (hk.smul (contDiffAt_const.sub contDiffAt_snd))
  have hg : ContDiffAt ℝ ∞ g q := by
    apply ContDiffAt.add
    · apply ContDiffAt.sum
      intro i hi
      have hc : ContDiffAt ℝ ∞ (fun _ : Query d => (2*M:ℝ)⁻¹) q := contDiffAt_const
      exact hc.smul ((hF (zPlus i)).add (hF (zMinus i)))
    · apply ContDiffAt.sum
      intro i hi
      have hc : ContDiffAt ℝ ∞ (fun _ : Query d => (2*M*B:ℝ)⁻¹) q := contDiffAt_const
      have hu' : ContDiffAt ℝ ∞ (fun _ : Query d => u i) q := contDiffAt_const
      exact hu'.smul (hc.smul ((hF (zPlus i)).sub (hF (zMinus i))))
  have hp : 0 < (g q).1 :=
    (signedPair_exact_score_explicit_measurements hM zPlus zMinus hB hq q.2 u.ofLp hu).2.1
  have hS := ((contDiffAt_fst.mul hg.fst).inv (mul_pos hq hp).ne').smul hg.snd
  apply ContDiffAt.contDiffWithinAt
  refine hS.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime d).mem_nhds hq] with p hp
  exact (signedPair_exact_score_explicit_measurements hM zPlus zMinus hB hp p.2 u.ofLp hu).2.2

theorem signedPairExact_spatial (hM : 0 < M) {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (zPlus zMinus : Fin M → Euc d) (u : Euc M) (hu : ∀ i, |u i| ≤ B)
    (hNorm : ∀ i : Fin M × Bool, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*d) :
    SpatialLipschitzOn δ ((1+4*(d:ℝ))/δ) (exactScore (signedPairPrior zPlus zMinus B u.ofLp)) := by
  let P := signedPairPrior zPlus zMinus B u.ofLp
  let _ := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  have hRadius : ∀ᵐ x ∂P, ‖x‖ ≤ Real.sqrt (δ*d) := by
    change ∀ᵐ x ∂signedPairPrior zPlus zMinus B u.ofLp, ‖x‖ ≤ Real.sqrt (δ*d)
    rw [signedPairPrior,ae_finsetSum_measure_iff]
    intro i hi
    apply ae_add_measure_iff.2
    constructor <;> apply Measure.ae_smul_measure _ _ <;> rw [ae_dirac_eq]
    · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (hNorm (i,true)).le
    · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (hNorm (i,false)).le
  intro t ht x y
  have ht0 : 0 < t := hδ.trans_le ht
  have h := norm_sub_exactPhysicalScore_le P (Real.sqrt_nonneg _) ht0 hRadius x y
  rw [Real.sq_sqrt (by positivity)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hInv : t⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ ht
  have hSq : δ^2 ≤ t^2 := pow_le_pow_left₀ hδ.le ht _
  have hD : 4*(δ*(d:ℝ))/t^2 ≤ 4*(δ*(d:ℝ))/δ^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hSq
  exact (add_le_add hInv hD).trans_eq (by field_simp)

end
end DiffusionLower.Revision20261203
