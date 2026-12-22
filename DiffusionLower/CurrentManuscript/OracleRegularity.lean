import DiffusionLower.CurrentManuscript.PointwiseOracle
import DiffusionLower.CurrentManuscript.RadialCutoff
import DiffusionLower.SquareRoot.RevisedSmooth
import DiffusionLower.SquareRoot.RevisedLipschitz

/-! Joint smoothness and tolerance-independent spatial regularity of the
literal current pointwise oracle, for every positive variance. -/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised

theorem contDiffOn_pointwiseOracle {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) (esc : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Euc m => pointwiseOracle S esc q.1 q.2) (positiveTime m) := by
  intro q hq
  have ht : 0 < q.1 := hq
  have hF := contDiffAt_likelihoodRatio hm S ht
  have hpos : 1 + likelihoodRatio S q.1 q.2 ≠ 0 := by
    have h := likelihoodRatio_pos hm hN S ht q.2
    positivity
  have hmc : ContDiffAt ℝ ∞ (fun p : ℝ × Euc m => mixtureCorrection S p.1 p.2) q :=
    (hF.div (contDiffAt_const.add hF) hpos).smul (contDiffAt_scoreDifference hm hN S ht)
  have hnorm := (contDiff_norm_sq ℝ).contDiffAt.comp q hmc
  have harg : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc m => 2 * p.1 * ‖mixtureCorrection S p.1 p.2‖ ^ 2 / esc ^ 2) q :=
    ((contDiffAt_const.mul contDiffAt_fst).mul hnorm).div_const _
  have hcut := Dense.contDiff_cutoff.contDiffAt.comp q harg
  have hmain := (contDiffAt_referenceField hm ht).add (hcut.smul hmc)
  apply ContDiffAt.contDiffWithinAt
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime m).mem_nhds hq] with p hp
  have hp' : 0 < p.1 := hp
  simp only [pointwiseOracle, ite_eq_left hp']
  rfl

theorem mixtureCorrection_derivative_bound {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    ∃ D : Euc m →L[ℝ] Euc m, HasFDerivAt (mixtureCorrection S t) D x ∧
      ‖D‖ ≤ 8 * m / t ^ 2 := by
  let ρ := Cloud.Revised.reference m
  let π := mixturePrior S
  let := Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let := isProbabilityMeasure_mixturePrior hm hN S
  let D := t⁻¹ • (physicalCovariance π t x - physicalCovariance ρ t x)
  have hπ := hasFDerivAt_exactPhysicalScore π (memLp_mixturePrior hm hN S) ht x
  have hρ := hasFDerivAt_exactPhysicalScore ρ (Cloud.Revised.memLp_reference hm) ht x
  have heq : mixtureCorrection S t = fun y => exactScore π t y - exactScore ρ t y := by
    funext y
    rw [exactScore_mixturePrior hm hN S ht, ← referenceField_eq hm ht]
    abel
  have hD : HasFDerivAt (mixtureCorrection S t) D x := by
    rw [heq]
    refine (hπ.sub hρ).congr_fderiv ?_
    dsimp only [D]
    rw [← smul_sub]
    congr 1
    abel
  have ha := norm_physicalCovariance_le π (Real.sqrt_nonneg _)
    ht (ae_norm_mixturePrior_le S) x
  have hb := norm_physicalCovariance_le ρ (Real.sqrt_nonneg _)
    ht (Cloud.Revised.ae_norm_reference_le m) x
  rw [Real.sq_sqrt (Nat.cast_nonneg m)] at ha hb
  refine ⟨D, hD, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹ * (‖physicalCovariance π t x‖ + ‖physicalCovariance ρ t x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr ht.le)
    _ ≤ t⁻¹ * (4 * m / t + 4 * m / t) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb) (inv_nonneg.mpr ht.le)
    _ = _ := by ring

theorem mixtureCorrection_lipschitz {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t : ℝ} (ht : 0 < t) (x y : Euc m) :
    ‖mixtureCorrection S t x - mixtureCorrection S t y‖ ≤ (8 * m / t ^ 2) * ‖x - y‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := mixtureCorrection S t)
    (fun z _ => ?_) (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · obtain ⟨D, hD, _⟩ := mixtureCorrection_derivative_bound hm hN S ht z
    exact hD.differentiableAt
  · obtain ⟨D, hD, hb⟩ := mixtureCorrection_derivative_bound hm hN S ht z
    rwa [hD.fderiv]

theorem pointwiseOracle_lipschitz {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    (S : Cloud m N) {t esc M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) (x y : Euc m) :
    ‖pointwiseOracle S esc t x - pointwiseOracle S esc t y‖ ≤
      (t⁻¹ + (12 + 32 * M) * m / t ^ 2) * ‖x - y‖ := by
  let ρ := Cloud.Revised.reference m
  let := Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  have hr := norm_sub_exactPhysicalScore_le ρ (Real.sqrt_nonneg _) ht
    (Cloud.Revised.ae_norm_reference_le m) x y
  rw [Real.sq_sqrt (Nat.cast_nonneg m)] at hr
  have hrad := radial_cutoff_lipschitz (2 * t / esc ^ 2) (by positivity : 0 ≤ 2 * t / esc ^ 2)
    hM hχ (mixtureCorrection S t x) (mixtureCorrection S t y)
  have hdiff := mixtureCorrection_lipschitz hm hN S ht x y
  have hg := hrad.trans (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 1 + 4 * M))
  simp only [pointwiseOracle, ite_eq_left ht, referenceField_eq hm ht]
  rw [show exactScore ρ t x + Dense.cutoff (2*t*‖mixtureCorrection S t x‖^2/esc^2) • mixtureCorrection S t x -
      (exactScore ρ t y + Dense.cutoff (2*t*‖mixtureCorrection S t y‖^2/esc^2) • mixtureCorrection S t y) =
      (exactScore ρ t x - exactScore ρ t y) +
      (Dense.cutoff (2*t*‖mixtureCorrection S t x‖^2/esc^2) • mixtureCorrection S t x -
       Dense.cutoff (2*t*‖mixtureCorrection S t y‖^2/esc^2) • mixtureCorrection S t y) by abel]
  have heq (z : Euc m) : 2*t*‖mixtureCorrection S t z‖^2/esc^2 =
      (2*t/esc^2)*‖mixtureCorrection S t z‖^2 := by ring
  simp_rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hr hg).trans_eq (by ring))

end DiffusionLower.CurrentManuscript
