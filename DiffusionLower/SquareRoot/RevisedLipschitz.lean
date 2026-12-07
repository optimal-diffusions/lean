import DiffusionLower.Model.RevisedScoreDerivative
import DiffusionLower.SquareRoot.RevisedGateDerivative
import DiffusionLower.SquareRoot.RevisedOracle

/-!
# Literal App. A.1 quantitative sparse score estimates

The two -I/t score derivatives cancel in the difference before estimating
the cutoff. This retains the coefficient 1 exactly on the final 1/t term.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.SquareRoot.Revised

variable {m N : ℕ}

private theorem hasFDerivAt_density_score (π : Measure (Euc m)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    HasFDerivAt (smoothedDensity π t) (smoothedDensity π t x • innerSL ℝ (exactScore π t x)) x := by
  rw [Dense.PhysicalChannel.exactScore_eq π hπ ht]
  have h := Dense.PhysicalChannel.hasFDerivAt_smoothedDensity π hπ ht x
  convert h using 1
  ext z : 1
  simp [div_eq_mul_inv, mul_assoc]

theorem hasFDerivAt_likelihoodRatio (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    HasFDerivAt (likelihoodRatio S t)
      (likelihoodRatio S t x • innerSL ℝ (scoreDifference S t x)) x := by
  let π := DiffusionLower.Cloud.Revised.reference m
  let p := smoothedDensity (empiricalPrior S) t
  let g := referenceDensity m t
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let := isProbabilityMeasure_empiricalPrior hN S
  have hg0 : 0 < g x := DiffusionLower.Cloud.Revised.referenceDensity_pos hm ht x
  have hp := hasFDerivAt_density_score (empiricalPrior S) (memLp_id_empiricalPrior hN S) ht x
  have hg := hasFDerivAt_density_score π (DiffusionLower.Cloud.Revised.memLp_reference hm) ht x
  have hinv₀ := (hasDerivAt_inv hg0.ne').comp_hasFDerivAt x hg
  have hinv : HasFDerivAt (fun z => (g z)⁻¹)
      (-(g x^2)⁻¹ • (g x • innerSL ℝ (exactScore π t x))) x := hinv₀
  have hd := hp.mul hinv
  have hf : likelihoodRatio S t = fun z => p z*(g z)⁻¹ := by
    funext z
    exact div_eq_mul_inv _ _
  rw [hf]
  refine hd.congr_fderiv ?_
  ext z : 1
  simp only [smul_apply,add_apply,innerSL_apply_apply,smul_eq_mul]
  rw [scoreDifference_eq hm hN S ht,inner_sub_left]
  change p x * (-(g x^2)⁻¹ * (g x * ⟪exactScore π t x,z⟫)) +
      (g x)⁻¹ * (p x * ⟪exactScore (empiricalPrior S) t x,z⟫) =
    p x*(g x)⁻¹ * (⟪exactScore (empiricalPrior S) t x,z⟫ - ⟪exactScore π t x,z⟫)
  field_simp [hg0.ne']
  ring

/-- Difference of the true two scores; the common -I/t term cancels before estimates. -/
def differenceDerivative (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    (t : ℝ) (x : Euc m) : Euc m →L[ℝ] Euc m :=
  let _ := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let _ := isProbabilityMeasure_empiricalPrior hN S
  t⁻¹ • (physicalCovariance (empiricalPrior S) t x -
    physicalCovariance (DiffusionLower.Cloud.Revised.reference m) t x)

theorem hasFDerivAt_difference (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    HasFDerivAt (scoreDifference S t) (differenceDerivative hm hN S t x) x := by
  let π := DiffusionLower.Cloud.Revised.reference m
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let := isProbabilityMeasure_empiricalPrior hN S
  have hp := hasFDerivAt_exactPhysicalScore (empiricalPrior S) (memLp_id_empiricalPrior hN S) ht x
  have hg := hasFDerivAt_exactPhysicalScore π (DiffusionLower.Cloud.Revised.memLp_reference hm) ht x
  have hf : scoreDifference S t = exactScore (empiricalPrior S) t - exactScore π t :=
    funext (scoreDifference_eq hm hN S ht)
  rw [hf]
  refine (hp.sub hg).congr_fderiv ?_
  unfold differenceDerivative
  rw [← smul_sub]
  congr 1
  abel

theorem norm_Ddifference_le (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    ‖differenceDerivative hm hN S t x‖ ≤ 8*m/t^2 := by
  let π := DiffusionLower.Cloud.Revised.reference m
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let := isProbabilityMeasure_empiricalPrior hN S
  have ha := norm_physicalCovariance_le (empiricalPrior S) (Real.sqrt_nonneg _)
    ht (ae_norm_empiricalPrior_le S) x
  have hb := norm_physicalCovariance_le π (Real.sqrt_nonneg _)
    ht (DiffusionLower.Cloud.Revised.ae_norm_reference_le m) x
  rw [Real.sq_sqrt (Nat.cast_nonneg m)] at ha hb
  rw [differenceDerivative,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹*(‖physicalCovariance (empiricalPrior S) t x‖+‖physicalCovariance π t x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr ht.le)
    _ ≤ t⁻¹*(4*m/t+4*m/t) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb) (inv_nonneg.mpr ht.le)
    _ = _ := by ring

theorem norm_difference_sq_le (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t : ℝ} (ht : 0 < t) (x : Euc m) : ‖scoreDifference S t x‖^2 ≤ 4*m/t^2 := by
  let π := DiffusionLower.Cloud.Revised.reference m
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let := isProbabilityMeasure_empiricalPrior hN S
  have ha := Dense.PhysicalChannel.norm_posteriorMean_le (empiricalPrior S) t x (ae_norm_empiricalPrior_le S)
  have hb := Dense.PhysicalChannel.norm_posteriorMean_le π t x
    (DiffusionLower.Cloud.Revised.ae_norm_reference_le m)
  have hn : ‖scoreDifference S t x‖ ≤ t⁻¹*(2*Real.sqrt m) := by
    unfold scoreDifference
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← posteriorMean_empiricalPrior hN S ht]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
    change ‖Dense.PhysicalChannel.posteriorMean (empiricalPrior S) t x -
      Dense.PhysicalChannel.posteriorMean π t x‖ ≤ 2*Real.sqrt m
    exact ((norm_sub_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg m),inv_pow] at hh
  calc
    _ ≤ (t^2)⁻¹ * (2^2*(m:ℝ)) := hh
    _ = _ := by ring

set_option maxHeartbeats 700000 in
theorem oracle_hasFDerivAt_bound (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t esc M : ℝ} (ht : 0 < t) (he : 0 < esc) (hM : 0 ≤ M)
    (hχ : ∀ y, |deriv Dense.cutoff y| ≤ M) (x : Euc m) :
    ∃ T : Euc m →L[ℝ] Euc m,
      HasFDerivAt (oracle S esc t) T x ∧ ‖T‖ ≤ t⁻¹+(13+40*M)*m/t^2 := by
  let π := DiffusionLower.Cloud.Revised.reference m
  let := DiffusionLower.Cloud.Revised.isProbabilityMeasure_reference (show 0 < m by omega)
  let D : Euc m →L[ℝ] Euc m := differenceDerivative hm hN S t x
  obtain ⟨T,hT,hTb⟩ := maskedCorrection_derivative (likelihoodRatio S t) (scoreDifference S t)
    x D ht he hM hχ (likelihoodRatio_pos hm hN S ht x)
    (hasFDerivAt_likelihoodRatio hm hN S ht x) (hasFDerivAt_difference hm hN S ht x)
  have hD : ‖D‖ ≤ 8*m/t^2 := norm_Ddifference_le hm hN S ht x
  have hΔ := norm_difference_sq_le hm hN S ht x
  have hg := hasFDerivAt_exactPhysicalScore π (DiffusionLower.Cloud.Revised.memLp_reference hm) ht x
  let G := t⁻¹ • (physicalCovariance π t x - ContinuousLinearMap.id ℝ (Euc m))
  have hG : ‖G‖ ≤ t⁻¹+4*m/t^2 := by
    have hh := norm_fderiv_exactPhysicalScore_le π (Real.sqrt_nonneg _) ht
      (DiffusionLower.Cloud.Revised.ae_norm_reference_le m) x
    rw [hg.fderiv,Real.sq_sqrt (Nat.cast_nonneg m)] at hh
    exact hh
  have hId : oracle S esc t = fun y => exactScore π t y +
      (timeMask t) • (Dense.cutoff (4*(t*likelihoodRatio S t y*‖scoreDifference S t y‖^2)/esc^2) •
        (likelihoodRatio S t y/(1+likelihoodRatio S t y)) • scoreDifference S t y) := by
    funext y
    simp only [oracle, ite_eq_left ht, referenceField_eq hm ht, mixtureCorrection, energy,
      smul_smul,mul_assoc]
    rfl
  refine ⟨G+(timeMask t) • T, ?_, ?_⟩
  · rw [hId]
    let f := fun z : Euc m =>
      Dense.cutoff (4 * (t * likelihoodRatio S t z * ‖scoreDifference S t z‖ ^ 2) / esc ^ 2) •
        (likelihoodRatio S t z / (1 + likelihoodRatio S t z)) • scoreDifference S t z
    change HasFDerivAt (exactScore π t + timeMask t • f) (G+timeMask t • T) x
    exact hg.add (hT.const_smul (timeMask t))
  · have hmask : 0 ≤ timeMask t ∧ timeMask t ≤ 1 :=
      ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩
    calc
      _ ≤ ‖G‖+‖(timeMask t) • T‖ := norm_add_le _ _
      _ ≤ (t⁻¹+4*m/t^2)+((1+4*M)*‖D‖+(1/4+2*M)*‖scoreDifference S t x‖^2) := by
        have htn : ‖timeMask t • T‖ ≤ ‖T‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hmask.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hmask.2
        exact add_le_add hG (htn.trans hTb)
      _ ≤ (t⁻¹+4*m/t^2)+((1+4*M)*(8*m/t^2)+(1/4+2*M)*(4*m/t^2)) := by gcongr
      _ = _ := by ring

theorem oracle_spatialLipschitz (hm : 1 ≤ m) (hN : 0 < N) (S : Cloud m N)
    {t esc M : ℝ} (ht : 0 < t) (he : 0 < esc) (hM : 0 ≤ M)
    (hχ : ∀ y, |deriv Dense.cutoff y| ≤ M) (x y : Euc m) :
    ‖oracle S esc t x - oracle S esc t y‖ ≤ (t⁻¹+(13+40*M)*m/t^2)*‖x-y‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=oracle S esc t)
    (fun z _ => ?_) (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · obtain ⟨T,hT,_⟩ := oracle_hasFDerivAt_bound hm hN S ht he hM hχ z
    exact hT.differentiableAt
  · obtain ⟨T,hT,hb⟩ := oracle_hasFDerivAt_bound hm hN S ht he hM hχ z
    rwa [hT.fderiv]

end DiffusionLower.SquareRoot.Revised
