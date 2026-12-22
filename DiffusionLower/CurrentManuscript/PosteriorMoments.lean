import DiffusionLower.Cloud.RevisedInformation
import DiffusionLower.SquareRoot.RevisedEmpiricalPosterior
import Mathlib.MeasureTheory.Function.L2Space

/-! Normalized centered fluctuations of the actual conditioned-Gaussian posterior.
Source: main_github.tex, the likelihood truncation and size-summation proof. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
namespace DiffusionLower.CurrentManuscript
open Cloud.Revised SquareRoot.Revised

/-- The centered posterior fluctuation in units of the observation noise. -/
def normalizedPosteriorFluctuation (m : ℕ) (t : ℝ) (x y : Euc m) : Euc m :=
  (Real.sqrt t)⁻¹ • (y-referenceMean m t x)

private theorem integrable_continuous_posterior {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) {g : Euc m → ℝ} (hg : Continuous g) :
    Integrable g (posterior m t x) := by
  rw [posterior_eq_ballCond ht hm x]
  exact Cloud.integrable_continuous_ballCond (Cloud.postScale_pos ht)
    (Real.sqrt_pos.2 (by exact_mod_cast hm)) _ hg

private theorem memLp_id_posterior {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) : MemLp id 2 (posterior m t x) := by
  rw [← physicalPosterior_eq_posterior ht]
  let := isProbabilityMeasure_reference (show 0 < m by omega)
  let := Dense.PhysicalChannel.isProbabilityMeasure_posterior (reference m) t x
  exact MemLp.of_bound (p:=2) (by fun_prop) (Real.sqrt m)
    ((Dense.PhysicalChannel.posterior_absolutelyContinuous _ t x).ae_le
      (ae_norm_reference_le m))

private theorem integrable_id_posterior {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) : Integrable id (posterior m t x) := by
  let := isProbabilityMeasure_posterior ht hm x
  exact (memLp_id_posterior hm ht x).integrable (by norm_num)

theorem normalizedPosteriorFluctuation_memLp {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    MemLp (normalizedPosteriorFluctuation m t x) 2 (posterior m t x) := by
  let := isProbabilityMeasure_posterior ht hm x
  change MemLp (fun y => (Real.sqrt t)⁻¹ • (id y-referenceMean m t x)) 2 (posterior m t x)
  have hsub := (memLp_id_posterior hm ht x).sub (memLp_const (referenceMean m t x))
  exact hsub.const_smul (Real.sqrt t)⁻¹

theorem normalizedPosteriorFluctuation_normSq_memLp {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    MemLp (fun y => ‖normalizedPosteriorFluctuation m t x y‖^2) 2 (posterior m t x) := by
  rw [posterior_eq_ballCond ht hm x]
  exact Cloud.memLp_continuous_ballCond (Cloud.postScale_pos ht)
    (Real.sqrt_pos.2 (by exact_mod_cast hm)) _ (by unfold normalizedPosteriorFluctuation; fun_prop)

theorem integral_normalizedPosteriorFluctuation {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    ∫ y, normalizedPosteriorFluctuation m t x y ∂posterior m t x = 0 := by
  let := isProbabilityMeasure_posterior ht hm x
  simp only [normalizedPosteriorFluctuation]
  rw [integral_smul]
  change (Real.sqrt t)⁻¹ • (∫ y, id y-referenceMean m t x ∂posterior m t x) = 0
  rw [integral_sub (integrable_id_posterior hm ht x) (integrable_const _), integral_const,
    probReal_univ, one_smul]
  have hmean : (∫ y, y ∂posterior m t x) = referenceMean m t x := by
    rw [← physicalPosterior_eq_posterior ht]
    rfl
  simp only [id_eq]
  rw [hmean,sub_self,smul_zero]

theorem normalizedPosteriorFluctuation_covariance {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x v : Euc m) :
    ∫ y, (inner ℝ v (normalizedPosteriorFluctuation m t x y))^2 ∂posterior m t x ≤ ‖v‖^2 := by
  let μ := posterior m t x
  let := isProbabilityMeasure_posterior ht hm x
  have hi := integrable_id_posterior hm ht x
  have hmean : (∫ y, inner ℝ v y ∂μ) = inner ℝ v (referenceMean m t x) := by
    change (∫ y, inner ℝ v (id y) ∂posterior m t x) = _
    rw [integral_inner hi]
    congr 1
    rw [← physicalPosterior_eq_posterior ht]
    rfl
  have heq : (∫ y, (inner ℝ v (normalizedPosteriorFluctuation m t x y))^2 ∂μ) =
      t⁻¹*variance (fun y => inner ℝ v y) μ := by
    rw [variance_eq_integral (by fun_prop),hmean,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [normalizedPosteriorFluctuation,inner_smul_right,inner_sub_right,
      mul_pow,inv_pow,Real.sq_sqrt ht.le]
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (covariance_le_posterior hm ht x v) (inv_nonneg.mpr ht.le)
  have hfac : t⁻¹*(t/(1+t)) ≤ 1 := by
    rw [div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
    exact inv_le_one_of_one_le₀ (by linarith)
  exact h.trans (by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hfac (sq_nonneg ‖v‖)).trans_eq (one_mul _))

theorem normalizedPosteriorFluctuation_second {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    ∫ y, ‖normalizedPosteriorFluctuation m t x y‖^2 ∂posterior m t x ≤ (m:ℝ) := by
  have hcoord (i : Fin m) :
      ∫ y, ((normalizedPosteriorFluctuation m t x y) i)^2 ∂posterior m t x ≤ 1 := by
    have h := normalizedPosteriorFluctuation_covariance hm ht x (EuclideanSpace.single i 1)
    simpa only [EuclideanSpace.inner_single_left, one_mul, map_one, PiLp.norm_single,
      norm_one, one_pow] using h
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_continuous_posterior hm ht x (by
    unfold normalizedPosteriorFluctuation
    fun_prop))]
  exact (Finset.sum_le_sum fun i _ => hcoord i).trans_eq (by simp)

private theorem gradient_normalizedPosteriorNormSq {m : ℕ} {t : ℝ}
    (ht : 0 < t) (x y : Euc m) :
    gradient (fun z => ‖normalizedPosteriorFluctuation m t x z‖^2) y =
      (2/t) • (y-referenceMean m t x) := by
  have hd := (Cloud.hasFDerivAt_gaussPotential (by norm_num : (1:ℝ) ≠ 0)
    (referenceMean m t x) y).const_mul (2/t)
  have heq : (fun z => ‖normalizedPosteriorFluctuation m t x z‖^2) =
      (fun z => (2/t)*Cloud.gaussPotential (referenceMean m t x) 1 z) := by
    funext z
    simp only [normalizedPosteriorFluctuation,norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,inv_pow,Real.sq_sqrt ht.le,Cloud.gaussPotential,one_pow,mul_one]
    ring
  have hg : HasGradientAt (fun z => ‖normalizedPosteriorFluctuation m t x z‖^2)
      ((2/t) • (y-referenceMean m t x)) y := by
    rw [hasGradientAt_iff_hasFDerivAt,heq]
    convert hd using 1
    simp only [one_pow,inv_one,one_smul]
    ext v
    simp
  exact hg.gradient

theorem normalizedPosteriorFluctuation_fourth {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    ∫ y, ‖normalizedPosteriorFluctuation m t x y‖^4 ∂posterior m t x ≤
      (m:ℝ)^2+4*m := by
  let μ := posterior m t x
  let := isProbabilityMeasure_posterior ht hm x
  let q := fun y => ‖normalizedPosteriorFluctuation m t x y‖^2
  have hqcont : Continuous q := by unfold q normalizedPosteriorFluctuation; fun_prop
  have hqdiff : Differentiable ℝ q := by
    have hqcd : ContDiff ℝ ∞ q := by
      unfold q normalizedPosteriorFluctuation
      exact (contDiff_norm_sq ℝ).comp ((contDiff_id.sub contDiff_const).const_smul _)
    exact hqcd.differentiable (by norm_num)
  have hgrad (y : Euc m) : ‖gradient q y‖^2 = (4/t)*q y := by
    rw [gradient_normalizedPosteriorNormSq ht]
    simp only [q, normalizedPosteriorFluctuation, norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,div_pow,inv_pow,Real.sq_sqrt ht.le]
    field_simp
    ring
  have henergy : Integrable (fun y => ‖gradient q y‖^2) μ := by
    simp_rw [hgrad]
    exact (integrable_continuous_posterior hm ht x hqcont).const_mul _
  obtain ⟨hqmem,hVar⟩ := variance_le_posterior_differentiable hm ht x hqdiff henergy
  have hVar4 : variance q μ ≤ 4*(∫ y, q y ∂μ) := by
    simp_rw [hgrad] at hVar
    rw [integral_const_mul] at hVar
    have hfac : t/(1+t)*(4/t) ≤ 4 := by
      calc
        t/(1+t)*(4/t) = 4/(1+t) := by field_simp
        _ ≤ 4 := (div_le_self (by norm_num) (by linarith))
    exact hVar.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfac (integral_nonneg fun y => sq_nonneg _))
  have hSecond : (∫ y, q y ∂μ) ≤ (m:ℝ) := normalizedPosteriorFluctuation_second hm ht x
  have hSecond0 : 0 ≤ ∫ y, q y ∂μ := integral_nonneg fun y => sq_nonneg _
  have hSecondSq : (∫ y, q y ∂μ)^2 ≤ (m:ℝ)^2 :=
    (sq_le_sq₀ hSecond0 (Nat.cast_nonneg _)).2 hSecond
  have hVariance := variance_eq_sub hqmem
  change variance q μ = (∫ y, q y^2 ∂μ)-(∫ y, q y ∂μ)^2 at hVariance
  have hFourth : (∫ y, q y^2 ∂μ) ≤ (m:ℝ)^2+4*m := by
    nlinarith only [hVariance,hVar4,hSecondSq,hSecond]
  convert hFourth using 1
  apply integral_congr_ae
  filter_upwards with y
  dsimp [q]
  ring

end DiffusionLower.CurrentManuscript
