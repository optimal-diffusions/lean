import DiffusionLower.Revision20261203.PreprocessingHammingCenters
import DiffusionLower.Model.Basic
import SqrtDiffusion.Channel.GaussianLinearMGF

/-! Physical signed centers, second moment, and nearest-center recognition
under the original Gaussian terminal smoothing, for the exact-score floor. -/

open MeasureTheory Set ProbabilityTheory InnerProductSpace Real
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203

noncomputable section

variable {d : ℕ}

def signCenter (δ : ℝ) (x : Fin d → Bool) : Euc d :=
  WithLp.toLp 2 (fun i => if x i then sqrt δ else -sqrt δ)

theorem signCenter_norm_sq {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin d → Bool) :
    ‖signCenter δ x‖^2=δ*d := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h (i : Fin d) : (signCenter δ x i)^2=δ := by
    change (if x i then sqrt δ else -sqrt δ)^2=δ
    split_ifs <;> simp [sq_sqrt hδ]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem signCenter_dist_sq {δ : ℝ} (hδ : 0 ≤ δ) (x y : Fin d → Bool) :
    ‖signCenter δ x-signCenter δ y‖^2=4*δ*hammingDist x y := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h (i : Fin d) : ((signCenter δ x-signCenter δ y) i)^2 =
      if x i ≠ y i then 4*δ else 0 := by
    change ((if x i then sqrt δ else -sqrt δ)-(if y i then sqrt δ else -sqrt δ))^2 = _
    cases x i <;> cases y i <;> simp <;> nlinarith [sq_sqrt hδ]
  simp_rw [h]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  unfold hammingDist
  ring

private theorem one_competitor_gaussian_error {δ : ℝ} (hδ : 0 < δ) (p q : Euc d) :
    stdGaussian (Euc d) {g | ‖p+sqrt δ • g-q‖ ≤ ‖p+sqrt δ • g-p‖} ≤
      ENNReal.ofReal (exp (-‖q-p‖^2/(8*δ))) := by
  let v := q-p
  let r := 1/(2*sqrt δ)
  let F := fun g : Euc d => exp (r*⟪v,g⟫-r^2*‖v‖^2)
  let S := {g : Euc d | ‖p+sqrt δ • g-q‖ ≤ ‖p+sqrt δ • g-p‖}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have hF : Integrable F (stdGaussian (Euc d)) := by
    simp only [F,sub_eq_add_neg,exp_add]
    exact (SqrtDiffusion.Channel.integrable_stdGaussian_exp_inner v r).mul_const _
  have hT : ∀ g ∈ S, 1 ≤ F g := by
    intro g hg
    have hh : ‖sqrt δ • g-v‖ ≤ ‖sqrt δ • g‖ := by
      change ‖p+sqrt δ • g-q‖ ≤ ‖p+sqrt δ • g-p‖ at hg
      have h₁ : p+sqrt δ • g-q=sqrt δ • g-v := by unfold v; abel
      have h₂ : p+sqrt δ • g-p=sqrt δ • g := by abel
      rwa [h₁,h₂] at hg
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hh
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_comm v g] at h
    have hPos : 0 < 2*sqrt δ := by positivity
    have hR : 0 < r := by unfold r; positivity
    have hn : r*‖v‖^2 ≤ ⟪v,g⟫ := by
      unfold r
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hPos]
      linarith
    unfold F
    rw [← exp_zero]
    apply exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hn hR.le]
  have hI : (∫ g, F g ∂stdGaussian (Euc d)) = exp (-‖v‖^2/(8*δ)) := by
    simp only [F,sub_eq_add_neg,exp_add]
    rw [integral_mul_const,SqrtDiffusion.Channel.integral_stdGaussian_exp_inner,← exp_add]
    congr 1
    unfold r
    rw [div_pow,mul_pow,sq_sqrt hδ.le]
    field_simp
    ring
  change stdGaussian (Euc d) S ≤ _
  rw [← hI,ofReal_integral_eq_lintegral_ofReal hF
    (Filter.Eventually.of_forall (fun g => by unfold F; positivity)),← setLIntegral_one,
    ← lintegral_indicator hS]
  apply lintegral_mono
  intro g
  by_cases h : g∈S
  · rw [indicator_of_mem h,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hT g h)
  · rw [indicator_of_notMem h]
    exact zero_le

def strictNearestRegion {J : Type*} (z : J → Euc d) (j : J) : Set (Euc d) :=
  {x | ∀ i ≠ j, ‖x-z j‖ < ‖x-z i‖}

theorem strictNearestRegion_measurable {J : Type*} [Fintype J] (z : J → Euc d) (j : J) :
    MeasurableSet (strictNearestRegion z j) := by
  have h : strictNearestRegion z j = ⋂ i : {i : J // i ≠ j},
      {x | ‖x-z j‖ < ‖x-z i‖} := by ext; simp [strictNearestRegion]
  rw [h]
  exact MeasurableSet.iInter (fun _ => measurableSet_lt (by fun_prop) (by fun_prop))

theorem strictNearestRegion_gaussian_error {J : Type*} [Fintype J] (z : J → Euc d)
    {δ : ℝ} (hδ : 0 < δ) (hSep : ∀ i j, i ≠ j → δ*d ≤ ‖z i-z j‖^2) (j : J) :
    smoothed (Measure.dirac (z j)) δ (strictNearestRegion z j)ᶜ ≤
      (Fintype.card J:ℝ≥0∞)*ENNReal.ofReal (exp (-(d:ℝ)/8)) := by
  classical
  let B := fun i : J => {g : Euc d | ‖z j+sqrt δ • g-z i‖ ≤ ‖z j+sqrt δ • g-z j‖}
  let I := (Finset.univ : Finset J).filter (fun i => i ≠ j)
  rw [smoothed_dirac,Measure.map_apply (by fun_prop) (strictNearestRegion_measurable z j).compl]
  have h : (fun g : Euc d => z j+sqrt δ • g) ⁻¹' (strictNearestRegion z j)ᶜ = ⋃ i ∈ I, B i := by
    ext g
    simp [strictNearestRegion,B,I,not_lt]
  rw [h]
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ I, ENNReal.ofReal (exp (-(d:ℝ)/8)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij := (Finset.mem_filter.mp hi).2
      apply (one_competitor_gaussian_error hδ (z j) (z i)).trans
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.2
      apply (div_le_iff₀ (by positivity : 0 < 8*δ)).2
      nlinarith [hSep i j hij]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul' (Nat.cast_le.mpr (Finset.card_le_univ I)) le_rfl

end
end DiffusionLower.Revision20261203
