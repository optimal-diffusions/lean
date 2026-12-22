import DiffusionLower.Revision20261203.PreprocessingLabelGeometry
import DiffusionLower.Ambiguity.GaussianDecoder

/-! True low-variance label decoding: the Gaussian-noised source lands
in its own isolated cell with an exponentially small error, uniformly
over the entire finite public collection of centers. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped RealInnerProductSpace NNReal ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {r : ℕ}

theorem stdGaussian_direction_upper_tail (v : Euc r) (hv : ‖v‖=1) {a : ℝ} (ha : 0 ≤ a) :
    (stdGaussian (Euc r)).real {z | a ≤ ⟪v,z⟫} ≤ Real.exp (-a^2/2) := by
  let L := toDual ℝ (Euc r) v
  have hL : (stdGaussian (Euc r)).map L=gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,variance_dual_stdGaussian]
    change gaussianReal 0 ((‖toDual ℝ (Euc r) v‖^2).toNNReal)=_
    rw [(toDual ℝ (Euc r)).norm_map,hv,one_pow,Real.toNNReal_one]
  change (stdGaussian (Euc r)).real (L ⁻¹' Ici a) ≤ _
  rw [← map_measureReal_apply L.continuous.measurable measurableSet_Ici,hL]
  exact Ambiguity.gaussian_upper_tail_le ha

theorem stdGaussian_pair_isolation_failure {x y : Euc r} (hxy : x ≠ y)
    {t : ℝ} (ht : 0 < t) :
    (stdGaussian (Euc r)).real
      {z | ‖y-x‖^2/4 ≤ ⟪x+Real.sqrt t • z-x,y-x⟫} ≤
        Real.exp (-‖y-x‖^2/(32*t)) := by
  have hD : 0 < ‖y-x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
  have hS : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  let v := ‖y-x‖⁻¹ • (y-x)
  have hv : ‖v‖=1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD),inv_mul_cancel₀ hD.ne']
  have hE : {z : Euc r | ‖y-x‖^2/4 ≤ ⟪x+Real.sqrt t • z-x,y-x⟫} =
      {z | ‖y-x‖/(4*Real.sqrt t) ≤ ⟪v,z⟫} := by
    ext z
    change (_ ≤ ⟪x+Real.sqrt t • z-x,y-x⟫) ↔ (_ ≤ ⟪v,z⟫)
    rw [add_sub_cancel_left,real_inner_smul_left,real_inner_comm (y-x) z]
    unfold v
    rw [real_inner_smul_left,inv_mul_eq_div,le_div_iff₀ hD,
      div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 4*Real.sqrt t)]
    constructor <;> intro h <;> nlinarith only [h]
  rw [hE]
  apply (stdGaussian_direction_upper_tail v hv (by positivity)).trans
  apply le_of_eq
  congr 1
  rw [div_pow,mul_pow,Real.sq_sqrt ht.le]
  ring

theorem stdGaussian_isolation_failure_bound {I : Type*} [Fintype I]
    (c : I → Euc r) (j : I) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hSep : ∀ i ≠ j, a ≤ ‖c i-c j‖^2) :
    (stdGaussian (Euc r)).real {z | ¬ isolatedLabel c (c j+Real.sqrt t • z) j} ≤
      Fintype.card I * Real.exp (-a/(32*t)) := by
  classical
  let G := stdGaussian (Euc r)
  let E := fun i : I => {z : Euc r | ‖c i-c j‖^2/4 ≤ ⟪c j+Real.sqrt t • z-c j,c i-c j⟫}
  have hSub : {z | ¬ isolatedLabel c (c j+Real.sqrt t • z) j} ⊆
      ⋃ i ∈ Finset.univ.erase j, E i := by
    intro z hz
    change ¬ ∀ i ≠ j, ⟪c j+Real.sqrt t • z-c j,c i-c j⟫ < ‖c i-c j‖^2/4 at hz
    push Not at hz
    obtain ⟨i,hi,hi'⟩ := hz
    exact mem_iUnion₂.2 ⟨i,Finset.mem_erase.2 ⟨hi,Finset.mem_univ _⟩,hi'⟩
  have hSum :
      G.real (⋃ i ∈ Finset.univ.erase j, E i) ≤ ∑ i ∈ Finset.univ.erase j, G.real (E i) :=
    measureReal_biUnion_finset_le _ _
  refine (measureReal_mono hSub (measure_ne_top G _)).trans (hSum.trans ?_)
  calc
    _ ≤ ∑ _ ∈ Finset.univ.erase j, Real.exp (-a/(32*t)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hij := (Finset.mem_erase.1 hi).1
      have hneq : c j ≠ c i := by
        intro he
        have h := hSep i hij
        rw [he,sub_self,norm_zero,zero_pow (by norm_num)] at h
        exact ha.not_ge h
      apply (stdGaussian_pair_isolation_failure hneq ht).trans
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
        (neg_le_neg (hSep i hij)) (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ _)) (Real.exp_nonneg _)

end
end DiffusionLower.Revision20261203
