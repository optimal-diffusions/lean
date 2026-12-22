import DiffusionLower.Revision20261203.PreprocessingSineActualBorel
import DiffusionLower.Revision20261203.PreprocessingLabeledSpatialGateLip
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform true positional regularity for the label side of the
small-smoothing scalar sine ratio. The estimate is linear in r/h,
not exponential in the number of possible hidden orthants. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2300000

variable {r : ℕ}

theorem cutoff_exists_absolute_lipschitz :
    ∃ L : ℝ, 0≤L ∧ ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y| := by
  obtain ⟨L,hL,h⟩ := Dense.exists_bound_deriv_cutoff
  refine ⟨L,hL,fun x y => ?_⟩
  change ‖Dense.cutoff x-Dense.cutoff y‖≤L*‖x-y‖
  apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => Dense.contDiff_cutoff.differentiable (by norm_num) u)
    (fun u _ => h u) (mem_univ y) (mem_univ x)

theorem finite_product_sub_bound {I : Type*} (E : Finset I) (a b : I → ℝ)
    (ha : ∀ i, a i∈Icc (0:ℝ) 1) (hb : ∀ i, b i∈Icc (0:ℝ) 1) :
    |(∏ i∈E, a i)-(∏ i∈E, b i)|≤∑ i∈E, |a i-b i| := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert i E hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    let A := ∏ j∈E, a j
    let B := ∏ j∈E, b j
    have hB : |B|≤1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg (fun j _ => (hb j).1))]
      exact Finset.prod_le_one₀ (fun j _ => (hb j).1) (fun j _ => (hb j).2)
    change |a i*A-b i*B|≤_
    rw [show a i*A-b i*B=a i*(A-B)+(a i-b i)*B by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (ha i).1]
    calc
      _ ≤ |A-B|+|a i-b i| := add_le_add
        (mul_le_of_le_one_left (abs_nonneg _) (ha i).2)
        (mul_le_of_le_one_right (abs_nonneg _) hB)
      _ = |a i-b i|+|A-B| := add_comm _ _
      _ ≤ _ := add_le_add_right ih _

theorem sine_coordinate_abs_sub_le (x y : Euc r) (i : Fin r) : |x i-y i|≤‖x-y‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
  rw [sq_abs,PiLp.norm_sq_eq_of_L2]
  have h := Finset.single_le_sum (f:=fun j : Fin r => ‖(x-y) j‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply] using h

theorem orthantMask_uniform_lipschitz {h L : ℝ} (hh : 0<h) (hL : 0≤L)
    (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (j : Orthant r) (z z' : Euc r) :
    |orthantMask h j z-orthantMask h j z'|≤((r:ℝ)*L/h)*‖z-z'‖ := by
  unfold orthantMask
  refine (finite_product_sub_bound Finset.univ _ _ (fun _ => ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩)
    (fun _ => ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩)).trans ?_
  calc
    _ ≤ ∑ _ : Fin r, (L/h)*‖z-z'‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hS : |orthantSign (j i)|=1 := by cases j i <;> simp [orthantSign]
      apply (hχ _ _).trans
      rw [show orthantSign (j i)*z i/h-orthantSign (j i)*z' i/h=
        orthantSign (j i)*(z i-z' i)/h by ring,
        abs_div,abs_mul,hS,one_mul,abs_of_pos hh]
      rw [show L*(|z i-z' i|/h)=L/h*|z i-z' i| by ring]
      exact mul_le_mul_of_nonneg_left (sine_coordinate_abs_sub_le z z' i) (div_nonneg hL hh.le)
    _ = _ := by simp; ring

theorem actual_sine_bridge_weighted_label_bound {h t L R : ℝ} (hh : 0<h) (ht : 0<t)
    (hL : 0≤L) (hR : 0≤R)
    (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (w : Orthant r → ℝ) (hw : ∀ j, |w j|≤R) (z z' : Euc r) :
    |(∑ j, physicalBridgeOrthantWeight h t j z*w j)-
      (∑ j, physicalBridgeOrthantWeight h t j z'*w j)| ≤
      2*((r:ℝ)*L/h)*R*‖z-z'‖/(1+t) := by
  let G := stdGaussian (Euc r)
  let σ := sqrt (t/(1+t))
  let a := 1/(1+t)
  let Y := fun z g : Euc r => a • z+σ • g
  let F := fun z g : Euc r => ∑ j, orthantMask h j (Y z g)*w j
  let C := 2*((r:ℝ)*L/h)*R*‖z-z'‖/(1+t)
  have ha : 0≤a := by unfold a; positivity
  have hC : 0≤C := by unfold C; positivity
  have hI (z : Euc r) (j : Orthant r) : Integrable (fun g => orthantMask h j (Y z g)) G := by
    apply (integrable_const (1:ℝ)).mono' ((orthantMask_measurable h j).comp
      (by unfold Y; fun_prop)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun g => by
      change ‖orthantMask h j (Y z g)‖≤1
      rw [Real.norm_eq_abs,abs_of_nonneg (orthantMask_nonneg _ _ _)]
      exact orthantMask_le_one h j (Y z g)
  have hInt (z : Euc r) : Integrable (F z) G :=
    integrable_finsetSum _ (fun j _ => (hI z j).mul_const (w j))
  have hEq (z : Euc r) : (∑ j, physicalBridgeOrthantWeight h t j z*w j) = ∫ g, F z g ∂G := by
    simp_rw [physicalBridgeOrthantWeight_actual ht h]
    unfold F
    rw [integral_finsetSum _ (fun j _ => (hI z j).mul_const (w j))]
    simp_rw [integral_mul_const]
    rfl
  have hU (x : Euc r) (i j : Orthant r) (hi : orthantMask h i x≠0) (hj : orthantMask h j x≠0) : i=j := by
    have h i' (h' : orthantMask h i' x≠0) : i'=trueOrthant x :=
      not_ne_iff.mp (fun H => h' (orthantMask_eq_zero_of_other hh x H))
    exact (h i hi).trans (h j hj).symm
  have hPoint (g : Euc r) : ‖F z g-F z' g‖≤C := by
    have h := two_cell_gate_sum_lipschitz (orthantMask h) w (by positivity : 0≤(r:ℝ)*L/h) hR hU
      (orthantMask_uniform_lipschitz hh hL hχ) (fun j => by simpa only [Real.norm_eq_abs] using hw j)
      (Y z g) (Y z' g)
    simp only [smul_eq_mul] at h
    have hY : Y z g-Y z' g=a • (z-z') := by unfold Y; rw [smul_sub]; abel
    rw [hY,norm_smul,show ‖a‖=a from Real.norm_of_nonneg ha] at h
    change |F z g-F z' g|≤C
    refine h.trans_eq ?_
    unfold a C
    ring
  rw [hEq z,hEq z',← integral_sub (hInt z) (hInt z'),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hJ : (∫ g, ‖F z g-F z' g‖ ∂G) ≤ ∫ _g : Euc r, C ∂G :=
    integral_mono (hInt z |>.sub (hInt z') |>.norm) (integrable_const C) hPoint
  simpa only [integral_const,probReal_univ,one_smul] using hJ

end
end DiffusionLower.Revision20261203
