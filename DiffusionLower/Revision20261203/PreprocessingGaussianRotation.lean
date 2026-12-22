import DiffusionLower.Revision20261203.PreprocessingSineGaussianBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The Gaussian rotation used in the dimension-free concentration of
the threshold's finite maximum. Both rotated coordinates remain true
independent physical Gaussian vectors at each angle. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {m : ℕ}

def circularGaussianMotion (θ : ℝ) (p : Euc m × Euc m) : Euc m × Euc m :=
  (cos θ • p.1+sin θ • p.2,-sin θ • p.1+cos θ • p.2)

theorem circularGaussianMotion_comp_inv (θ : ℝ) (p : Euc m × Euc m) :
    circularGaussianMotion (-θ) (circularGaussianMotion θ p)=p := by
  rcases p with ⟨x,y⟩
  unfold circularGaussianMotion
  simp only [cos_neg,sin_neg,neg_neg,smul_add,smul_smul]
  have H := sin_sq_add_cos_sq θ
  apply Prod.ext <;> dsimp only
  · calc
      _ = (cos θ^2+sin θ^2) • x + (cos θ*sin θ -sin θ*cos θ) • y := by module
      _ = _ := by
        rw [show cos θ^2+sin θ^2=1 by linarith only [H],one_smul,
          mul_comm (cos θ) (sin θ),sub_self,zero_smul,add_zero]
  · calc
      _ = (sin θ*cos θ -cos θ*sin θ) • x + (sin θ^2+cos θ^2) • y := by module
      _ = _ := by rw [H,one_smul,mul_comm (sin θ) (cos θ),sub_self,zero_smul,zero_add]

def circularGaussianIsometry (m : ℕ) (θ : ℝ) :
    WithLp 2 (Euc m × Euc m) ≃ₗᵢ[ℝ] WithLp 2 (Euc m × Euc m) where
  toFun p := WithLp.toLp 2 (circularGaussianMotion θ p.ofLp)
  invFun p := WithLp.toLp 2 (circularGaussianMotion (-θ) p.ofLp)
  left_inv p := congrArg (WithLp.toLp 2) (circularGaussianMotion_comp_inv θ p.ofLp)
  right_inv p := by
    simpa only [neg_neg] using congrArg (WithLp.toLp 2) (circularGaussianMotion_comp_inv (-θ) p.ofLp)
  map_add' x y := by
    apply congrArg (WithLp.toLp 2)
    change circularGaussianMotion θ (x.ofLp+y.ofLp) =
      circularGaussianMotion θ x.ofLp+circularGaussianMotion θ y.ofLp
    ext <;> simp [circularGaussianMotion,smul_add] <;> abel
  map_smul' a x := by
    apply congrArg (WithLp.toLp 2)
    change circularGaussianMotion θ (a • x.ofLp) = a • circularGaussianMotion θ x.ofLp
    ext <;> simp [circularGaussianMotion,smul_smul,smul_add,mul_comm]
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change ‖cos θ • p.ofLp.1+sin θ • p.ofLp.2‖^2+
      ‖-sin θ • p.ofLp.1+cos θ • p.ofLp.2‖^2=‖p.ofLp.1‖^2+‖p.ofLp.2‖^2
    simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq,
      real_inner_smul_left,real_inner_smul_right]
    calc
      _ = (sin θ^2+cos θ^2)*(‖p.ofLp.1‖^2+‖p.ofLp.2‖^2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq,one_mul]

theorem standardGaussian_circular_pair (m : ℕ) (θ : ℝ) :
    ((stdGaussian (Euc m)).prod (stdGaussian (Euc m))).map (circularGaussianMotion θ)=
      (stdGaussian (Euc m)).prod (stdGaussian (Euc m)) := by
  let e := physicalBlockSplitIsometry m m
  let p := @WithLp.ofLp 2 (Euc m × Euc m)
  let g := circularGaussianIsometry m θ
  have hp : Measurable p := (MeasurableEquiv.toLp 2 _).symm.measurable
  have hG : (stdGaussian (WithLp 2 (Euc m × Euc m))).map p=
      (stdGaussian (Euc m)).prod (stdGaussian (Euc m)) := by
    rw [← stdGaussian_map e,Measure.map_map hp e.continuous.measurable]
    exact native_referenceGaussian_blocks_independent m m
  have hRot : (circularGaussianMotion θ : Euc m × Euc m → Euc m × Euc m) ∘ p=p ∘ g := rfl
  rw [← hG,Measure.map_map, hRot,← Measure.map_map hp g.continuous.measurable,stdGaussian_map g]
  · exact (hp.comp g.continuous.measurable).comp (MeasurableEquiv.toLp 2 _).measurable
  · exact hp

theorem nativeGaussian_direction_exp_integral (v : Euc m) (a : ℝ) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (a*⟪v,z⟫)) ∂stdGaussian (Euc m)) =
      ENNReal.ofReal (Real.exp (‖v‖^2*a^2/2)) := by
  let G := stdGaussian (Euc m)
  let L := toDual ℝ (Euc m) v
  have hG : G.map L=gaussianReal 0 (‖v‖^2).toNNReal := by
    unfold G
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
    change gaussianReal 0 (‖L‖^2).toNNReal=_
    rw [(toDual ℝ (Euc m)).norm_map]
  have h : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a*x))) := by fun_prop
  change (∫⁻ z, ENNReal.ofReal (Real.exp (a*L z)) ∂G)=_
  rw [← lintegral_map h L.continuous.measurable,hG,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
      (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))]
  change ENNReal.ofReal (mgf id (gaussianReal 0 (‖v‖^2).toNNReal) a)=_
  rw [mgf_id_gaussianReal]
  simp only [zero_mul,zero_add,Real.coe_toNNReal _ (sq_nonneg _)]

theorem nativeGaussian_circular_directional_mgf (D : Euc m → Euc m) (hD : Measurable D)
    {k : ℝ} (hk : 0≤k) (hBound : ∀ x, ‖D x‖≤k) (a θ : ℝ) :
    let G := stdGaussian (Euc m)
    (∫⁻ p, ENNReal.ofReal (Real.exp (a*⟪D (circularGaussianMotion θ p).1,
      (circularGaussianMotion θ p).2⟫)) ∂G.prod G) ≤
      ENNReal.ofReal (Real.exp (k^2*a^2/2)) := by
  dsimp only
  let G := stdGaussian (Euc m)
  let F := fun p : Euc m × Euc m => ENNReal.ofReal (Real.exp (a*⟪D p.1,p.2⟫))
  have hf : Measurable F := by
    unfold F
    exact (measurable_const.mul ((hD.comp measurable_fst).inner measurable_snd)).exp.ennreal_ofReal
  have hG : Measurable (circularGaussianMotion θ : Euc m × Euc m → Euc m × Euc m) := by
    unfold circularGaussianMotion
    fun_prop
  change (∫⁻ p, F (circularGaussianMotion θ p) ∂G.prod G)≤_
  rw [← lintegral_map hf hG,standardGaussian_circular_pair,lintegral_prod _ hf.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Euc m, ENNReal.ofReal (Real.exp (k^2*a^2/2)) ∂G := by
      apply lintegral_mono
      intro x
      change (∫⁻ y, ENNReal.ofReal (Real.exp (a*⟪D x,y⟫)) ∂G)≤_
      rw [nativeGaussian_direction_exp_integral]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hk).2 (hBound x)) (sq_nonneg _))
          (by norm_num)))
    _ = _ := by simp

end
end DiffusionLower.Revision20261203
