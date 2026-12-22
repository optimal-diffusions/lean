import DiffusionLower.Revision20261203.PreprocessingGaussianCenteredMGF
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Dimension-free centered Gaussian MGF for the smooth approximation
of a finite maximum of affine unit-direction projections. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {m : ℕ} {I : Type*} [Fintype I] [Nonempty I]

def gaussianSoftMaximum (b : ℝ) (u : I → Euc m) (v : I → ℝ) (x : Euc m) : ℝ :=
  b⁻¹*log (∑ i, exp (b*(⟪u i,x⟫+v i)))

def gaussianSoftWeights (b : ℝ) (u : I → Euc m) (v : I → ℝ) (x : Euc m) (i : I) : ℝ :=
  exp (b*(⟪u i,x⟫+v i))/(∑ j, exp (b*(⟪u j,x⟫+v j)))

def gaussianSoftMaximumGradient (b : ℝ) (u : I → Euc m) (v : I → ℝ) (x : Euc m) : Euc m :=
  ∑ i, gaussianSoftWeights b u v x i • u i

theorem gaussianSoft_exp_sum_pos (b : ℝ) (u : I → Euc m) (v : I → ℝ) (x : Euc m) :
    0<∑ i, exp (b*(⟪u i,x⟫+v i)) := by
  classical
  exact Finset.sum_pos (fun i _ => exp_pos _) Finset.univ_nonempty

theorem gaussianSoft_weights_sum_one (b : ℝ) (u : I → Euc m) (v : I → ℝ) (x : Euc m) :
    (∑ i, gaussianSoftWeights b u v x i)=1 := by
  unfold gaussianSoftWeights
  rw [← Finset.sum_div,div_self (gaussianSoft_exp_sum_pos b u v x).ne']

theorem gaussianSoft_gradient_continuous (b : ℝ) (u : I → Euc m) (v : I → ℝ) :
    Continuous (gaussianSoftMaximumGradient b u v) := by
  unfold gaussianSoftMaximumGradient
  apply continuous_finsetSum
  intro i _
  change Continuous (fun x : Euc m => gaussianSoftWeights b u v x i • u i)
  have hW : Continuous (fun x => gaussianSoftWeights b u v x i) := by
    unfold gaussianSoftWeights
    apply Continuous.div
    · fun_prop
    · exact continuous_finsetSum _ (fun j _ => by fun_prop)
    · intro x
      exact (gaussianSoft_exp_sum_pos b u v x).ne'
  exact hW.smul (continuous_const (y:=u i))

theorem gaussianSoft_gradient_norm_le (b : ℝ) (u : I → Euc m) (v : I → ℝ) (x : Euc m)
    {K : ℝ} (h : ∀ i, ‖u i‖≤K) : ‖gaussianSoftMaximumGradient b u v x‖≤K := by
  unfold gaussianSoftMaximumGradient
  have hn (i : I) : 0≤gaussianSoftWeights b u v x i :=
    div_nonneg (exp_nonneg _) (gaussianSoft_exp_sum_pos b u v x).le
  calc
    _ ≤ ∑ i, ‖gaussianSoftWeights b u v x i • u i‖ := norm_sum_le _ _
    _ ≤ ∑ i, gaussianSoftWeights b u v x i*K := Finset.sum_le_sum (fun i _ => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_left (h i) (hn i))
    _ = _ := by rw [← Finset.sum_mul,gaussianSoft_weights_sum_one,one_mul]

theorem gaussianSoft_hasFDerivAt {b : ℝ} (hb : b≠0) (u : I → Euc m) (v : I → ℝ) (x : Euc m) :
    HasFDerivAt (gaussianSoftMaximum b u v) (innerSL ℝ (gaussianSoftMaximumGradient b u v x)) x := by
  let f : I → Euc m → ℝ := fun i x => exp (b*(⟪u i,x⟫+v i))
  let D (i : I) := innerSL ℝ (u i)
  let D₁ (i : I) := (f i x*b) • D i
  have hF (i : I) : HasFDerivAt (f i) (D₁ i) x := by
    have ha : HasFDerivAt (fun y => ⟪u i,y⟫+v i) (D i) x := by
      simpa [D] using (innerSL ℝ (u i)).hasFDerivAt.add_const (v i)
    have H := (ha.const_mul b).exp
    simpa [D₁,f,smul_smul] using H
  have hSum : HasFDerivAt (fun y => ∑ i, f i y) (∑ i, D₁ i) x :=
    HasFDerivAt.fun_sum (fun i _ => hF i)
  have hPositive : 0<∑ i, f i x := gaussianSoft_exp_sum_pos b u v x
  have h := (hSum.log hPositive.ne').const_mul b⁻¹
  convert h using 1
  · rfl
  ext y
  unfold gaussianSoftMaximumGradient gaussianSoftWeights D₁ D
  simp only [map_sum,innerSL_apply_apply,map_smul,sum_apply,
    smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold f at hPositive ⊢
  field_simp [hb,hPositive.ne']

omit [Nonempty I] in
theorem gaussianSoft_bounds_from_winning_label {b : ℝ} (hb : 0<b) (u : I → Euc m)
    (v : I → ℝ) (x : Euc m) (i : I)
    (hMax : ∀ j, ⟪u j,x⟫+v j≤⟪u i,x⟫+v i) :
    ⟪u i,x⟫+v i≤gaussianSoftMaximum b u v x ∧
     gaussianSoftMaximum b u v x≤⟪u i,x⟫+v i+log (Fintype.card I:ℝ)/b := by
  let a := ⟪u i,x⟫+v i
  let S := ∑ j, exp (b*(⟪u j,x⟫+v j))
  have hS : exp (b*a)≤S := by
    exact Finset.single_le_sum (f:=fun j => exp (b*(⟪u j,x⟫+v j)))
      (fun j _ => exp_nonneg _) (Finset.mem_univ i)
  have hU : S≤(Fintype.card I:ℝ)*exp (b*a) := by
    exact (Finset.sum_le_sum (fun j _ => exp_le_exp.2 (mul_le_mul_of_nonneg_left (hMax j) hb.le))).trans_eq
      (by simp [a])
  have hI : 0<(Fintype.card I:ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  have hp := log_le_log (exp_pos _) hS
  have hq := log_le_log ((exp_pos _).trans_le hS) hU
  rw [log_exp] at hp
  rw [log_mul hI.ne' (exp_pos _).ne',log_exp] at hq
  unfold gaussianSoftMaximum
  rw [inv_mul_eq_div]
  constructor
  · exact (le_div_iff₀ hb).2 (by simpa only [mul_comm] using hp)
  · exact (div_le_iff₀ hb).2 (by
      apply hq.trans_eq
      field_simp
      ring)

end
end DiffusionLower.Revision20261203
