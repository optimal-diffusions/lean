import DiffusionLower.Revision20261203.PreprocessingWrappedThresholdGate
import DiffusionLower.Revision20261203.PreprocessingGaussianHardMax
import DiffusionLower.Revision20261203.PreprocessingDenseRetainedLaw

/-! Actual uniform threshold probability and actual Gaussian bridge
concentration. The location is the mean of the hard affine maximum,
and neither a known mean nor averaging the private variance oracle is
assumed as an algorithmic capability. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2400000

variable {r : ℕ} {I : Type*} [Fintype I] [Nonempty I]

def wrappedUniformThresholdLaw (a b : ℝ) : Measure ℝ := retainedBookLaw volume (Icc a b)

theorem wrappedUniformThresholdLaw_probability {a b : ℝ} (hab : a<b) :
    IsProbabilityMeasure (wrappedUniformThresholdLaw a b) := by
  apply retainedBookLaw_probability
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

theorem wrapped_uniform_threshold_near_any_mean {a b w : ℝ} (hab : a<b) (c : ℝ) :
    wrappedUniformThresholdLaw a b {V | |V-c|≤w} ≤ ENNReal.ofReal (2*w/(b-a)) := by
  have hE : {V : ℝ | |V-c|≤w}=Icc (c-w) (c+w) := by
    ext V
    change |V-c|≤w ↔ c-w≤V ∧ V≤c+w
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [hE,wrappedUniformThresholdLaw,retainedBookLaw,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc,Real.volume_Icc]
  refine (mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)).trans_eq ?_
  rw [Real.volume_Icc,show c+w-(c-w)=2*w by ring,ENNReal.ofReal_div_of_pos (sub_pos.2 hab),
    div_eq_mul_inv,mul_comm]

theorem hard_affine_max_as_bridge_max (U : I → Euc r) (v : I → ℝ) (a σ : ℝ) (z g : Euc r) :
    gaussianHardMaximum U v (a • z+σ • g)=
      gaussianHardMaximum (fun i => σ • U i) (fun i => a*⟪U i,z⟫+v i) g := by
  unfold gaussianHardMaximum
  apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
  funext i
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_left]
  ring

theorem wrapped_bridge_threshold_strip_unexceptional
    (U : I → Euc r) (v : I → ℝ) (a σ : ℝ) (z : Euc r) {V b K ℓ : ℝ}
    (hb : 0<b) (hK : 0<K) (hℓ : 0≤ℓ) (hU : ∀ i, ‖σ • U i‖≤K) :
    let G := stdGaussian (Euc r)
    let c := ∫ g, gaussianHardMaximum U v (a • z+σ • g) ∂G
    ℓ+log (Fintype.card I:ℝ)/b+2≤|V-c| →
     G ((fun g => a • z+σ • g) ⁻¹' bridgeThresholdStrip (gaussianHardMaximum U v) V) ≤
       2*ENNReal.ofReal (exp (-ℓ^2/(2*(K*(π/2))^2))) := by
  intro G c hFar
  let F := gaussianHardMaximum (fun i => σ • U i) (fun i => a*⟪U i,z⟫+v i)
  have hF (g : Euc r) : gaussianHardMaximum U v (a • z+σ • g)=F g :=
    hard_affine_max_as_bridge_max U v a σ z g
  have hC : c=∫ g, F g ∂G := by unfold c; simp only [hF]
  have hS : (fun g => a • z+σ • g) ⁻¹' bridgeThresholdStrip (gaussianHardMaximum U v) V ⊆
      {g | ℓ+log (Fintype.card I:ℝ)/b≤|F g-c|} := by
    intro g hg
    change V-2≤gaussianHardMaximum U v (a • z+σ • g) ∧
      gaussianHardMaximum U v (a • z+σ • g)≤V+1 at hg
    rw [hF] at hg
    have hClose : |V-F g|≤2 := abs_le.2 ⟨by linarith [hg.2],by linarith [hg.1]⟩
    have H := abs_add_le (V-F g) (F g-c)
    rw [show V-F g+(F g-c)=V-c by ring] at H
    change ℓ+log (Fintype.card I:ℝ)/b≤|F g-c|
    linarith only [hFar,hClose,H]
  have h := gaussian_hard_affine_max_chernoff hb hK hℓ (fun i => σ • U i)
    (fun i => a*⟪U i,z⟫+v i) hU
  exact (measure_mono hS).trans (by simpa only [hC] using h)

end
end DiffusionLower.Revision20261203
