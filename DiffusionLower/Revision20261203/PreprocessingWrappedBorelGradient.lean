import DiffusionLower.Revision20261203.PreprocessingWrappedPhysicalBundleKernel
import DiffusionLower.Revision20261203.PreprocessingWrappedAmbientScore
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Joint Borel measurability of the actual positive-time score of a
Borel probability kernel, without assuming joint continuity in the
private book parameter. Use measurable scalar directional differences
of the actual smoothed log density, then reconstruct the gradient. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2500000

variable {P : Type*} [MeasurableSpace P] {d : ℕ}

theorem wrapped_spatial_grad_measurable_of_joint_borel
    (f : P → Euc d → ℝ) (hF : Measurable f.uncurry)
    (hD : ∀ p, Differentiable ℝ (f p)) :
    Measurable (fun p : P × Euc d => gradient (f p.1) p.2) := by
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro i
  let e : Euc d := EuclideanSpace.single i 1
  let b : ℕ → ℝ := fun n => ((n+1:ℕ):ℝ)⁻¹
  let T : ℕ → P × Euc d → ℝ := fun n p =>
    (b n)⁻¹*(f p.1 (p.2+b n • e)-f p.1 p.2)
  have hT (n : ℕ) : Measurable (T n) := by
    unfold T
    exact measurable_const.mul
      ((hF.comp (by fun_prop : Measurable (fun p : P × Euc d => (p.1,p.2+b n • e)))).sub hF)
  have hb : Tendsto b atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · exact tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    · exact Eventually.of_forall (fun n => by change b n≠0; unfold b; positivity)
  refine measurable_of_tendsto_metrizable hT (tendsto_pi_nhds.2 ?_)
  intro p
  let g := fun s : ℝ => f p.1 (p.2+s • e)
  have hG : HasDerivAt g (fderiv ℝ (f p.1) p.2 e) 0 := by
    have H : HasDerivAt (fun s : ℝ => p.2+s • e) e 0 := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const e).const_add p.2)
    have H' : p.2+(0:ℝ) • e=p.2 := by simp
    exact ((hD p.1 p.2).hasFDerivAt).comp_hasDerivAt_of_eq 0 H H'.symm
  have hLim := hG.tendsto_slope_zero.comp hb
  have hRep : fderiv ℝ (f p.1) p.2 e=gradient (f p.1) p.2 i := by
    have H := toDual_apply_apply (𝕜:=ℝ) (E:=Euc d) (x:=gradient (f p.1) p.2) (y:=e)
    rw [show toDual ℝ (Euc d) (gradient (f p.1) p.2)=fderiv ℝ (f p.1) p.2 by
      unfold gradient; rw [(toDual ℝ (Euc d)).apply_symm_apply]] at H
    unfold e at H
    simpa only [EuclideanSpace.inner_single_right,conj_trivial,one_mul] using H
  rw [hRep] at hLim
  change Tendsto (fun n => T n p) atTop (𝓝 (gradient (f p.1) p.2 i))
  exact hLim.congr (fun n => by
    simp only [Function.comp_apply,g,T,zero_add,zero_smul,add_zero,smul_eq_mul])

theorem wrapped_kernel_positive_density_joint_measurable (κ : Kernel P (Euc d))
    [IsMarkovKernel κ] :
    Measurable (fun p : (P × Ioi (0:ℝ)) × Euc d =>
      smoothedDensity (κ p.1.1) p.1.2.1 p.2) := by
  let R := (P × Ioi (0:ℝ)) × Euc d
  let K := κ.comap (fun p : R => p.1.1) (by fun_prop)
  let F := fun p : R => fun y : Euc d => ENNReal.ofReal (gaussianKernel d p.1.2.1 (p.2-y))
  have hF : Measurable F.uncurry := by
    change Measurable (fun q : (((P × Ioi (0:ℝ)) × Euc d) × Euc d) =>
      ENNReal.ofReal (gaussianKernel d q.1.1.2.1 (q.1.2-q.2)))
    unfold gaussianKernel
    fun_prop
  have hR : Measurable (fun p : R => (∫⁻ y, F p y ∂K p).toReal) :=
    (hF.lintegral_kernel_prod_right (κ:=K)).ennreal_toReal
  have hEq : (fun p : R => (∫⁻ y, F p y ∂K p).toReal) =
      fun p : R => smoothedDensity (κ p.1.1) p.1.2.1 p.2 := by
    funext p
    have hp := Dense.PhysicalChannel.smoothedDensity_pos (κ p.1.1) p.1.2.2 p.2
    change (∫⁻ y, ENNReal.ofReal (gaussianKernel d p.1.2.1 (p.2-y)) ∂κ p.1.1).toReal=_
    rw [← Dense.PhysicalChannel.ofReal_smoothedDensity _ p.1.2.2,ENNReal.toReal_ofReal hp.le]
  exact hEq ▸ hR

theorem wrapped_kernel_actual_score_joint_borel (κ : Kernel P (Euc d))
    [IsMarkovKernel κ] :
    Measurable (fun p : (P × Ioi (0:ℝ)) × Euc d => exactScore (κ p.1.1) p.1.2.1 p.2) := by
  let f := fun p : P × Ioi (0:ℝ) => fun x => smoothedDensity (κ p.1) p.2.1 x
  have hF : Measurable f.uncurry := wrapped_kernel_positive_density_joint_measurable κ
  have hG : Measurable (fun p : (P × Ioi (0:ℝ)) × Euc d => gradient (f p.1) p.2) :=
    wrapped_spatial_grad_measurable_of_joint_borel f hF
      (fun p => wrapped_smoothedDensity_differentiable (κ p.1) p.2.2)
  change Measurable (fun p : (P × Ioi (0:ℝ)) × Euc d =>
    (f p.1 p.2)⁻¹ • gradient (f p.1) p.2)
  exact hF.inv.smul hG

end
end DiffusionLower.Revision20261203
