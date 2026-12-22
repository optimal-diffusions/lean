import DiffusionLower.Revision20261203.PreprocessingWrappedGaussianPosterior

/-! Uniform centered physical posterior energy, without assigning the
gated label bridge an independent or pointwise bounded conditional law. -/
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace Filter
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3900000
variable {r m : ℕ} {I : Type*} [Fintype I] [Nonempty I]

theorem wrapped_ambient_centered_posterior_energy
    (c : I → Euc r) (A : I → Euc r → ℝ) (hA : ∀ i,Measurable (A i))
    (hB : ∀ i y,A i y∈Icc 0 1)
    (cloud : I → Measure (Euc m)) (hCloud : ∀ i,IsProbabilityMeasure (cloud i))
    (base : Measure (Euc m)) [IsProbabilityMeasure base]
    (z : Euc r) (x : Euc m) (p : Euc m) {t R K C : ℝ} (ht : 0<t)
    (hR : ∀ i,‖c i‖^2≤R) (hK0 : 0≤K) (hC0 : 0≤C)
    (hK : ∀ i, smoothedDensity (cloud i) t x ≤ exp K * smoothedDensity base t x)
    (hb : (∫⁻ y, ENNReal.ofReal (‖y-p‖^2) ∂Dense.PhysicalChannel.posterior base t x)≤ENNReal.ofReal C)
    (hc : ∀ i, (∫⁻ y, ENNReal.ofReal (‖y-p‖^2) ∂Dense.PhysicalChannel.posterior (cloud i) t x)≤ENNReal.ofReal C) :
    let e := physicalBlockSplit r m
    let P := wrappedGatedAmbientPrior c A cloud base
    let M := Dense.PhysicalChannel.posterior P t (e.symm (z,x))
    let v := e.symm ((1/(1+t)) • z,p)
    MemLp (fun y => y-v) 2 M ∧
      (∫ y, ‖y-v‖^2 ∂M)≤8*(log 4+K+R/4+((r:ℝ)/2)*log 2)+C := by
  intro e P M v
  let L := (1/(1+t)) • z
  let B := R/4+((r:ℝ)/2)*log 2
  let _ : IsProbabilityMeasure P := wrappedGatedAmbientPrior_probability c A hA hB cloud hCloud base
  let _ : IsProbabilityMeasure M := Dense.PhysicalChannel.isProbabilityMeasure_posterior P t _
  have hK' (i : I) : ENNReal.ofReal (smoothedDensity (cloud i) t x)≤
      ENNReal.ofReal (exp K)*ENNReal.ofReal (smoothedDensity base t x) := by
    rw [← ENNReal.ofReal_mul (exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hK i)
  let F := fun y : Euc r => ENNReal.ofReal (exp ((1/8)*‖y-L‖^2))
  have hF : Measurable F := by unfold F; fun_prop
  have hLabel := wrapped_ambient_label_posterior_bound c A hA hB cloud hCloud base z x ht
    F hF (ENNReal.ofReal (exp B)) (ENNReal.ofReal (exp K))
    (fun i => wrapped_label_bridge_exponential_about_common (c i) z ht (hR i)) hK'
  have hExp : (∫⁻ y, F ((e y).1) ∂M)≤ENNReal.ofReal (exp (log 4+K+B)) := by
    refine hLabel.trans ?_
    have hh : (1:ℝ)≤exp K := one_le_exp hK0
    have h1 : (1:ℝ≥0∞)≤ENNReal.ofReal (exp K) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hh
    have h2 : (2:ℝ≥0∞)*(1+ENNReal.ofReal (exp K))≤4*ENNReal.ofReal (exp K) := by
      refine (mul_le_mul' (le_refl (2:ℝ≥0∞)) (add_le_add_left h1 _)).trans_eq ?_
      rw [show ENNReal.ofReal (exp K)+ENNReal.ofReal (exp K)=2*ENNReal.ofReal (exp K) from (two_mul _).symm,← mul_assoc]
      norm_num
    refine (mul_le_mul' h2 le_rfl).trans_eq ?_
    have H : exp (log 4+K+B)=4*exp K*exp B := by
      rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<4)]
    rw [H,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (show (0:ℝ)≤4 by norm_num)]
    norm_num
  let g : Euc (r+m) → Euc r := fun y => (e y).1
  have hg : Measurable g := measurable_fst.comp e.continuous.measurable
  let u := M.map g
  let _ : IsProbabilityMeasure u := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hEU : (∫⁻ y,F y ∂u)≤ENNReal.ofReal (exp (log 4+K+B)) := by
    unfold u
    rw [lintegral_map hF hg]
    exact hExp
  have hM := true_second_moment_from_log_exp_moment u L (by norm_num : (0:ℝ)<1/8) hEU
  let C₀ := 8*(log 4+K+B)
  have hI := (memLp_two_iff_integrable_sq_norm (by fun_prop :
    AEStronglyMeasurable (fun y : Euc r => y-L) u)).1 hM.1
  have hL : (∫⁻ y, ENNReal.ofReal (‖(e y).1-L‖^2) ∂M)≤ENNReal.ofReal C₀ := by
    rw [← lintegral_map (show Measurable (fun y : Euc r => ENNReal.ofReal (‖y-L‖^2)) by fun_prop) hg,
      ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact hM.2.trans_eq (by unfold C₀; ring)
  have hPayload : (∫⁻ y, ENNReal.ofReal (‖(e y).2-p‖^2) ∂M)≤ENNReal.ofReal C :=
    wrapped_ambient_payload_posterior_bound c A hA hB cloud hCloud base z x ht
      (fun y => ENNReal.ofReal (‖y-p‖^2)) (by fun_prop) _ hb hc
  have H (y : Euc (r+m)) :
      ENNReal.ofReal (‖y-v‖^2)=ENNReal.ofReal (‖(e y).1-L‖^2)+ENNReal.ofReal (‖(e y).2-p‖^2) := by
    rw [physicalBlockSplit_norm_sq,← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    rw [show physicalBlockSplit r m (y-v) = e (y-v) by rfl,map_sub]
    unfold v
    rw [e.apply_symm_apply]
    rfl
  have hf : Measurable (fun y : Euc (r+m) => ENNReal.ofReal (‖(e y).1-L‖^2)) := by fun_prop
  have hFull : (∫⁻ y,ENNReal.ofReal (‖y-v‖^2) ∂M)≤ENNReal.ofReal C₀+ENNReal.ofReal C := by
    simp_rw [H]
    rw [lintegral_add_left hf]
    exact add_le_add hL hPayload
  have hJ : Integrable (fun y : Euc (r+m) => ‖y-v‖^2) M :=
    ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).2
        (hFull.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩))⟩
  have hC₀ : 0≤C₀ := by
    have hR0 : 0≤R := (sq_nonneg _).trans (hR (Classical.choice ‹Nonempty I›))
    unfold C₀ B
    positivity [log_nonneg (show (1:ℝ)≤4 by norm_num),log_nonneg (show (1:ℝ)≤2 by norm_num)]
  rw [← ENNReal.ofReal_add hC₀ hC0,
    ← ofReal_integral_eq_lintegral_ofReal hJ (Eventually.of_forall fun _ => sq_nonneg _)] at hFull
  refine ⟨(memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hJ,
    ((ENNReal.ofReal_le_ofReal_iff (add_nonneg hC₀ hC0)).1 hFull).trans_eq ?_⟩
  unfold C₀ B
  ring

end
end DiffusionLower.Revision20261203
