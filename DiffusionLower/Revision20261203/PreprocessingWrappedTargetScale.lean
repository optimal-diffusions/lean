import DiffusionLower.Revision20261203.PreprocessingWrappedTargetGateMass
import DiffusionLower.Cloud.Witness

/-! Literal variance-one source masses with the genuine hard Gaussian
competition and periodic radius 2√m. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Metric Real
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3000000

theorem actual_wrapped_radius_two_sqrt_gaussian_mass (m : ℕ) :
    ENNReal.ofReal (1-(2/exp 1)^((m:ℝ)/2)) ≤
      stdGaussian (Euc m) (closedBall 0 (2*sqrt m)) := by
  let G := stdGaussian (Euc m)
  let E := closedBall (0:Euc m) (2*sqrt m)
  have hSub : Eᶜ ⊆ {g : Euc m | (2*m:ℝ)≤‖g‖^2} := by
    intro x hx
    have H : 2*sqrt (m:ℝ)<‖x‖ := by
      simpa only [E,mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hx
    have W := (sq_le_sq₀ (show 0≤2*sqrt (m:ℝ) by positivity) (norm_nonneg x)).2 H.le
    rw [mul_pow,sq_sqrt (by positivity : 0≤(m:ℝ))] at W
    change (2*m:ℝ)≤‖x‖^2
    nlinarith only [W,show 0≤(m:ℝ) by positivity]
  have hP : G Eᶜ≤ENNReal.ofReal ((2/exp 1)^((m:ℝ)/2)) := by
    refine (measure_mono hSub).trans ?_
    have H := ENNReal.ofReal_le_ofReal (Cloud.gaussian_normSq_tail m)
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at H
    exact H
  change _≤G E
  rw [←compl_compl E,measure_compl (measurableSet_closedBall.compl) (measure_ne_top _ _),measure_univ]
  rw [←ENNReal.ofReal_one,ENNReal.ofReal_sub (p:=1) (q:=(2/exp 1)^((m:ℝ)/2)) (by positivity)]
  exact tsub_le_tsub_left hP _

variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

theorem actual_wrapped_isolated_label_and_cloud_mass
    (c : I → Euc r) (j : I) [Nonempty {i : I // i≠j}]
    {s V : ℝ} (hs : 0<s) (hSep : ∀ i≠j,s≤‖c i-c j‖^2) (hV : 1≤V)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (h1 : ∀ w≥1,χ w=1) :
    let A := fun y => χ (V-wrappedLabelConeMaximum c j y)
    let b₀ := ENNReal.ofReal ((Fintype.card I:ℝ)*exp (-s/64))
    let b₁ := (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (exp (-(V-1)^2/2))
    (1/2:ℝ≥0∞)*((1-b₀)-b₁) ≤ smoothed
      ((physicalShiftGaussian 1 (c j)).withDensity (fun y => ENNReal.ofReal (A y/2))) 1
        {z | isolatedLabel c z j} := by
  intro A b₀ b₁
  let P := physicalShiftGaussian 1 (c j)
  let _ : IsProbabilityMeasure P := physicalShiftGaussian_probability (by norm_num) _
  let E := {y | wrappedLabelConeMaximum c j y≤V-1}
  let L := {z | isolatedLabel c z j}
  have hSm : Measurable (wrappedLabelConeMaximum c j) :=
    (gaussianHardMaximum_continuous _ _).measurable
  have hE : MeasurableSet E := measurableSet_le hSm measurable_const
  have hL : MeasurableSet L := measurableSet_isolatedLabel c j
  have hA : Measurable A := hχ.comp (hSm.const_sub V)
  have hA1 : ∀ y∈E,A y=1 := by
    intro y hy
    apply h1
    change wrappedLabelConeMaximum c j y≤V-1 at hy
    linarith only [hy]
  have hEerr : P Eᶜ≤b₁ := by
    have hES : Eᶜ = {y | V-1<wrappedLabelConeMaximum c j y} := by
      ext y; simp only [E,mem_compl_iff,mem_ofPred_eq,not_le]
    rw [hES]
    apply wrapped_clean_label_max_tail c j _ (by linarith)
    intro i hi H
    have Z := hSep i hi
    rw [H,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] at Z
    exact (hs.not_ge Z).elim
  have hPL : smoothed P 1 =smoothed (Measure.dirac (c j)) 2 := by
    rw [show (2:ℝ)=1+1 by norm_num]
    exact wrapped_shift_label_smoothing_exact _ zero_lt_one
  have hLerr : smoothed P 1 Lᶜ≤b₀ := by
    rw [hPL]
    have hLC : Lᶜ = {z | ¬isolatedLabel c z j} := by
      ext z
      simp only [L,mem_compl_iff,mem_ofPred_eq]
    rw [hLC]
    simpa only [b₀,show (32:ℝ)*2=64 by norm_num] using
      true_smoothed_label_failure c j hs (by norm_num : (0:ℝ)<2) hSep
  let _ : IsProbabilityMeasure (smoothed P 1) := isProbabilityMeasure_smoothed _ _
  have hMass : 1-b₀≤smoothed P 1 L := by
    rw [←compl_compl L,measure_compl hL.compl (measure_ne_top _ _),measure_univ]
    exact tsub_le_tsub_left hLerr _
  exact wrapped_clean_gate_loss_bound P A hA E L hE hL hA1 hMass hEerr

end
end DiffusionLower.Revision20261203
