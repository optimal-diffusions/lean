import DiffusionLower.CurrentManuscript.WrappedTargetTwoPayload

/-! The variance-two target retains the private half of each isolated label. -/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace Set Metric Real
open scoped ENNReal RealInnerProductSpace BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 1600000
variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

theorem current_wrapped_isolated_label_and_cloud_mass_two
    (c : I → Euc r) (j : I) [Nonempty {i : I // i≠j}]
    {s V : ℝ} (hs : 0<s) (hSep : ∀ i≠j,s≤‖c i-c j‖^2) (hV : 1≤V)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (h1 : ∀ w≥1,χ w=1) :
    let A := fun y => χ (V-wrappedLabelConeMaximum c j y)
    let b₀ := ENNReal.ofReal ((Fintype.card I:ℝ)*exp (-s/96))
    let b₁ := (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (exp (-(V-1)^2/2))
    (1/2:ℝ≥0∞)*((1-b₀)-b₁) ≤ smoothed
      ((physicalShiftGaussian 1 (c j)).withDensity (fun y => ENNReal.ofReal (A y/2))) 2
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
  have hPL : smoothed P 2 =smoothed (Measure.dirac (c j)) 3 := by
    rw [show (3:ℝ)=1+2 by norm_num]
    exact wrapped_shift_label_smoothing_exact _ (by norm_num : (0:ℝ)<2)
  have hLerr : smoothed P 2 Lᶜ≤b₀ := by
    rw [hPL]
    have hLC : Lᶜ = {z | ¬isolatedLabel c z j} := by
      ext z
      simp only [L,mem_compl_iff,mem_ofPred_eq]
    rw [hLC]
    simpa only [b₀,show (32:ℝ)*3=96 by norm_num] using
      true_smoothed_label_failure c j hs (by norm_num : (0:ℝ)<3) hSep
  let _ : IsProbabilityMeasure (smoothed P 2) := isProbabilityMeasure_smoothed _ _
  have hMass : 1-b₀≤smoothed P 2 L := by
    rw [←compl_compl L,measure_compl hL.compl (measure_ne_top _ _),measure_univ]
    exact tsub_le_tsub_left hLerr _
  exact wrapped_clean_gate_loss_bound P A hA E L hE hL hA1 hMass hEerr

end DiffusionLower.CurrentManuscript
