import DiffusionLower.Revision20261203.PreprocessingWrappedTargetLedger

/-! Target cloud-gate mass under the original label draw and Gaussian
noise. Discard only the true clean-gate failure probability. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2600000

variable {r : ℕ}

theorem wrapped_clean_gate_loss_bound (μ : Measure (Euc r)) [IsProbabilityMeasure μ]
    (A : Euc r → ℝ) (_hA : Measurable A)
    (good L : Set (Euc r)) (hg : MeasurableSet good) (_hL : MeasurableSet L)
    (hOne : ∀ x∈good,A x=1) {t : ℝ} {p ε : ℝ≥0∞}
    (hp : p ≤ smoothed μ t L) (hε : μ goodᶜ≤ε) :
    (1/2:ℝ≥0∞)*(p-ε) ≤ smoothed (μ.withDensity (fun y => ENNReal.ofReal (A y/2))) t L := by
  let M := μ.withDensity (fun y => ENNReal.ofReal (A y/2))
  let ρ := μ.restrict good
  let ν := μ.restrict goodᶜ
  let F := fun p : Euc r × Euc r => p.1+sqrt t • p.2
  let G := stdGaussian (Euc r)
  have hF : Measurable F := by unfold F; fun_prop
  have hM : (1/2:ℝ≥0∞) • ρ ≤ M := by
    rw [Measure.le_iff]
    intro E hE
    rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ hE]
    have H : (∫⁻ y in E, good.indicator (fun _ => (1/2:ℝ≥0∞)) y ∂μ) =
        (1/2:ℝ≥0∞)*ρ E := by
      rw [lintegral_indicator_const hg,Measure.restrict_apply hg,Measure.restrict_apply hE,inter_comm]
    rw [← H]
    apply lintegral_mono
    intro y
    by_cases H : y∈good
    · simp only [indicator_of_mem H,hOne y H]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one]
      norm_num
    · rw [indicator_of_notMem H]
      exact zero_le
  have hS : smoothed μ t = smoothed ρ t+smoothed ν t := by
    have H : μ=ρ+ν := (Measure.restrict_add_restrict_compl hg).symm
    unfold smoothed
    rw [H,Measure.add_prod,Measure.map_add _ _ hF]
  have hn : smoothed ν t L≤ε := by
    apply (measure_mono (subset_univ _)).trans
    change (ν.prod G).map F univ≤_
    rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ,
      ← univ_prod_univ,Measure.prod_prod,show G univ=1 from measure_univ,mul_one]
    exact (by simpa only [ν,Measure.restrict_apply MeasurableSet.univ,univ_inter] using hε)
  have hρ : p-ε≤smoothed ρ t L := by
    apply tsub_le_iff_right.2
    rw [hS,Measure.add_apply] at hp
    exact hp.trans (add_le_add_right hn _)
  have hEnd : smoothed ((1/2:ℝ≥0∞) • ρ) t ≤ smoothed M t := by
    change (((1/2:ℝ≥0∞) • ρ).prod G).map F ≤ (M.prod G).map F
    exact Measure.map_mono (Measure.prod_mono hM le_rfl) hF
  have hScl : smoothed ((1/2:ℝ≥0∞) • ρ) t =(1/2:ℝ≥0∞) • smoothed ρ t := by
    change (((1/2:ℝ≥0∞) • ρ).prod G).map F=(1/2:ℝ≥0∞) • (ρ.prod G).map F
    rw [Measure.prod_smul_left,Measure.map_smul _ hF.aemeasurable]
  exact (mul_le_mul' le_rfl hρ).trans (by
    rw [hScl] at hEnd
    have H := hEnd L
    rw [Measure.smul_apply,smul_eq_mul] at H
    exact H)

theorem wrapped_shift_label_smoothing_exact (center : Euc r) {t : ℝ} (ht : 0<t) :
    smoothed (physicalShiftGaussian 1 center) t=smoothed (Measure.dirac center) (1+t) := by
  have hLo : physicalShiftGaussian 1 center=smoothed (Measure.dirac center) 1 :=
    (Ambiguity.smoothed_dirac_eq_withDensity (by norm_num) center).symm
  let _ : IsProbabilityMeasure (smoothed (Measure.dirac center) 1) := by
    rw [← hLo]
    exact physicalShiftGaussian_probability (by norm_num) center
  rw [hLo,Dense.PhysicalChannel.smoothed_eq_withDensity _ ht,
    Dense.PhysicalChannel.smoothed_eq_withDensity _ (by positivity : 0<1+t)]
  congr 1
  funext x
  rw [actual_density_after_two_smoothings (Measure.dirac center) (by norm_num) ht x]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem wrapped_clean_label_max_tail (c : I → Euc r) (j : I)
    [Nonempty {i : I // i≠j}] (hSep : ∀ i≠j,c i≠c j) {u : ℝ} (hu : 0≤u) :
    physicalShiftGaussian 1 (c j) {y | u < wrappedLabelConeMaximum c j y}≤
      (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (exp (-u^2/2)) := by
  let P := stdGaussian (Euc r)
  let J := {i : I // i≠j}
  let Z := fun g : Euc r => c j+g
  let S := wrappedLabelConeMaximum c j
  have hP : physicalShiftGaussian 1 (c j)=P.map Z := by
    unfold physicalShiftGaussian
    rw [← Ambiguity.smoothed_dirac_eq_withDensity (by norm_num : (0:ℝ)<1),smoothed_dirac]
    simp only [sqrt_one,one_smul,P,Z]
  have hSm : Measurable S := (gaussianHardMaximum_continuous _ _).measurable
  rw [hP,Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const hSm)]
  have hSub : Z ⁻¹' {y | u<S y}⊆
      ⋃ i : J, {g | u≤⟪wrappedCompetitorDirection c j i.1,g⟫} := by
    intro x hx
    change u<S (c j+x) at hx
    unfold S wrappedLabelConeMaximum at hx
    obtain ⟨i,hi,_⟩ := gaussianHardMaximum_eq_winner
      (fun i : J => wrappedCompetitorDirection c j i.1)
      (fun i => -⟪wrappedCompetitorDirection c j i.1,c j⟫) (c j+x)
    rw [hi,inner_add_right] at hx
    refine mem_iUnion.2 ⟨i,?_⟩
    change u≤⟪wrappedCompetitorDirection c j i.1,x⟫
    linarith only [hx]
  have hl (i : J) : P {g | u≤⟪wrappedCompetitorDirection c j i.1,g⟫}≤ENNReal.ofReal (exp (-u^2/2)) := by
    have H := ENNReal.ofReal_le_ofReal (stdGaussian_direction_upper_tail _
      (wrappedCompetitorDirection_norm c (hSep i.1 i.2)) hu)
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),P] using H
  refine ((measure_mono hSub).trans (measure_iUnion_le _)).trans ?_
  calc
    _ ≤ ∑' _ : J, ENNReal.ofReal (exp (-u^2/2)) := ENNReal.tsum_le_tsum hl
    _ = (Fintype.card J:ℝ≥0∞)*ENNReal.ofReal (exp (-u^2/2)) := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end
end DiffusionLower.Revision20261203
