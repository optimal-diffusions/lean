import SqrtDiffusion.Diffusion.DyadicOperatorIntegral

/-! # Literal drift-cell quadrature for interval-integrable drift

Only the operator is sampled at left endpoints. The drift remains inside each
Bochner integral and need not be continuous. Existing continuous-drift APIs are unchanged. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter
open scoped Topology BigOperators
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem intervalIntegrable_operator_apply {A : ℝ → V →L[ℝ] ℝ}
    {v : ℝ → V} {s t : ℝ} (hA : Continuous A)
    (hv : IntervalIntegrable v volume s t) :
    IntervalIntegrable (fun u => A u (v u)) volume s t := by
  obtain ⟨C,hC⟩ := isCompact_uIcc.bddAbove_image hA.norm.continuousOn
  rw [intervalIntegrable_iff] at hv ⊢
  have hm := (show Continuous (fun p : (V →L[ℝ] ℝ) × V => p.1 p.2) by fun_prop).comp_aestronglyMeasurable
    (hA.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  apply (hv.norm.const_mul C).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC ⟨u,uIoc_subset_uIcc hu,rfl⟩) (norm_nonneg _))

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem integrable_dyadic_cell {v : ℝ → V} {s t : ℝ}
    (hv : IntervalIntegrable v volume s t) (hst : s ≤ t)
    (n k : ℕ) (hk : k < 2^n) :
    IntervalIntegrable v volume (dyadicMeshPoint s t n k) (dyadicMeshPoint s t n (k+1)) := by
  apply hv.mono_set
  rw [uIcc_of_le hst, uIcc_of_le (monotone_dyadicMeshPoint hst n (Nat.le_succ k))]
  exact Icc_subset_Icc (dyadicMeshPoint_mem hst n k hk.le).1
    (dyadicMeshPoint_mem hst n (k+1) (by omega)).2

theorem dyadicLeftOperatorIntegral_error_le_of_intervalIntegrable {A : ℝ → V →L[ℝ] ℝ} {v : ℝ → V}
    {s t ε : ℝ} (hA : Continuous A) (hv : IntervalIntegrable v volume s t) (hst : s≤t) (n : ℕ)
    (hosc : ∀ k<2^n,∀ u∈Icc (dyadicMeshPoint s t n k) (dyadicMeshPoint s t n (k+1)),
      ‖A (dyadicMeshPoint s t n k)-A u‖≤ε) :
    ‖dyadicLeftOperatorIntegral A v s t n-∫ u in s..t,A u (v u)‖≤ε*(∫ u in s..t,‖v u‖) := by
  have hc (k : ℕ) : dyadicMeshPoint s t n k≤dyadicMeshPoint s t n (k+1) :=
    monotone_dyadicMeshPoint hst n (Nat.le_succ k)
  have hAv := intervalIntegrable_operator_apply hA hv
  have hcell (k : ℕ) (hk : k<2^n) :
      ‖A (dyadicMeshPoint s t n k) (∫ u in dyadicMeshPoint s t n k..dyadicMeshPoint s t n (k+1),v u)-
        ∫ u in dyadicMeshPoint s t n k..dyadicMeshPoint s t n (k+1),A u (v u)‖≤
        ε*(∫ u in dyadicMeshPoint s t n k..dyadicMeshPoint s t n (k+1),‖v u‖) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (integrable_dyadic_cell hv hst n k hk)]
    rw [← intervalIntegral.integral_sub (intervalIntegrable_operator_apply continuous_const (integrable_dyadic_cell hv hst n k hk))
      (integrable_dyadic_cell hAv hst n k hk)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (hc k)
      (f := fun u => A (dyadicMeshPoint s t n k) (v u)-A u (v u))
      (g := fun u => ε*‖v u‖) (Filter.Eventually.of_forall (fun u hu => ?_))
      ((integrable_dyadic_cell hv hst n k hk).norm.const_mul _)
    · simpa only [intervalIntegral.integral_const_mul] using hb
    · calc
        _ = ‖(A (dyadicMeshPoint s t n k)-A u) (v u)‖ := rfl
        _ ≤ ‖A (dyadicMeshPoint s t n k)-A u‖*‖v u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (hosc k hk u ⟨hu.1.le,hu.2⟩) (norm_nonneg _)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := dyadicMeshPoint s t n) (n := 2^n) (f := fun u => A u (v u)) (fun k hk => integrable_dyadic_cell hAv hst n k hk)
  simp only [dyadicMeshPoint_zero,dyadicMeshPoint_last] at hsplit
  rw [dyadicLeftOperatorIntegral,← hsplit,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun k hk => hcell k (Finset.mem_range.mp hk))).trans_eq
  rw [← Finset.mul_sum]
  have hn := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := dyadicMeshPoint s t n) (n := 2^n) (f := fun u => ‖v u‖) (fun k hk => (integrable_dyadic_cell hv hst n k hk).norm)
  simpa only [dyadicMeshPoint_zero,dyadicMeshPoint_last] using congrArg (fun θ : ℝ => ε*θ) hn

theorem dyadicLeftOperatorIntegral_norm_le_of_intervalIntegrable {A : ℝ → V →L[ℝ] ℝ} {v : ℝ → V}
    {s t C : ℝ} (hv : IntervalIntegrable v volume s t) (hst : s≤t) (n : ℕ)
    (hbound : ∀ u∈Icc s t,‖A u‖≤C) :
    ‖dyadicLeftOperatorIntegral A v s t n‖≤C*(∫ u in s..t,‖v u‖) := by
  have hcell (k : ℕ) (hk : k<2^n) :
      ‖A (dyadicMeshPoint s t n k) (∫ u in dyadicMeshPoint s t n k..dyadicMeshPoint s t n (k+1),v u)‖≤
        C*(∫ u in dyadicMeshPoint s t n k..dyadicMeshPoint s t n (k+1),‖v u‖) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (integrable_dyadic_cell hv hst n k hk)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (monotone_dyadicMeshPoint hst n (Nat.le_succ k))
      (f := fun u => A (dyadicMeshPoint s t n k) (v u)) (g := fun u => C*‖v u‖)
      (Filter.Eventually.of_forall (fun u _ =>
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (hbound _ (dyadicMeshPoint_mem hst n k hk.le)) (norm_nonneg _))))
      ((integrable_dyadic_cell hv hst n k hk).norm.const_mul _)
    simpa only [intervalIntegral.integral_const_mul] using hb
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun k hk => hcell k (Finset.mem_range.mp hk))).trans_eq
  rw [← Finset.mul_sum]
  have hn := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := dyadicMeshPoint s t n) (n := 2^n) (f := fun u => ‖v u‖) (fun k hk => (integrable_dyadic_cell hv hst n k hk).norm)
  simpa only [dyadicMeshPoint_zero,dyadicMeshPoint_last] using congrArg (fun θ : ℝ => C*θ) hn

theorem tendsto_dyadicLeftOperatorIntegral_of_intervalIntegrable {A : ℝ → V →L[ℝ] ℝ} {v : ℝ → V}
    {s t : ℝ} (hA : Continuous A) (hv : IntervalIntegrable v volume s t) (hst : s≤t) :
    Tendsto (dyadicLeftOperatorIntegral A v s t) atTop (𝓝 (∫ u in s..t,A u (v u))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let I := ∫ u in s..t,‖v u‖
  have hI : 0≤I := intervalIntegral.integral_nonneg hst (fun _ _ => norm_nonneg _)
  have hbase : 0<ε/(I+1) := div_pos hε (by linarith)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hA.continuousOn) _ hbase
  filter_upwards [(tendsto_dyadicMeshWidth s t).eventually (gt_mem_nhds hδ)] with n hn
  have hosc : ∀ k<2^n,∀ u∈Icc (dyadicMeshPoint s t n k) (dyadicMeshPoint s t n (k+1)),
      ‖A (dyadicMeshPoint s t n k)-A u‖≤ε/(I+1) := by
    intro k hk u hu
    have hl := dyadicMeshPoint_mem hst n k hk.le
    have hr := dyadicMeshPoint_mem hst n (k+1) (by omega)
    have hu' : u∈Icc s t := ⟨hl.1.trans hu.1,hu.2.trans hr.2⟩
    have hd : dist (dyadicMeshPoint s t n k) u<δ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.1)]
      have he := dyadicMeshPoint_succ_sub s t n k
      linarith [hu.2]
    simpa only [dist_eq_norm] using (hmod _ hl _ hu' hd).le
  rw [Real.dist_eq,← Real.norm_eq_abs]
  apply (dyadicLeftOperatorIntegral_error_le_of_intervalIntegrable hA hv hst n hosc).trans_lt
  change ε/(I+1)*I<ε
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by linarith : 0<I+1)).mpr
  nlinarith

end SqrtDiffusion.Diffusion
