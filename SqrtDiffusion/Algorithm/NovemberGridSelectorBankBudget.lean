import SqrtDiffusion.Algorithm.NovemberGridSelectorClock

/-! A union bound for probes with a common random starting point,
before the adaptive selector sees the bank. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem bank_reject_le {q : ℕ}
    (M : Measure E) [IsFiniteMeasure M] (B : Set (E × E))
    (hB : MeasurableSet B) :
    (M.prod (probeLaw q)) {p : E × (Fin q → E) | ∃ j, (p.1,p.2 j) ∈ B}
      ≤ (q : ℝ≥0∞) * (M.prod (stdGaussian E)) B := by
  let L := M.prod (probeLaw (ι := ι) q)
  let r : Fin q → E × (Fin q → E) → E × E := fun j p => (p.1,p.2 j)
  have hm (j : Fin q) : Measurable (r j) :=
    measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  have hmap (j : Fin q) : L.map (r j) = M.prod (stdGaussian E) := by
    have hh := Measure.map_prod_map M (probeLaw (ι := ι) q) measurable_id (measurable_pi_apply j)
    have he : (probeLaw (ι := ι) q).map (fun g : Fin q → E => g j) = stdGaussian E :=
      (measurePreserving_eval (fun _ : Fin q => stdGaussian E) j).map_eq
    rw [Measure.map_id, he] at hh
    exact hh.symm
  have hU : {p : E × (Fin q → E) | ∃ j, (p.1,p.2 j) ∈ B} =
      ⋃ j : Fin q, r j ⁻¹' B := by ext p; simp [r]
  rw [hU]
  change L (⋃ j : Fin q, r j ⁻¹' B) ≤ _
  calc
    _ ≤ ∑' j : Fin q, L (r j ⁻¹' B) := measure_iUnion_le _
    _ = _ := by
      simp only [← Measure.map_apply (hm _) hB, hmap, tsum_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem actualBank_not_retained_le {q : ℕ}
    (M : Measure E) [IsFiniteMeasure M] (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s a : ℝ) :
    (M.prod (probeLaw q)) {p : E × (Fin q → E) |
      ¬ ∀ j, (p.1,p.2 j) ∈ actualRetention prior oracle s a}
      ≤ (q : ℝ≥0∞) * (M.prod (stdGaussian E)) (actualRetention prior oracle s a)ᶜ := by
  have hA : MeasurableSet (actualRetention prior oracle s a) :=
    Oracle.measurableSet_estimateQueryRetention prior s a id _ _ measurable_id measurable_const
      (measurable_cachedMean oracle ho s)
  simpa only [not_forall, mem_compl_iff] using bank_reject_le (q := q) M _ hA.compl

/-- Dimension-free Chernoff bound for the linear Gaussian retention test.
The parameter is kept explicit so the caller can trade it against the clock
and the actual cached-mean error. -/
theorem gaussianInner_reject_le (z : E) (t : ℝ) (ht : 0 ≤ t) :
    (stdGaussian E) {g : E | 1 < ⟪g,z⟫}
      ≤ ENNReal.ofReal (Real.exp (-t + ‖z‖ ^ 2 * t ^ 2 / 2)) := by
  let L : StrongDual ℝ E := innerSL ℝ z
  let μ := stdGaussian E
  let v : NNReal := (‖z‖ ^ 2).toNNReal
  have hv : (v : ℝ) = ‖z‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hL : Measurable L := L.continuous.measurable
  have hvar : Var[L; μ] = ‖z‖ ^ 2 := by
    rw [variance_dual_stdGaussian, innerSL_apply_norm]
  have he : μ.map L = gaussianReal 0 v := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, hvar]
  have hLaw : HasLaw L (gaussianReal 0 v) μ := ⟨hL.aemeasurable, he⟩
  have hin : Integrable (fun g => Real.exp (t * L g)) μ := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
    rw [← he] at h
    exact h.comp_measurable hL
  have hc := measure_ge_le_exp_mul_mgf (X := L) (μ := μ) 1 ht hin
  rw [mgf_gaussianReal hLaw, hv, zero_mul, zero_add, mul_one, ← Real.exp_add] at hc
  have hmeasure : μ {g | 1 ≤ L g} ≤
      ENNReal.ofReal (Real.exp (-t + ‖z‖ ^ 2 * t ^ 2 / 2)) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal hc
  refine (measure_mono ?_).trans hmeasure
  intro g hg
  change 1 < ⟪g,z⟫ at hg
  change 1 ≤ ⟪z,g⟫
  rw [real_inner_comm]
  exact hg.le

/-- A bound on the actual cached shift yields an exponential preselection
failure budget on the full bank, under the unnormalized start measure. -/
theorem actualBank_not_retained_chernoff {q : ℕ}
    (M : Measure E) [IsFiniteMeasure M] (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s a L c : ℝ)
    (hL : 0 < L) (hc : 0 < c)
    (hsmall : ∀ᵐ z ∂M, ‖Oracle.estimateHistoryShift prior s a id
      (fun _ : E => (0 : E)) (cachedMean oracle s) z‖ ^ 2 ≤ c/L) :
    (M.prod (probeLaw q)) {p : E × (Fin q → E) |
      ¬ ∀ j, (p.1,p.2 j) ∈ actualRetention prior oracle s a}
      ≤ (q : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-L / (2*c))) * M Set.univ) := by
  have hA : MeasurableSet (actualRetention prior oracle s a) :=
    Oracle.measurableSet_estimateQueryRetention prior s a id _ _ measurable_id measurable_const
      (measurable_cachedMean oracle ho s)
  let D : E → E := Oracle.estimateHistoryShift prior s a id
      (fun _ : E => (0 : E)) (cachedMean oracle s)
  let t : ℝ := L/c
  have ht : 0 ≤ t := div_nonneg hL.le hc.le
  refine (actualBank_not_retained_le M prior oracle ho s a).trans (mul_le_mul' le_rfl ?_)
  rw [Measure.prod_apply hA.compl]
  calc
    _ ≤ ∫⁻ _ : E, ENNReal.ofReal (Real.exp (-L / (2*c))) ∂M := by
      apply lintegral_mono_ae
      filter_upwards [hsmall] with z hz
      have hset : Prod.mk z ⁻¹' (actualRetention prior oracle s a)ᶜ =
          {g : E | 1 < ⟪g,D z⟫} := by
        ext g
        simp [actualRetention, Oracle.estimateQueryRetention, D, not_le]
      rw [hset]
      refine (gaussianInner_reject_le (D z) t ht).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      change ‖D z‖ ^ 2 ≤ c/L at hz
      have hb := mul_le_mul_of_nonneg_right hz (sq_nonneg t)
      have he : -t + (c/L) * t ^ 2 / 2 = -L / (2*c) := by
        dsimp [t]
        field_simp [ne_of_gt hL, ne_of_gt hc]
        ring
      rw [← he]
      linarith
    _ = _ := lintegral_const _

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
