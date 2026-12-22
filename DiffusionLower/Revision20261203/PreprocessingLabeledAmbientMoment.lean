import DiffusionLower.Revision20261203.PreprocessingLabeledAmbientPrior
import DiffusionLower.Dense.RevisedOracleEnergy

/-! The original hard labels and payloads satisfy the required actual
ambient support and moment bounds. There is no free moment hypothesis. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1500000

variable {r m M : ℕ}

theorem physical_product_norm_support (A : Measure (Euc r)) (B : Measure (Euc m))
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {K L : ℝ}
    (hK : 0≤K) (hL : 0≤L)
    (ha : ∀ᵐ z ∂A, ‖z‖≤K) (hb : ∀ᵐ x ∂B, ‖x‖≤L) :
    ∀ᵐ y ∂(A.prod B).map (physicalBlockSplit r m).symm,
      ‖y‖≤Real.sqrt (K^2+L^2) := by
  let e := physicalBlockSplit r m
  have hM : MeasurableSet {y : Euc (r+m) | ‖y‖≤Real.sqrt (K^2+L^2)} :=
    measurableSet_le (by fun_prop) measurable_const
  apply (ae_map_iff e.symm.continuous.measurable.aemeasurable hM).2
  have hF : MeasurableSet {p : Euc r × Euc m | ‖e.symm p‖≤Real.sqrt (K^2+L^2)} :=
    e.symm.continuous.measurable hM
  apply (Measure.ae_prod_iff_ae_ae hF).2
  filter_upwards [ha] with z hz
  filter_upwards [hb] with x hx
  have hNorm := physicalBlockSplit_norm_sq (e.symm (z,x))
  change ‖e.symm (z,x)‖^2 = ‖(e (e.symm (z,x))).1‖^2+‖(e (e.symm (z,x))).2‖^2 at hNorm
  rw [e.apply_symm_apply] at hNorm
  have h := add_le_add ((sq_le_sq₀ (norm_nonneg _) hK).2 hz) ((sq_le_sq₀ (norm_nonneg _) hL).2 hx)
  exact (Real.le_sqrt (norm_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).2 (hNorm.trans_le h)

variable {I : Type*} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem ambientLabeledPrior_norm_support (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    {K L : ℝ} (hK : 0≤K) (hL : 0≤L) (hc : ∀ i, ‖c i‖≤K)
    (hb : ∀ i, ∀ᵐ x ∂ν i, ‖x‖≤L) :
    ∀ᵐ y ∂ambientLabeledPrior c ν, ‖y‖≤Real.sqrt (K^2+L^2) := by
  unfold ambientLabeledPrior
  rw [ae_finsetSum_measure_iff]
  intro i _
  have hI := hν i
  let _ : IsProbabilityMeasure (ν i) := hI
  have hd : ∀ᵐ z ∂Measure.dirac (c i), ‖z‖≤K := by
    rw [ae_dirac_eq]
    exact hc i
  exact Measure.ae_smul_measure (physical_product_norm_support _ _ hK hL hd (hb i)) _

theorem ambientLabeledReference_norm_support (c : I → Euc r) (μ : Measure (Euc m))
    [IsProbabilityMeasure μ] {K L : ℝ} (hK : 0≤K) (hL : 0≤L)
    (hc : ∀ i, ‖c i‖≤K) (hb : ∀ᵐ x ∂μ, ‖x‖≤L) :
    ∀ᵐ y ∂ambientLabeledReference c μ, ‖y‖≤Real.sqrt (K^2+L^2) := by
  let _ := uniformPhysicalLabelPrior_probability c
  have ha : ∀ᵐ z ∂uniformPhysicalLabelPrior c, ‖z‖≤K := by
    unfold uniformPhysicalLabelPrior
    rw [ae_finsetSum_measure_iff]
    intro i _
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact hc i
  exact physical_product_norm_support _ _ hK hL ha hb

theorem actualLabeledDensePrior_second_moment_le (c : I → Euc r)
    (books : I → Dense.Revised.Book m M) (hm : 0<m) (hM : 1≤M)
    {K β : ℝ} (hK : 0≤K) (hc : ∀ i, ‖c i‖≤K) (hb : 0≤β) (hb' : β≤1) :
    MemLp id 2 (ambientLabeledDensePrior c books β) ∧
      (∫ y, ‖y‖^2 ∂ambientLabeledDensePrior c books β)≤K^2+m := by
  let ν := fun i => Dense.Revised.prior (books i) β
  have hν (i : I) : IsProbabilityMeasure (ν i) :=
    Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb hb'
  let _ := ambientLabeledPrior_probability c ν hν
  have H : ∀ᵐ y ∂ambientLabeledPrior c ν, ‖y‖≤Real.sqrt (K^2+m) := by
    simpa only [Real.sq_sqrt (by positivity : (0:ℝ)≤m)] using
      ambientLabeledPrior_norm_support c ν hν hK (Real.sqrt_nonneg m) hc
        (fun i => Dense.Revised.ae_norm_prior_le (books i) β)
  change MemLp id 2 (ambientLabeledPrior c ν) ∧ _
  have hL : MemLp id 2 (ambientLabeledPrior c ν) := MemLp.of_bound (by fun_prop) _ H
  refine ⟨hL,?_⟩
  have hSq : ∀ᵐ y ∂ambientLabeledPrior c ν, ‖y‖^2≤K^2+m := by
    filter_upwards [H] with y hy
    have h := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hy
    rw [Real.sq_sqrt (by positivity)] at h
    exact h
  have H' := integral_mono_ae (hL.integrable_norm_pow (by norm_num))
    (integrable_const (K^2+(m:ℝ))) hSq
  rw [integral_const,probReal_univ,one_smul] at H'
  exact H'

end
end DiffusionLower.Revision20261203
