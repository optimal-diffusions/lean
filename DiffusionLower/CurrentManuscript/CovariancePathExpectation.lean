import DiffusionLower.CurrentManuscript.CovariancePathAverage

/-! The expected covariance occupation follows from genuine one-time laws and Cauchy--Schwarz. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 800000

theorem expected_covariance_occupation_le_information {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b : ℝ} (hab : a≤b) (Z : ℝ → Ω → E)
    (mZ : Measurable (Function.uncurry Z)) (law : ∀t∈Icc a b,P.map (Z t)=outputLaw μ t) :
    Integrable (fun ω => ∫t in a..b,sqrt (covarianceEnergy μ t (Z t ω))) P ∧
      (∫ω,(∫t in a..b,sqrt (covarianceEnergy μ t (Z t ω))) ∂P)≤
        sqrt ((b-a)*(channelMutualInformation μ b).toReal) := by
  let T := volume.restrict (Ioc a b)
  let N := T.prod P
  let _ : IsFiniteMeasure T := by dsimp [T]; infer_instance
  let _ : IsFiniteMeasure N := by dsimp [N]; infer_instance
  let F : ℝ × Ω → ℝ := fun p => covarianceEnergy μ p.1 (Z p.1 p.2)
  let f : ℝ × Ω → ℝ := fun p => sqrt (F p)
  obtain ⟨hE,hAverage⟩ := covariance_path_energy_average P μ hμ hab Z mZ law
  change Integrable F N at hE
  let g : ℝ × Ω → ℝ × E := fun p => (p.1,Z p.1 p.2)
  have hg : Measurable g := measurable_fst.prodMk mZ
  have hMF : Measurable F := by
    change Measurable ((fun p : ℝ × E => covarianceEnergy μ p.1 p.2) ∘ g)
    exact (measurable_joint_covariance_energy μ).comp hg
  have hMf : Measurable f := hMF.sqrt
  have hSq (p : ℝ × Ω) : f p^2=F p := sq_sqrt (covarianceEnergy_nonneg μ _ _)
  have hFi : Integrable (fun p => f p^2) N := by simp_rw [hSq]; exact hE
  have hMem : MemLp f 2 N := (memLp_two_iff_integrable_sq hMf.aestronglyMeasurable).2 hFi
  have hfi : Integrable f N := hMem.integrable (by norm_num)
  have hPath : Integrable (fun ω => ∫t in a..b,f (t,ω)) P := by
    simpa only [intervalIntegral.integral_of_le hab] using hfi.integral_prod_right
  have hMass : N.real univ=b-a := by
    change ((T.prod P) univ).toReal=b-a
    rw [← univ_prod_univ,Measure.prod_prod]
    simp only [T,measure_univ,mul_one,Measure.restrict_apply_univ,
      Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  have hEnergy : (∫p,F p ∂N)=∫t in a..b,averagedCovarianceEnergy μ t := by
    rw [integral_prod_symm _ hE]
    simpa only [intervalIntegral.integral_of_le hab] using hAverage
  have hOne : MemLp (fun _ : ℝ × Ω => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) N := by
    exact memLp_const 1
  have hMem' : MemLp f (ENNReal.ofReal (2:ℝ)) N := by simpa only [ENNReal.ofReal_ofNat] using hMem
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.2 ⟨by norm_num,by norm_num⟩ : (2:ℝ).HolderConjugate 2)
    (ae_of_all N fun p => sqrt_nonneg (F p)) (ae_of_all N fun _ => zero_le_one) hMem' hOne
  simp only [Real.rpow_two,mul_one] at hHolder
  change (∫p,f p ∂N)≤(∫p,f p^2 ∂N)^(1/(2:ℝ))*(∫_ : ℝ × Ω,(1:ℝ)^2 ∂N)^(1/(2:ℝ)) at hHolder
  have hCS : (∫p,f p ∂N)≤sqrt (∫p,F p ∂N)*sqrt (b-a) := by
    simpa only [mul_one,Real.rpow_two,← Real.sqrt_eq_rpow,one_pow,integral_const,
      smul_eq_mul,hSq,hMass] using hHolder
  have hE0 : 0≤∫p,F p ∂N := integral_nonneg (fun _ => covarianceEnergy_nonneg μ _ _)
  rw [← sqrt_mul hE0] at hCS
  have hBound : (∫p,f p ∂N)≤sqrt ((b-a)*(channelMutualInformation μ b).toReal) := by
    apply hCS.trans
    apply sqrt_le_sqrt
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hEnergy.le.trans (integrated_covariance_energy_le_information μ hμ a b))
      (sub_nonneg.2 hab)
  refine ⟨hPath,?_⟩
  change (∫ω,(∫t in a..b,f (t,ω)) ∂P)≤_
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [← integral_prod_symm _ hfi]
  exact hBound

end DiffusionLower.CurrentManuscript
