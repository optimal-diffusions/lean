import DiffusionLower.CurrentManuscript.InformationEnergyComparison

/-! Actual one-time channel laws identify the expected integrated covariance energy. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 600000

theorem measurable_joint_covariance_energy (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ × E => covarianceEnergy μ p.1 p.2) := by
  let g : (E →L[ℝ] E) → ℝ := fun C => operatorTrace (C.comp C)
  have hg : Continuous g := by dsimp [g]; fun_prop
  change Measurable (g ∘ (fun p : ℝ × E => posteriorCovariance μ p.1 p.2))
  exact hg.measurable.comp (measurable_posteriorCovariance μ)

theorem covariance_path_energy_average {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a b : ℝ} (hab : a≤b) (Z : ℝ → Ω → E)
    (mZ : Measurable (Function.uncurry Z))
    (law : ∀t∈Icc a b,P.map (Z t)=outputLaw μ t) :
    let T := volume.restrict (Ioc a b)
    let F : ℝ × Ω → ℝ := fun p => covarianceEnergy μ p.1 (Z p.1 p.2)
    Integrable F (T.prod P) ∧
      (∫ω,(∫t in a..b,F (t,ω)) ∂P)=∫t in a..b,averagedCovarianceEnergy μ t := by
  intro T F
  let g : ℝ × Ω → ℝ × E := fun p => (p.1,Z p.1 p.2)
  have hg : Measurable g := measurable_fst.prodMk mZ
  have hF : Measurable F := by
    change Measurable ((fun p : ℝ × E => covarianceEnergy μ p.1 p.2) ∘ g)
    exact (measurable_joint_covariance_energy μ).comp hg
  have hZt (t : ℝ) : Measurable (Z t) := mZ.comp measurable_prodMk_left
  have hCov (t : ℝ) : Measurable (covarianceEnergy μ t) := measurable_covarianceEnergy μ t
  have hInt {t : ℝ} (ht : t∈Icc a b) : Integrable (fun ω => F (t,ω)) P := by
    have hh : Integrable (covarianceEnergy μ t) (P.map (Z t)) :=
      (law t ht).symm ▸ integrable_covarianceEnergy μ t
    exact hh.comp_measurable (hZt t)
  have hMean {t : ℝ} (ht : t∈Icc a b) : (∫ω,F (t,ω) ∂P)=averagedCovarianceEnergy μ t := by
    change (∫ω,covarianceEnergy μ t (Z t ω) ∂P)=_
    rw [← integral_map (hZt t).aemeasurable (hCov t).aestronglyMeasurable,law t ht]
    rfl
  have hMeanNorm {t : ℝ} (ht : t∈Icc a b) : (∫ω,‖F (t,ω)‖ ∂P)=averagedCovarianceEnergy μ t := by
    have hn (ω : Ω) : ‖F (t,ω)‖=F (t,ω) := Real.norm_of_nonneg (covarianceEnergy_nonneg μ _ _)
    simp_rw [hn]
    exact hMean ht
  have hAvg : Integrable (averagedCovarianceEnergy μ) T :=
    ((continuous_averagedCovarianceEnergy μ hμ).intervalIntegrable a b).1
  have hTime : ∀ᵐ t ∂T,t∈Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hProd : Integrable F (T.prod P) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨hTime.mono (fun t ht => hInt ⟨ht.1.le,ht.2⟩),?_⟩
    apply hAvg.congr
    filter_upwards [hTime] with t ht
    exact (hMeanNorm ⟨ht.1.le,ht.2⟩).symm
  refine ⟨hProd,?_⟩
  simp only [intervalIntegral.integral_of_le hab]
  rw [← integral_integral_swap hProd]
  apply integral_congr_ae
  filter_upwards [hTime] with t ht
  exact hMean ⟨ht.1.le,ht.2⟩

end DiffusionLower.CurrentManuscript
