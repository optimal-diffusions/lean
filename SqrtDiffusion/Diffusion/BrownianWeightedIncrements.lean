import SqrtDiffusion.Diffusion.GaussianIncrementMoments

/-! # Earlier-weighted moments use the entire actual future increment law -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

local instance : DecidableEq ι := Classical.decEq ι

private theorem integral_coordinateIncrement_mul_path (hab : a≤b)
    {s t : Icc a b} (hst : s≤t) (i j : ι) :
    (∫ w : VectorPath a b ι,(w t i-w s i)*(w t j-w s j) ∂vectorPathLaw hab ι)=
      if i=j then t.val-s.val else 0 := by
  classical
  let times : Fin 2 → Icc a b := ![s,t]
  have ht : Monotone (fun k => (times k).val) := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [times]
  have hGi := (incrementValues_hasGaussianLaw (ι := ι) hab 1 times).eval ((0:Fin 1),i)
  have hGj := (incrementValues_hasGaussianLaw (ι := ι) hab 1 times).eval ((0:Fin 1),j)
  have h := incrementValues_covariance hab 1 times ht ((0:Fin 1),i) ((0:Fin 1),j)
  rw [covariance_eq_sub hGi.memLp_two hGj.memLp_two,
    incrementValues_mean,incrementValues_mean,zero_mul,sub_zero] at h
  simpa [noisePathLaw_one,incrementValues,times] using h

theorem integral_brownianCoordinateIncrement_mul (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i j : ι) :
    (∫ ω,brownianCoordinateIncrement s t i ω*brownianCoordinateIncrement s t j ω
      ∂μ.prod (vectorPathLaw hab ι))=if i=j then t.val-s.val else 0 := by
  classical
  change (∫ ω : H × VectorPath a b ι,(ω.2 t i-ω.2 s i)*(ω.2 t j-ω.2 s j)
    ∂μ.prod (vectorPathLaw hab ι))=_
  rw [integral_fun_snd (μ := μ) (ν := vectorPathLaw hab ι)
    (fun w : VectorPath a b ι => (w t i-w s i)*(w t j-w s j)),
    probReal_univ,one_smul,integral_coordinateIncrement_mul_path hab hst i j]

theorem indepFun_history_coordinateIncrement_mul (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i j : ι) {X : Type*} [MeasurableSpace X]
    (C : H × VectorPath a b ι → X) (hC : Measurable[brownianHistoryFiltration hab s] C) :
    IndepFun C (fun ω => brownianCoordinateIncrement s t i ω*brownianCoordinateIncrement s t j ω)
      (μ.prod (vectorPathLaw hab ι)) := by
  have hE (k : ι) : Measurable (fun w : VectorPath s.val b ι => w ⟨t.val,hst,t.2.2⟩ k) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℝ) k).measurable.comp (ContinuousMap.measurable_eval _)
  exact (indepFun_history_measurable_future hab μ s C hC).comp measurable_id ((hE i).mul (hE j))

theorem brownianHistory_quadratic_crossTerm (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i j : ι) (C : H × VectorPath a b ι → ℝ)
    (hC : Measurable[brownianHistoryFiltration hab s] C) {M : ℝ}
    (hbound : ∀ ω,|C ω|≤M) :
    Integrable (fun ω => C ω*brownianCoordinateIncrement s t i ω*brownianCoordinateIncrement s t j ω)
      (μ.prod (vectorPathLaw hab ι)) ∧
      (∫ ω,C ω*brownianCoordinateIncrement s t i ω*brownianCoordinateIncrement s t j ω
        ∂μ.prod (vectorPathLaw hab ι))=
        (∫ ω,C ω ∂μ.prod (vectorPathLaw hab ι))*(if i=j then t.val-s.val else 0) := by
  have hCm : Measurable C := hC.mono ((brownianHistoryFiltration hab).le s) (le_refl _)
  have hC2 : MemLp C 2 (μ.prod (vectorPathLaw hab ι)) :=
    MemLp.of_bound hCm.aestronglyMeasurable M (Filter.Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hbound ω))
  have hI := indepFun_history_coordinateIncrement_mul hab μ hst i j C hC
  have hi := memLp_brownianCoordinateIncrement_two hab μ hst i
  have hj := memLp_brownianCoordinateIncrement_two hab μ hst j
  have hprod := hi.integrable_mul hj
  have hint := hI.integrable_mul (hC2.integrable (by norm_num)) hprod
  have he := hI.integral_mul_eq_mul_integral hC2.aestronglyMeasurable hprod.aestronglyMeasurable
  rw [integral_brownianCoordinateIncrement_mul hab μ hst i j] at he
  refine ⟨?_,by simpa only [Pi.mul_apply,mul_assoc] using he⟩
  convert hint using 1
  funext ω
  exact mul_assoc _ _ _

end SqrtDiffusion.Diffusion
