import SqrtDiffusion.Channel.PosteriorCentering
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma posteriorTheta_le_noise_residual (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z x : E) : posteriorTheta μ u z x ≤
      4*(‖z-posteriorMean μ u z‖^2+‖z-Real.exp u • x‖^2) := by
  have h := gaussian_pair_quadratic_le (z-posteriorMean μ u z) (z-Real.exp u • x)
  have he : (z-posteriorMean μ u z)-(z-Real.exp u • x) = posteriorFluctuation μ u z x := by
    unfold posteriorFluctuation; abel
  simpa only [he, posteriorTheta] using h
lemma quadraticWeight_mul_theta_exp_le (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z x : E) : quadraticWeight (Real.exp u) z x *
      Real.exp ((1/32:ℝ)*posteriorTheta μ u z x) ≤ Real.exp (‖z-posteriorMean μ u z‖^2/8) := by
  unfold quadraticWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := posteriorTheta_le_noise_residual μ u z x
  nlinarith [sq_nonneg ‖z-Real.exp u • x‖]
lemma integrable_posterior_theta_exp (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) : Integrable (fun x => Real.exp ((1/32:ℝ)*posteriorTheta μ u z x)) (posterior μ u z) := by
  have hm : Measurable (fun x => posteriorTheta μ u z x) := by
    convert (measurable_posteriorTheta_fixed μ u).comp (show Measurable (fun x : E => (z,x)) from by fun_prop) using 1
    rfl
  rw [posterior_eq_withDensity]
  apply (integrable_withDensity_iff_integrable_smul'
    (f := fun x => ENNReal.ofReal (Real.exp (-‖z-Real.exp u • x‖^2/2)/normalizer μ u z))
    (by fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  have hnorm : ∀ x, 0 ≤ Real.exp (-‖z-Real.exp u • x‖^2/2)/normalizer μ u z :=
    fun _ => div_nonneg (Real.exp_pos _).le (normalizer_pos μ u z).le
  simp only [ENNReal.toReal_ofReal (hnorm _), smul_eq_mul]
  refine (integrable_const (Real.exp (‖z-posteriorMean μ u z‖^2/8)/normalizer μ u z)).mono' ?_ ?_
  · exact ((by fun_prop : Measurable (fun x => Real.exp (-‖z-Real.exp u • x‖^2/2)/normalizer μ u z)).mul
      ((hm.const_mul (1/32)).exp)).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnorm x) (Real.exp_pos _).le)]
    have h := div_le_div_of_nonneg_right (quadraticWeight_mul_theta_exp_le μ u z x) (normalizer_pos μ u z).le
    simpa only [quadraticWeight, div_mul_eq_mul_div] using h
noncomputable def posteriorThetaExponentialMoment (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : ℝ :=
  ∫ x, Real.exp ((1/32:ℝ)*posteriorTheta μ u z x) ∂posterior μ u z
lemma measurable_posteriorThetaExponentialMoment (μ : Measure E) [IsProbabilityMeasure μ] :
    Measurable (fun p : ℝ × E => posteriorThetaExponentialMoment μ p.1 p.2) :=
  measurable_posterior_integral μ ((measurable_posteriorTheta μ).const_mul (1/32)).exp
lemma posteriorThetaExponentialMoment_nonneg (μ : Measure E) [IsFiniteMeasure μ]
    (u : ℝ) (z : E) : 0 ≤ posteriorThetaExponentialMoment μ u z := integral_nonneg (fun _ => (Real.exp_pos _).le)
lemma integrable_posteriorThetaExponentialMoment (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    Integrable (posteriorThetaExponentialMoment μ u) (outputLaw μ u) := by
  have hi := (joint_theta_exp_integrable_and_bound μ u).1
  rw [← posterior_disintegration] at hi
  have h := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.2
  change Integrable (fun z => ∫ x, Real.exp ((1/32:ℝ)*posteriorTheta μ u z x) ∂posterior μ u z) _
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
lemma integral_posteriorThetaExponentialMoment (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    (∫ z, posteriorThetaExponentialMoment μ u z ∂outputLaw μ u) =
      ∫ p : E × E, Real.exp ((1/32:ℝ)*posteriorTheta μ u p.1 p.2) ∂jointLaw μ u := by
  have hi := (joint_theta_exp_integrable_and_bound μ u).1
  rw [← posterior_disintegration] at hi ⊢
  exact (Measure.integral_compProd hi).symm
lemma posteriorThetaExponentialMoment_markov (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) (p : ℝ) :
    (outputLaw μ u).real {z | Real.exp (16*intrinsicDimension (Fintype.card ι) δ μ.support+p) ≤
      posteriorThetaExponentialMoment μ u z} ≤ Real.exp (-p) := by
  let K := 16*intrinsicDimension (Fintype.card ι) δ μ.support
  have hb : (∫ z, posteriorThetaExponentialMoment μ u z ∂outputLaw μ u) ≤ Real.exp K := by
    rw [integral_posteriorThetaExponentialMoment]
    exact joint_theta_exp_le_intrinsic μ hδ hu
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (posteriorThetaExponentialMoment_nonneg μ u))
    (integrable_posteriorThetaExponentialMoment μ u) (Real.exp (K+p))
  have h : (outputLaw μ u).real {z | Real.exp (K+p) ≤ posteriorThetaExponentialMoment μ u z} ≤
      Real.exp K/Real.exp (K+p) := (le_div_iff₀ (Real.exp_pos _)).mpr (by
        simpa only [mul_comm] using hm.trans hb)
  have he : Real.exp K/Real.exp (K+p) = Real.exp (-p) := by rw [← Real.exp_sub]; congr 1; ring
  exact h.trans_eq he
lemma exists_posteriorTheta_exponential_good_set (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) (p : ℝ) :
    ∃ S : Set E, MeasurableSet S ∧ 1-Real.exp (-p) ≤ (outputLaw μ u).real S ∧
      ∀ z ∈ S, Integrable (fun x => Real.exp ((1/32:ℝ)*posteriorTheta μ u z x)) (posterior μ u z) ∧
        posteriorThetaExponentialMoment μ u z ≤ Real.exp (16*intrinsicDimension (Fintype.card ι) δ μ.support+p) := by
  let K := 16*intrinsicDimension (Fintype.card ι) δ μ.support+p
  let S := {z | posteriorThetaExponentialMoment μ u z < Real.exp K}
  have hm : Measurable (posteriorThetaExponentialMoment μ u) := by
    convert (measurable_posteriorThetaExponentialMoment μ).comp (show Measurable (fun z : E => (u,z)) from by fun_prop) using 1
    rfl
  have hS : MeasurableSet S := measurableSet_lt hm measurable_const
  refine ⟨S,hS,?_,fun z hz => ⟨integrable_posterior_theta_exp μ u z, le_of_lt hz⟩⟩
  have hb := posteriorThetaExponentialMoment_markov μ hδ hu p
  have hcomp : Sᶜ = {z | Real.exp K ≤ posteriorThetaExponentialMoment μ u z} := by
    ext z; simp [S, not_lt]
  have he := measureReal_add_measureReal_compl (μ := outputLaw μ u) hS
  rw [probReal_univ, hcomp] at he
  linarith
lemma exists_intrinsic_posterior_exponential_good_set (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ p : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) (hp : 0 < p) :
    ∃ S : Set E, MeasurableSet S ∧ 1-Real.exp (-p) ≤ (outputLaw μ u).real S ∧
      ∀ z ∈ S, Integrable (fun x => Real.exp ((1/32:ℝ)*posteriorTheta μ u z x)) (posterior μ u z) ∧
        (∫ x, Real.exp ((1/32:ℝ)*posteriorTheta μ u z x) ∂posterior μ u z) ≤
          Real.exp (16*(intrinsicDimension (Fintype.card ι) δ μ.support+p)) := by
  obtain ⟨S,hS,hprob,hbound⟩ := exists_posteriorTheta_exponential_good_set μ hδ hu p
  refine ⟨S,hS,hprob,?_⟩
  intro z hz
  refine ⟨(hbound z hz).1, (hbound z hz).2.trans ?_⟩
  apply Real.exp_le_exp.mpr
  linarith
end SqrtDiffusion.Channel
