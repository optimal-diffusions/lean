import SqrtDiffusion.November.OccupationMaterialTrace
import SqrtDiffusion.November.PointwiseOccupationStein
import Mathlib.Probability.Moments.Variance

/-! Literal centered third and fourth posterior moments in G41--G42. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def occupationThirdMoment (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : E :=
  ∫x,‖posteriorFluctuation μ u z x‖^2 • posteriorFluctuation μ u z x ∂posterior μ u z

def occupationFourthVariance (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) (z : E) : ℝ :=
  variance (fun x => ‖posteriorFluctuation μ u z x‖^2) (posterior μ u z)

theorem integrable_occupation_third_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    Integrable (fun x => ‖posteriorFluctuation μ u z x‖^2 • posteriorFluctuation μ u z x)
      (posterior μ u z) := by
  apply (memLp_posteriorFluctuation μ u z 3).integrable_norm_pow'.mono'
    (by unfold posteriorFluctuation; fun_prop)
  filter_upwards [] with x
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact le_of_eq (by ring)

theorem occupation_fourth_variance_integral (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    occupationFourthVariance μ u z =
      ∫x,(‖posteriorFluctuation μ u z x‖^2-operatorTrace (posteriorCovariance μ u z))^2
        ∂posterior μ u z := by
  rw [occupationFourthVariance,variance_eq_integral (by unfold posteriorFluctuation; fun_prop),
    integral_posteriorFluctuation_norm_sq]

theorem occupation_stein_third_decomposition (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (z : E) :
    posteriorSteinVector μ u z = posteriorCovariance μ u z (z-posteriorMean μ u z)-
      occupationThirdMoment μ u z := by
  let U := posteriorFluctuation μ u z
  let r := z-posteriorMean μ u z
  let H := operatorTrace (posteriorCovariance μ u z)
  let ν := posterior μ u z
  have h1 : Integrable (fun x => ⟪U x,r⟫_ℝ • U x) ν :=
    integrable_fluctuation_inner_smul_fluctuation μ u z r
  have h2 := integrable_occupation_third_moment μ u z
  change Integrable (fun x => ‖U x‖^2 • U x) ν at h2
  have h3 : Integrable (fun x => H • U x) ν :=
    ((memLp_posteriorFluctuation μ u z 2).integrable (by norm_num)).smul H
  have hEq : (fun x => posteriorTimeScore μ u z x • U x)=
      (fun x => (⟪U x,r⟫_ℝ • U x-‖U x‖^2 • U x)+H • U x) := by
    funext x
    simp only [posteriorTimeScore,sub_smul,real_inner_comm (U x) r,U,r,H]
    module
  change (∫x,posteriorTimeScore μ u z x • U x ∂ν)=_
  rw [hEq,integral_add (f:=fun x => ⟪U x,r⟫_ℝ • U x-‖U x‖^2 • U x)
    (g:=fun x => H • U x) (h1.sub h2) h3,integral_sub h1 h2,integral_smul,
    integral_posteriorFluctuation,smul_zero,add_zero,
    ← posteriorCovariance_apply_eq_integral_fluctuation]
  rfl

theorem occupation_trace_third_direction (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z v : E) :
    fderiv ℝ (fun y => operatorTrace (posteriorCovariance μ u y)) z v=
      ⟪v,occupationThirdMoment μ u z⟫_ℝ := by
  rw [occupation_trace_direction μ hμ,occupation_stein_third_decomposition]
  have hh := posteriorCovariance_symmetric μ u z v (z-posteriorMean μ u z)
  simp only [inner_sub_right] at hh ⊢
  linarith only [hh]

theorem occupation_stein_matrix_scalar_test (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z v : E) :
    ⟪v,posteriorSteinVector μ u z⟫_ℝ^2≤
      posteriorFisherInformation μ u z*⟪posteriorCovariance μ u z v,v⟫_ℝ := by
  simpa only [mul_comm,real_inner_comm v] using posterior_stein_directional_sq μ hμ u z v

end DiffusionLower.CurrentManuscript
