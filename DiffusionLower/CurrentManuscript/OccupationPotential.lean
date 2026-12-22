import SqrtDiffusion.Channel.NovemberOccupationPotential
import SqrtDiffusion.November.OccupationPotentialUpper

/-! The manuscript's partition, actual noisier posterior and genuine finite-KL potential. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 700000

theorem occupation_partition_normalizer_identity (μ : Measure E) [IsProbabilityMeasure μ]
    (ε s u : ℝ) (hs : 0<s) (hprec : s^2=1-ε) (z : E) :
    Occupation.partition μ u z ε=
      exp (-ε*‖z-posteriorMean μ u z‖^2/2)*occupationNoiseRatio μ s u z := by
  have hRow (x : E) : exp (ε*Occupation.chi μ u z x)=
      exp (-ε*‖z-posteriorMean μ u z‖^2/2)*exp ((ε/2)*‖z-exp u • x‖^2) := by
    rw [← exp_add]
    congr 1
    have hDiff : z-exp u • x=(z-posteriorMean μ u z)-posteriorFluctuation μ u z x := by
      unfold posteriorFluctuation
      abel
    rw [hDiff,norm_sub_sq_real (z-posteriorMean μ u z) (posteriorFluctuation μ u z x)]
    dsimp [Occupation.chi]
    ring
  unfold Occupation.partition
  simp_rw [hRow]
  rw [integral_const_mul,occupation_ratio_posterior_exponential μ ε s u hs hprec z]

theorem occupation_H_eq_trace (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) (z : E) :
    Occupation.H μ u z=operatorTrace (posteriorCovariance μ u z) := by
  have hOld := Occupation.integral_chi μ u z
  have hU := memLp_posteriorFluctuation μ u z 2
  have hI := hU.integrable (by norm_num)
  have hNew : (∫x,Occupation.chi μ u z x ∂posterior μ u z)=
      operatorTrace (posteriorCovariance μ u z)/2 := by
    unfold Occupation.chi
    rw [integral_sub (hU.integrable_norm_pow'.div_const 2) (hI.const_inner _),integral_div,
      integral_inner hI,integral_posteriorFluctuation,inner_zero_right,sub_zero,
      integral_posteriorFluctuation_norm_sq]
  linarith

theorem occupation_potential_partition_formula (μ : Measure E) [IsProbabilityMeasure μ]
    (ε s u : ℝ) (hs : 0<s) (he : ε≠0) (hprec : s^2=1-ε) (z : E) :
    occupationPotential μ ε s u z=operatorTrace (posteriorCovariance μ u z)-
      log (Occupation.partition μ u z ε)/ε := by
  have hR : 0<occupationNoiseRatio μ s u z :=
    div_pos (normalizer_pos μ _ _) (normalizer_pos μ _ _)
  rw [occupation_partition_normalizer_identity μ ε s u hs hprec z,
    log_mul (exp_ne_zero _) hR.ne',log_exp,occupationNoiseRatio,
    log_div (normalizer_pos μ _ _).ne' (normalizer_pos μ _ _).ne']
  unfold occupationPotential
  field_simp [he]
  ring

theorem occupation_potential_genuine_KL (μ : Measure E) [IsProbabilityMeasure μ]
    (ε s u : ℝ) (hs : 0<s) (he : 0<ε) (he1 : ε<1) (hprec : s^2=1-ε) (z : E) :
    InformationTheory.klDiv (posterior μ u z) (posterior μ (u+log s) (s • z))≠∞ ∧
    occupationPotential μ ε s u z=operatorTrace (posteriorCovariance μ u z)/2-
      (InformationTheory.klDiv (posterior μ u z) (posterior μ (u+log s) (s • z))).toReal/ε := by
  have hsqrt : sqrt (1-ε)=s := by rw [← hprec,sqrt_sq hs.le]
  have hFinite := Occupation.noisier_finite_KL μ u z he1
  have hFormula := (Occupation.potential_formula_sign μ u z he he1).1
  rw [Occupation.potential,occupation_H_eq_trace] at hFormula
  simp only [Occupation.noisier,hsqrt] at hFinite hFormula
  refine ⟨hFinite.1,?_⟩
  exact (occupation_potential_partition_formula μ ε s u hs he.ne' hprec z).trans hFormula.symm

end DiffusionLower.CurrentManuscript
