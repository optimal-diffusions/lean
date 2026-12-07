import SqrtDiffusion.Channel.GaussianCellRestriction
import SqrtDiffusion.Channel.GaussianAffinityIntegral
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
lemma exp_div_le_of_exp_lower {P Q A B : ℝ} (hP : 0 < P)
    (hQ : P*Real.exp B ≤ Q) : Real.exp A/Q ≤ Real.exp (A-B)/P := by
  calc
    _ ≤ Real.exp A/(P*Real.exp B) := div_le_div_of_nonneg_left (Real.exp_pos _).le
      (mul_pos hP (Real.exp_pos _)) hQ
    _ = _ := by rw [Real.exp_sub]; ring
noncomputable def gaussianAffinityMajorant (a b d : E) (r : ℝ) (h : E) : ℝ :=
  Real.exp (-‖d‖^2/8+(3/64:ℝ)*‖d‖^2+inner ℝ d ((1/4:ℝ)•(a-b))+
    (‖a‖^2+‖b‖^2)/4+r^2/2+inner ℝ ((1/2:ℝ)•(a+b)) h+(1/32:ℝ)*|inner ℝ d h|)
lemma integrable_gaussianAffinityMajorant (a b d : E) (r : ℝ) :
    Integrable (gaussianAffinityMajorant a b d r) (stdGaussian E) :=
  integrable_gaussian_affinity_majorant a b d r
lemma integral_gaussianAffinityMajorant_le (a b d : E) {r : ℝ} (hr : 0 ≤ r)
    (ha : ‖a‖ ≤ 2*r) (hb : ‖b‖ ≤ 2*r) :
    (∫ h, gaussianAffinityMajorant a b d r h ∂stdGaussian E) ≤ 2*Real.exp (15*r^2) :=
  gaussian_affinity_integral_bound a b d hr ha hb
lemma gaussian_affinity_ratio_bound (h d a b : E) {P Q N r : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hN : 0 ≤ N)
    (ha : P*Real.exp (-‖h+(1/2:ℝ)•d+a‖^2/2-r^2/2) ≤ N)
    (hb : Q*Real.exp (-‖h-(1/2:ℝ)•d+b‖^2/2-r^2/2) ≤ N) :
    Real.exp (-‖h+(1/2:ℝ)•d‖^2/2-‖h-(1/2:ℝ)•d‖^2/2+
      (1/32:ℝ)*(‖d‖^2+|inner ℝ h d+‖d‖^2/2|))/N ≤
      Real.exp (-‖h‖^2/2)*gaussianAffinityMajorant a b d r h/(Real.sqrt P*Real.sqrt Q) := by
  have hl := sqrt_mass_exp_lower_of_two_bounds hP.le hQ.le hN ha hb
  have hp : 0 < Real.sqrt P*Real.sqrt Q := mul_pos (Real.sqrt_pos.mpr hP) (Real.sqrt_pos.mpr hQ)
  refine (exp_div_le_of_exp_lower hp hl).trans ?_
  apply div_le_div_of_nonneg_right _ hp.le
  rw [gaussianAffinityMajorant, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hg := gaussian_affinity_exponent h d a b
  have hc := gaussian_copy_abs_exponent_le h d
  rw [real_inner_comm ((1/2:ℝ)•(a+b)) h] at hg
  linarith
end SqrtDiffusion.Channel
