import SqrtDiffusion.Channel.GaussianAffinityRatio
import SqrtDiffusion.Channel.GaussianNormSquareMGF
import Mathlib.MeasureTheory.Group.Integral
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def gaussianCopyIntegrand (N : E → ℝ) (x y z : E) : ℝ :=
  gaussianConstant ι * Real.exp (-‖z-x‖^2/2-‖z-y‖^2/2+
    (1/32:ℝ)*(‖y-x‖^2+|inner ℝ (z-x) (y-x)|))/N z
lemma gaussianCopyIntegrand_le_majorant (N : E → ℝ) (x y ma mb z : E)
    {P Q r : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hN : 0 ≤ N z)
    (ha : P*Real.exp (-‖z-ma‖^2/2-r^2/2) ≤ N z)
    (hb : Q*Real.exp (-‖z-mb‖^2/2-r^2/2) ≤ N z) :
    gaussianCopyIntegrand N x y z ≤ gaussianConstant ι *
      Real.exp (-‖z-(1/2:ℝ)•(x+y)‖^2/2) *
      gaussianAffinityMajorant (x-ma) (y-mb) (y-x) r (z-(1/2:ℝ)•(x+y)) /
      (Real.sqrt P*Real.sqrt Q) := by
  let h := z-(1/2:ℝ)•(x+y)
  let d := y-x
  have h1 : h+(1/2:ℝ)•d = z-x := by dsimp [h,d]; module
  have h2 : h-(1/2:ℝ)•d = z-y := by dsimp [h,d]; module
  have h3 : h+(1/2:ℝ)•d+(x-ma) = z-ma := by rw [h1]; abel
  have h4 : h-(1/2:ℝ)•d+(y-mb) = z-mb := by rw [h2]; abel
  have hh : inner ℝ h d+‖d‖^2/2 = inner ℝ (z-x) (y-x) := by
    rw [← h1]
    dsimp [d]
    simp only [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    ring
  have hbound := gaussian_affinity_ratio_bound h d (x-ma) (y-mb) hP hQ hN
    (h3.symm ▸ ha) (h4.symm ▸ hb)
  rw [h1,h2,hh] at hbound
  have hm := mul_le_mul_of_nonneg_left hbound (gaussianConstant_pos (ι := ι)).le
  simpa only [gaussianCopyIntegrand, mul_div_assoc, mul_assoc] using hm
lemma gaussianCopyIntegrand_integrable_and_bound (N : E → ℝ) (hNm : Measurable N)
    (x y ma mb : E) {P Q r : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hr : 0 ≤ r)
    (hx : ‖x-ma‖ ≤ 2*r) (hy : ‖y-mb‖ ≤ 2*r) (hN : ∀ z, 0 < N z)
    (ha : ∀ z, P*Real.exp (-‖z-ma‖^2/2-r^2/2) ≤ N z)
    (hb : ∀ z, Q*Real.exp (-‖z-mb‖^2/2-r^2/2) ≤ N z) :
    Integrable (gaussianCopyIntegrand N x y) ∧
      (∫ z, gaussianCopyIntegrand N x y z) ≤ 2*Real.exp (15*r^2)/(Real.sqrt P*Real.sqrt Q) := by
  let c := (1/2:ℝ)•(x+y)
  let M := gaussianAffinityMajorant (x-ma) (y-mb) (y-x) r
  let F := fun h => gaussianConstant ι * Real.exp (-‖h‖^2/2) * M h /
    (Real.sqrt P*Real.sqrt Q)
  have hi : Integrable F := ((stdGaussian_integrable_iff_density M).mp
    (integrable_gaussianAffinityMajorant _ _ _ _)).div_const _
  have hit : Integrable (fun z => F (z-c)) := by
    simpa only [sub_eq_add_neg] using hi.comp_add_right (-c)
  have ht : Integrable (gaussianCopyIntegrand N x y) := by
    apply hit.mono' ?_ (Filter.Eventually.of_forall (fun z => ?_))
    · unfold gaussianCopyIntegrand
      exact ((measurable_const.mul (by fun_prop)).div hNm).aestronglyMeasurable
    · have hp : 0 < gaussianCopyIntegrand N x y z :=
        div_pos (mul_pos (gaussianConstant_pos (ι := ι)) (Real.exp_pos _)) (hN z)
      rw [Real.norm_eq_abs, abs_of_pos hp]
      exact gaussianCopyIntegrand_le_majorant N x y ma mb z hP hQ (hN z).le (ha z) (hb z)
  refine ⟨ht, (integral_mono ht hit (fun z => gaussianCopyIntegrand_le_majorant N x y ma mb z
    hP hQ (hN z).le (ha z) (hb z))).trans ?_⟩
  have htint : (∫ z, F (z-c)) = ∫ z, F z := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self F (-c)
  rw [htint]
  change (∫ h, gaussianConstant ι * Real.exp (-‖h‖^2/2) * M h /
    (Real.sqrt P*Real.sqrt Q)) ≤ _
  rw [integral_div, ← integral_stdGaussian_density]
  exact div_le_div_of_nonneg_right (integral_gaussianAffinityMajorant_le _ _ _ hr hx hy) (by positivity)
end SqrtDiffusion.Channel
