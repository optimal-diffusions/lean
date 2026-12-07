import SqrtDiffusion.Diffusion.ResamplingPathModulus
import SqrtDiffusion.Diffusion.ResamplingCoefficients

/-! # Actual noise-coefficient error under varying finite histories -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter Brownian
open scoped Topology
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × VectorPath a b ι) E
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def resamplingNoiseError (eta : ℝ) (_hab : a ≤ b) (n : ℕ) (h : History (2^n)) : ℝ :=
  2*|resamplingNoiseCoefficient eta (dyadicMeshWidth a b n)-Real.sqrt (2*eta)| * ‖resamplingBasePath (2^n) h‖

theorem resamplingNoiseError_nonneg (eta : ℝ) (hab : a ≤ b) (n : ℕ) (h : History (2^n)) :
    0 ≤ resamplingNoiseError eta hab n h := by unfold resamplingNoiseError; positivity

theorem integrable_resamplingNoiseError (eta : ℝ) (hab : a ≤ b) (n : ℕ) :
    Integrable (resamplingNoiseError (ι := ι) eta hab n) (dyadicResamplingHistoryLaw prior eta hab n (2^n)) := by
  let : IsProbabilityMeasure (dyadicResamplingHistoryLaw prior eta hab n (2^n)) := by
    unfold dyadicResamplingHistoryLaw
    infer_instance
  exact (((memLp_resamplingBasePath prior eta hab n).integrable (by norm_num)).norm).const_mul _

theorem integral_resamplingNoiseError (eta : ℝ) (hab : a ≤ b) (n : ℕ) :
    (∫ h, resamplingNoiseError (ι := ι) eta hab n h ∂dyadicResamplingHistoryLaw prior eta hab n (2^n)) =
      2*|resamplingNoiseCoefficient eta (dyadicMeshWidth a b n)-Real.sqrt (2*eta)| *
        (∫ B : VectorPath a b ι, ‖B‖ ∂vectorPathLaw hab ι) := by
  unfold resamplingNoiseError
  rw [integral_const_mul]
  congr 1
  rw [← resamplingBasePath_law prior eta hab n]
  exact (integral_map (measurable_resamplingBasePath (ι := ι) _).aemeasurable
    (by fun_prop)).symm

theorem tendsto_integral_resamplingNoiseError (eta : ℝ) (heta : 0 ≤ eta) (hab : a < b) :
    Tendsto (fun n => ∫ h, resamplingNoiseError (ι := ι) eta hab.le n h
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) atTop (𝓝 0) := by
  have hwidth : Tendsto (dyadicMeshWidth a b) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_dyadicMeshWidth a b,
      Eventually.of_forall (fun n => show 0 < dyadicMeshWidth a b n by unfold dyadicMeshWidth; positivity)⟩
  have hh := (((tendsto_resamplingNoiseCoefficient heta).comp hwidth).sub_const
    (Real.sqrt (2*eta))).abs.const_mul 2
  have hl := hh.mul_const (∫ B : VectorPath a b ι, ‖B‖ ∂vectorPathLaw hab.le ι)
  simpa only [Function.comp_apply,integral_resamplingNoiseError,sub_self,abs_zero,mul_zero,zero_mul] using hl

/-- The literal scalar coefficient tends to zero against the genuine preserved Brownian L1 norm. -/
theorem tendsto_resamplingNoiseError_probability (eta : ℝ) (heta : 0 ≤ eta) (hab : a < b)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Tendsto (fun n => (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      {h | epsilon < resamplingNoiseError (ι := ι) eta hab.le n h}) atTop (𝓝 0) := by
  have hl := (tendsto_integral_resamplingNoiseError prior eta heta hab).div_const epsilon
  simp only [zero_div] at hl
  apply squeeze_zero (fun _ => measureReal_nonneg) _ hl
  intro n
  let P := dyadicResamplingHistoryLaw prior eta hab.le n (2^n)
  let : IsProbabilityMeasure P := by dsimp [P,dyadicResamplingHistoryLaw]; infer_instance
  apply (le_div_iff₀ hepsilon).mpr
  rw [mul_comm]
  have hm : P.real {h | epsilon < resamplingNoiseError (ι := ι) eta hab.le n h} ≤
      P.real {h | epsilon ≤ resamplingNoiseError (ι := ι) eta hab.le n h} :=
    measureReal_mono (fun h hh => show epsilon ≤ resamplingNoiseError (ι := ι) eta hab.le n h from
      (show epsilon < resamplingNoiseError (ι := ι) eta hab.le n h from hh).le)
  exact (mul_le_mul_of_nonneg_left hm hepsilon.le).trans
    (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (resamplingNoiseError_nonneg eta hab.le n))
      (integrable_resamplingNoiseError prior eta hab.le n) epsilon)

end SqrtDiffusion.Diffusion
