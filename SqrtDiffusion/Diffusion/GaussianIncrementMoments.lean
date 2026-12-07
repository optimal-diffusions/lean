import SqrtDiffusion.Diffusion.BrownianHistoryIndependence
import SqrtDiffusion.Diffusion.BrownianPathMoments
import SqrtDiffusion.Channel.GaussianIntegrationByParts

/-! # Actual fourth moments of centered Gaussian increments -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal NNReal Topology

private theorem integrable_gaussian_pow (v : ℝ≥0) (n : ℕ) :
    Integrable (fun z : ℝ => z^n) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) (n : ℝ≥0)).integrable_norm_pow
  have hn : Integrable (fun z : ℝ => |z|^n) (gaussianReal 0 v) := by
    by_cases hz : n=0
    · simp [hz]
    · simpa only [id_eq,Real.norm_eq_abs] using h hz
  exact hn.mono' (by fun_prop) (Filter.Eventually.of_forall (fun z => by simp [Real.norm_eq_abs]))

theorem integral_centeredGaussian_sq (v : ℝ≥0) :
    (∫ z : ℝ,z^2 ∂gaussianReal 0 v)=(v:ℝ) := by
  have h := Channel.gaussian_integral_centered_mul_eq_variance_mul_deriv 0 v
    (f := id) (f' := fun _ => 1) (fun z => hasDerivAt_id z)
    (memLp_id_gaussianReal 1 |>.integrable (by norm_num)) (integrable_const (1:ℝ))
    (by simpa only [id_eq,sub_zero,pow_two] using integrable_gaussian_pow v 2)
  simpa only [id_eq,sub_zero,← pow_two,integral_const,probReal_univ,one_smul,mul_one] using h

theorem integral_centeredGaussian_four (v : ℝ≥0) :
    (∫ z : ℝ,z^4 ∂gaussianReal 0 v)=3*(v:ℝ)^2 := by
  have hd (z : ℝ) : HasDerivAt (fun z : ℝ => z^3) (3*z^2) z := by
    simpa using (hasDerivAt_pow 3 z)
  have h := Channel.gaussian_integral_centered_mul_eq_variance_mul_deriv 0 v hd
    (integrable_gaussian_pow v 3) ((integrable_gaussian_pow v 2).const_mul 3)
    (by simpa only [sub_zero,← pow_succ'] using integrable_gaussian_pow v 4)
  simp only [sub_zero,← pow_succ',Nat.reduceAdd,integral_const_mul,integral_centeredGaussian_sq] at h
  nlinarith [h]

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

theorem memLp_brownianCoordinateIncrement_four (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i : ι) :
    MemLp (brownianCoordinateIncrement s t i) 4 (μ.prod (vectorPathLaw hab ι)) :=
  (hasGaussianLaw_brownianCoordinateIncrement hab μ hst i).memLp (by norm_num)

theorem integral_brownianCoordinateIncrement_four (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (i : ι) :
    (∫ ω,(brownianCoordinateIncrement s t i ω)^4 ∂μ.prod (vectorPathLaw hab ι))=3*(t.val-s.val)^2 := by
  rw [← integral_map (measurable_brownianCoordinateIncrement (H := H) s t i).aemeasurable
    (show AEStronglyMeasurable (fun z : ℝ => z^4) _ by fun_prop),
    brownianCoordinateIncrement_law hab μ hst i,integral_centeredGaussian_four]
  rfl

end SqrtDiffusion.Diffusion
