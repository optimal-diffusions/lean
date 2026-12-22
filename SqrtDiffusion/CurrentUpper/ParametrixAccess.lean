import SqrtDiffusion.CurrentUpper.ParametrixCorrector

/-! Gaussian process access includes its transition means and Gaussian draws,
as used by the source log-transition-gradient formula. Path samples alone are
not the access interpretation. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin

/-- Gaussian transition access supplies a genuine finite first moment. -/
theorem integrable_reference_identity (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (s t : ℝ) (z : E d) : Integrable id (referenceLaw d eta alpha gamma s t z) := by
  have hi : Integrable (referenceDraw d eta alpha gamma s t z) (stdGaussian (E d)) :=
    (integrable_const _).add ((IsGaussian.integrable_id (μ := stdGaussian (E d))).smul (Real.sqrt (variance eta alpha (t-s))))
  exact (integrable_map_measure (aestronglyMeasurable_id) (continuous_referenceDraw_noise d eta alpha gamma s t z).measurable.aemeasurable).2 hi

/-- The transition mean is determined by its law, including the zero-time law. -/
theorem integral_reference_identity (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (s t : ℝ) (z : E d) :
    (∫ y,y ∂referenceLaw d eta alpha gamma s t z)=referenceMean d alpha gamma s t z := by
  unfold referenceLaw
  change (∫ y,id y ∂(stdGaussian (E d)).map (referenceDraw d eta alpha gamma s t z))=_
  rw [integral_map (continuous_referenceDraw_noise d eta alpha gamma s t z).measurable.aemeasurable
    (aestronglyMeasurable_id)]
  change (∫ y,referenceMean d alpha gamma s t z+Real.sqrt (variance eta alpha (t-s)) • y ∂stdGaussian (E d))=_
  have hnoise : Integrable (fun y : E d => Real.sqrt (variance eta alpha (t-s)) • y) (stdGaussian (E d)) :=
    (IsGaussian.integrable_id (μ := stdGaussian (E d))).smul (Real.sqrt (variance eta alpha (t-s)))
  rw [integral_add (f := fun _ : E d => referenceMean d alpha gamma s t z)
    (g := fun y : E d => Real.sqrt (variance eta alpha (t-s)) • y) (integrable_const _) hnoise,integral_const]
  have hz : (∫ y : E d,Real.sqrt (variance eta alpha (t-s)) • y ∂stdGaussian (E d))=0 := by
    change (∫ y : E d,Real.sqrt (variance eta alpha (t-s)) • id y ∂stdGaussian (E d))=0
    rw [integral_smul]
    simp only [id_eq,integral_id_stdGaussian,smul_zero]
  rw [hz]
  simp

/-- Endpoint mean from the specified initial point recovers the entire guide.
Thus the program's deterministic guide is read from Gaussian process access. -/
theorem initial_reference_mean (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d) (t : ℝ) :
    (∫ y,y ∂referenceLaw d eta alpha gamma 0 t (gamma 0))=gamma t := by
  rw [integral_reference_identity]
  simp [referenceMean]

/-- The same literal program can be written using only the Gaussian endpoint
means, damping/variance parameters and fresh independent Gaussian randomness. -/
theorem parametrixProgram_from_gaussian_means (d n : ℕ) (eta alpha H : ℝ)
    (gamma : ℝ → E d) (q : Seed d n) :
    parametrixProgram d n eta alpha H gamma q=
      parametrixProgram d n eta alpha H
        (fun t => ∫ y,y ∂referenceLaw d eta alpha gamma 0 t (gamma 0)) q := by
  congr 1
  funext t
  exact (initial_reference_mean d eta alpha gamma t).symm

end SqrtDiffusion.CurrentUpper
