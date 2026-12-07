import SqrtDiffusion.Simulation.PhysicalTimeForwardIteration
import SqrtDiffusion.Simulation.PhysicalTimeEstimatorIdentity

/-!
# Bounded-test pairing for the literal physical coefficient densities

Fubini is applied only after genuine time/source/terminal integrability.
Both endpoints are removed when comparing the open forward integral with the
closed-interval finite parametrix recursion.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- One tested physical coefficient step, with genuine triple integrability. -/
theorem physicalForwardCoefficient_test_recurrence (d n : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hb : 0 ≤ beta) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha t : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (phi : E d → ℝ) (hp : Measurable phi) (L : ℝ) (hphi : ∀ y, |phi y| ≤ L) :
    (∫ y, phi y * physicalForwardCoefficient d eta alpha gamma f (n+1) t y) =
      ∫ u in Ioo (0:ℝ) t, ∫ z,
        forwardTest d f eta alpha gamma u t phi z *
          physicalForwardCoefficient d eta alpha gamma f n u z := by
  let p := physicalForwardCoefficient d eta alpha gamma f n
  have hcoeff := physicalForwardCoefficient_integrable_bound d heta halpha hb gamma f hg hf
    (H := t) (fun u _ z => hfb u z) n
  have htriple := (integrable_physicalForward_triple_bound d heta halpha ht hb
    (pow_nonneg (physicalForwardRatio_nonneg eta t hb) n) gamma f hg hf
    (fun u _ z => hfb u z) p (measurable_physicalForwardCoefficient d eta alpha gamma f hg hf n)
    (fun u hu => (hcoeff u ⟨hu.1,hu.2.le⟩).1)
    (fun u hu => (hcoeff u ⟨hu.1,hu.2.le⟩).2)).1
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure (E d)) (volume : Measure (E d))
  let A := fun q : (ℝ × E d) × E d => p q.1.1 q.1.2 *
    physicalForwardKernel d eta alpha gamma f 0 t q.1.1 q.1.2 q.2
  have hiA : Integrable A ((volume.prod volume).prod volume) :=
    hassoc.integrable_comp_of_integrable htriple
  let F := fun q : (ℝ × E d) × E d => phi q.2 * A q
  have hiF : Integrable F ((volume.prod volume).prod volume) := by
    apply (hiA.norm.const_mul L).mono'
      ((hp.comp measurable_snd).aestronglyMeasurable.mul hiA.aestronglyMeasurable)
    exact Eventually.of_forall fun q => by
      change ‖phi q.2 * A q‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hphi _) (norm_nonneg _)
  have he (q : ℝ × E d) : (∫ y, F (q,y)) =
      p q.1 q.2 * ∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by dsimp [F,A]; ring
  have hi : Integrable (fun q : ℝ × E d =>
      p q.1 q.2 * ∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y)
      (volume.prod volume) := by simpa only [he] using hiF.integral_prod_left
  calc
    _ = ∫ y, ∫ q : ℝ × E d, F (q,y) ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards [hiA.prod_left_ae] with y hy
      rw [physicalForwardCoefficient,physicalForwardOperator_eq_product d eta alpha gamma f p 0 t y hy]
      exact (integral_const_mul (phi y) (fun q : ℝ × E d => A (q,y))).symm
    _ = ∫ q : ℝ × E d, (∫ y, F (q,y)) ∂(volume.prod volume) :=
      (integral_integral_swap hiF).symm
    _ = ∫ u, ∫ z, p u z *
        ∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t u z y := by
      simp only [he]
      exact integral_prod _ hi
    _ = _ := by
      rw [← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      exact Eventually.of_forall fun u => by
        by_cases hu : u ∈ Ioo (0:ℝ) t
        · simp only [indicator_of_mem hu,physicalForwardKernel,hu,ite_true,forwardTest]
          apply integral_congr_ae
          exact Eventually.of_forall fun z => mul_comm _ _
        · simp only [indicator_of_notMem hu,physicalForwardKernel,hu,ite_false,
            mul_zero,integral_zero]

/-- The literal physical density coefficient represents the finite parametrix
functional against every bounded measurable test, at every positive time. -/
theorem physicalForwardCoefficient_test_eq_finiteParametrix (d n : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hb : 0 ≤ beta) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (t : ℝ) (ht : 0 < t) (phi : E d → ℝ) (hp : Measurable phi)
    (L : ℝ) (hphi : ∀ y, |phi y| ≤ L) :
    (∫ y, phi y * physicalForwardCoefficient d eta alpha gamma f n t y) =
      finiteParametrix d f eta alpha gamma n t phi := by
  induction n generalizing t phi L with
  | zero =>
    exact (referenceLaw_integral d heta halpha ht gamma (gamma 0) phi).symm
  | succ n ih =>
    rw [physicalForwardCoefficient_test_recurrence d n f hf beta hb hfb heta halpha ht
      gamma hg phi hp L hphi,finiteParametrix,integral_Icc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hL : 0 ≤ L := (abs_nonneg (phi 0)).trans (hphi 0)
    exact ih u hu.1 (forwardTest d f eta alpha gamma u t phi)
      (measurable_forwardTest d f hf eta alpha gamma hg u t phi hp)
      (damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u)) * (L*beta))
      (abs_forwardTest_le d f heta halpha hu.2 gamma phi hp beta L hL hfb hphi)

end SqrtDiffusion.Simulation.PhysicalTime
