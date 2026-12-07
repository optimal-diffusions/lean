import SqrtDiffusion.Simulation.PhysicalTimeClipping
import SqrtDiffusion.Simulation.PhysicalTimeConditionalStatistic

/-! Gaussian-relative density of the literal physical one-coin output. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

local instance (d m : ℕ) : StandardBorelSpace (Seed d m) := by
  let : StandardBorelSpace (Fin m → StepSeed d) :=
    @StandardBorelSpace.pi_countable (Fin m) inferInstance (fun _ => StepSeed d)
      (fun _ => inferInstance) (fun _ => inferInstance)
  let : StandardBorelSpace (GaussianCoinSeed × E d) := StandardBorelSpace.prod
  let : StandardBorelSpace (E d × GaussianCoinSeed × E d) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

def seedAcceptWeight (d m : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (w : Seed d m) : ℝ :=
  acceptance (seedStatistic d m f eta alpha t gamma w)

def conditionalSeedAcceptance (d m : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (y : E d) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (seedAcceptWeight d m f eta alpha t gamma w)
    ∂condDistrib id (proposalEndpoint d m f eta alpha t gamma) (seedLaw d m) y

lemma measurable_conditionalSeedAcceptance (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    Measurable (conditionalSeedAcceptance d m f eta alpha t gamma) := by
  have hU := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hA : Measurable (fun w => ENNReal.ofReal (seedAcceptWeight d m f eta alpha t gamma w)) :=
    (measurable_const.min (measurable_const.max (hU.sub_const (1/2)))).ennreal_ofReal
  exact (hA.comp measurable_snd).lintegral_kernel_prod_right'

/-- The accepted branch has the conditional acceptance as its reference density. -/
theorem accepted_proposal_withDensity (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 ≤ t)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    ((seedLaw d m).withDensity (fun w => ENNReal.ofReal
      (seedAcceptWeight d m f eta alpha t gamma w))).map
        (proposalEndpoint d m f eta alpha t gamma) =
      (referenceLaw d eta alpha gamma 0 t (gamma 0)).withDensity
        (conditionalSeedAcceptance d m f eta alpha t gamma) := by
  let Y := proposalEndpoint d m f eta alpha t gamma
  let A := fun w => ENNReal.ofReal (seedAcceptWeight d m f eta alpha t gamma w)
  let κ := condDistrib id Y (seedLaw d m)
  have hY := proposalEndpoint_preserving d m f hf heta halpha t ht gamma hg
  have hU := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hA : Measurable A :=
    (measurable_const.min (measurable_const.max (hU.sub_const (1/2)))).ennreal_ofReal
  have he := compProd_map_condDistrib (μ := seedLaw d m)
    hY.measurable.aemeasurable measurable_id.aemeasurable
  rw [hY.map_eq] at he
  ext S hS
  rw [Measure.map_apply hY.measurable hS,withDensity_apply _ (hY.measurable hS),withDensity_apply _ hS]
  have hi := Measure.setLIntegral_compProd (μ := referenceLaw d eta alpha gamma 0 t (gamma 0)) (κ := κ)
    (hA.comp measurable_snd) hS MeasurableSet.univ
  rw [he] at hi
  simp only [Measure.restrict_univ] at hi
  rw [← lintegral_indicator (hS.prod MeasurableSet.univ),
    lintegral_map ((hA.comp measurable_snd).indicator (hS.prod MeasurableSet.univ))
      (hY.measurable.prodMk measurable_id)] at hi
  have hh : (fun w : Seed d m => (S ×ˢ (univ : Set (Seed d m))).indicator
      (fun p : E d × Seed d m => A p.2) (Y w,id w)) = (Y ⁻¹' S).indicator A := by
    funext w; by_cases hw : Y w ∈ S <;> simp [hw]
  change (∫⁻ w : Seed d m, (S ×ˢ (univ : Set (Seed d m))).indicator
    (fun p : E d × Seed d m => A p.2) (Y w,id w) ∂seedLaw d m) = _ at hi
  rw [hh,lintegral_indicator (hY.measurable hS)] at hi
  exact hi

lemma conditionalSeedAcceptance_real_eq (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) (y : E d) :
    (conditionalSeedAcceptance d m f eta alpha t gamma y).toReal =
      ∫ w, seedAcceptWeight d m f eta alpha t gamma w
        ∂condDistrib id (proposalEndpoint d m f eta alpha t gamma) (seedLaw d m) y := by
  have hU := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hA : Measurable (seedAcceptWeight d m f eta alpha t gamma) :=
    measurable_const.min (measurable_const.max (hU.sub_const (1/2)))
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun w => (acceptance_mem (seedStatistic d m f eta alpha t gamma w)).1)
    hA.aestronglyMeasurable).symm

/-- Positive-horizon output density, including the independent fallback mass. -/
theorem outputLaw_conditional_density (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    outputLaw d m f eta alpha t gamma =
      (referenceLaw d eta alpha gamma 0 t (gamma 0)).withDensity
        (fun y => conditionalSeedAcceptance d m f eta alpha t gamma y +
          ∫⁻ w, 1 - ENNReal.ofReal (seedAcceptWeight d m f eta alpha t gamma w) ∂seedLaw d m) := by
  have ha := accepted_proposal_withDensity d m f hf eta alpha t heta halpha ht.le gamma hg
  dsimp only [seedAcceptWeight] at ha
  rw [outputLaw_mixture d m f hf eta alpha t ht gamma hg,ha]
  simpa only [Pi.add_def,withDensity_const,seedAcceptWeight] using
    (withDensity_add_left (μ := referenceLaw d eta alpha gamma 0 t (gamma 0))
      (measurable_conditionalSeedAcceptance d m f hf eta alpha t gamma hg)
      (fun _ => ∫⁻ w, 1-ENNReal.ofReal (seedAcceptWeight d m f eta alpha t gamma w)
        ∂seedLaw d m)).symm

end SqrtDiffusion.Simulation.PhysicalTime
