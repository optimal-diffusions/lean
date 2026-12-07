import SqrtDiffusion.Simulation.PhysicalTimeCoefficientPairing
import Mathlib.Probability.Kernel.Condexp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The literal physical coefficient as a conditional expectation

The endpoint and coefficient share the same full sampler seed. Conditional
Jensen supplies a dimension-free relative L2 estimate. The global drift bound
is the existing random-moment interface; the block zero extension supplies it
from a bounded physical window without changing the actual sampler.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

local instance (d m : ℕ) : StandardBorelSpace (Seed d m) := by
  let : StandardBorelSpace (Fin m → StepSeed d) :=
    @StandardBorelSpace.pi_countable (Fin m) inferInstance (fun _ => StepSeed d)
      (fun _ => inferInstance) (fun _ => inferInstance)
  exact StandardBorelSpace.prod

/-- Conditional mean of the actual reused prefix product on the full seed. -/
def conditionalSeedCoefficient (d m n : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (y : E d) : ℝ :=
  ∫ w, seedCoefficient d m n f eta alpha t gamma w
    ∂condDistrib id (proposalEndpoint d m f eta alpha t gamma) (seedLaw d m) y

/-- The conditional coefficient is the literal physical coefficient ratio,
and Jensen bounds its genuine relative L2 norm. -/
theorem conditionalSeedCoefficient_eq_ratio_and_bound (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hb : 0 ≤ beta) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H) (gamma : ℝ → E d) (hg : Measurable gamma) :
    (conditionalSeedCoefficient d m n f eta alpha t gamma =ᵐ[volume]
      fun y => physicalForwardCoefficient d eta alpha gamma f n t y /
        referenceDensity d eta alpha gamma 0 t (gamma 0) y) ∧
    eLpNorm (fun y => physicalForwardCoefficient d eta alpha gamma f n t y /
        referenceDensity d eta alpha gamma 0 t (gamma 0) y) 2
      (referenceLaw d eta alpha gamma 0 t (gamma 0)) ≤
        ENNReal.ofReal (physicalForwardRatio eta H beta ^ n) := by
  let μ := seedLaw d m
  let G := referenceLaw d eta alpha gamma 0 t (gamma 0)
  let Y := proposalEndpoint d m f eta alpha t gamma
  let U := seedCoefficient d m n f eta alpha t gamma
  let κ := condDistrib id Y μ
  let C := fun y => ∫ w, U w ∂κ y
  let D := physicalForwardCoefficient d eta alpha gamma f n t
  let q := referenceDensity d eta alpha gamma 0 t (gamma 0)
  have hY := proposalEndpoint_preserving d m f hf heta halpha t ht.1.le gamma hg
  have hUmoment := seedCoefficient_memLp_bound d m n hn f hf beta 2 hb (by norm_num)
    hfb heta halpha t ht.1.le ht.2 gamma hg
  have hUnorm : eLpNorm U 2 μ ≤ ENNReal.ofReal (physicalForwardRatio eta H beta ^ n) := by
    simpa only [U,μ,show ENNReal.ofReal (2:ℝ) = 2 by norm_num,momentFactor,
      show (2:ℝ)-1=1 by norm_num,Real.sqrt_one,mul_one,physicalForwardRatio,
      mul_comm (Real.sqrt (2*H/eta)) beta] using hUmoment.2
  have hUlp : MemLp U 2 μ := hUnorm.trans_lt ENNReal.ofReal_lt_top
  have hU := hUlp.integrable (by norm_num)
  have hmU : Measurable U :=
    (measurable_jointCoefficient d m n f hf eta alpha t gamma hg).comp
      (seedToJointProposal_preserving d m).measurable
  have hC : Integrable C G := by
    have h := (hU.comp_snd_map_prodMk hY.measurable.aemeasurable).integral_condDistrib_map
      hY.measurable.aemeasurable measurable_id.aemeasurable
    rw [hY.map_eq] at h
    exact h
  have hCnorm : eLpNorm C 2 G ≤ eLpNorm U 2 μ := by
    have he := condExp_ae_eq_integral_condDistrib_id hY.measurable hU
    have hn := eLpNorm_comp_measurePreserving hC.aestronglyMeasurable hY (p := 2)
    calc
      _ = eLpNorm (fun w => C (Y w)) 2 μ := hn.symm
      _ = _ := (eLpNorm_congr_ae he).symm
      _ ≤ _ := eLpNorm_condExp_le_eLpNorm _ (by norm_num)
  have hCq : Integrable (fun y => C y*q y) volume :=
    (referenceLaw_integrable_iff d heta halpha ht.1 gamma (gamma 0) C).mp hC
  have hD : Integrable D volume := (physicalForwardCoefficient_integrable_bound d heta
    halpha hb gamma f hg hf (fun u _ z => hfb u z) n t ht).1
  have heq : (fun y => C y*q y) =ᵐ[volume] D := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hCq hD
    intro S hS _
    let φ : E d → ℝ := S.indicator (fun _ => 1)
    have hφ : Measurable φ := measurable_const.indicator hS
    have hφb : ∀ y, |φ y| ≤ 1 := fun y => by by_cases hy : y ∈ S <;> simp [φ,hy]
    let F : E d × Seed d m → ℝ := fun p => φ p.1*U p.2
    have hmF : Measurable F := (hφ.comp measurable_fst).mul (hmU.comp measurable_snd)
    have hIU : Integrable (fun w => φ (Y w)*U w) μ := by
      apply hU.norm.mono' ((hφ.comp hY.measurable).mul hmU).aestronglyMeasurable
      exact Eventually.of_forall fun w => by
        change ‖φ (Y w)*U w‖ ≤ ‖U w‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφb _)
    have hj : Integrable F (μ.map (fun w => (Y w,w))) :=
      (integrable_map_measure hmF.aestronglyMeasurable
        (hY.measurable.prodMk measurable_id).aemeasurable).mpr hIU
    have hc := compProd_map_condDistrib (μ := μ) hY.measurable.aemeasurable measurable_id.aemeasurable
    rw [hY.map_eq] at hc
    have hi := Measure.integral_compProd (show Integrable F (G ⊗ₘ κ) by rw [hc]; exact hj)
    rw [hc,integral_map (hY.measurable.prodMk measurable_id).aemeasurable hmF.aestronglyMeasurable] at hi
    have hi' : (∫ y, φ y*C y ∂G) = ∫ w, φ (Y w)*U w ∂μ := by
      simpa only [F,C,κ,integral_const_mul,id_eq] using hi.symm
    rw [referenceLaw_integral d heta halpha ht.1 gamma (gamma 0)] at hi'
    have htest : (∫ w, φ (Y w)*U w ∂μ) = ∫ y, φ y*D y := by
      calc
        _ = ∫ w, U w*φ (Y w) ∂μ := by simp only [mul_comm]
        _ = finiteParametrix d f eta alpha gamma n t φ :=
          (seedCoefficient_test_eq_finiteParametrix d m n hn f hf beta 1 hb (by norm_num)
            hfb heta halpha t ht.1.le gamma hg φ hφ hφb).2
        _ = _ := (physicalForwardCoefficient_test_eq_finiteParametrix d n f hf beta hb
          hfb heta halpha gamma hg t ht.1 φ hφ 1 hφb).symm
    rw [htest] at hi'
    have hl : (fun y => φ y*C y*q y) = S.indicator (fun y => C y*q y) := by
      funext y; by_cases hy : y ∈ S <;> simp [φ,hy]
    have hr : (fun y => φ y*D y) = S.indicator D := by
      funext y; by_cases hy : y ∈ S <;> simp [φ,hy]
    change (∫ y, φ y*C y*q y) = ∫ y, φ y*D y at hi'
    rw [hl,hr,integral_indicator hS,integral_indicator hS] at hi'
    exact hi'
  have hratio : C =ᵐ[volume] fun y => D y/q y := by
    filter_upwards [heq] with y hy
    exact (eq_div_iff (ne_of_gt (referenceDensity_pos d heta halpha ht.1 gamma (gamma 0) y))).mpr hy
  refine ⟨hratio,?_⟩
  have hac : G ≪ (volume : Measure (E d)) := by
    dsimp [G]
    rw [referenceLaw_eq_withDensity d heta halpha ht.1 gamma (gamma 0)]
    exact withDensity_absolutelyContinuous _ _
  rw [← eLpNorm_congr_ae (hac.ae_eq hratio)]
  exact hCnorm.trans hUnorm

end SqrtDiffusion.Simulation.PhysicalTime
