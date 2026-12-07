import SqrtDiffusion.Simulation.PhysicalTimeConditionalCoefficient
import SqrtDiffusion.Simulation.PhysicalTimeForwardResidual

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

local instance (d m : ℕ) : StandardBorelSpace (Seed d m) := by
  let : StandardBorelSpace (Fin m → StepSeed d) :=
    @StandardBorelSpace.pi_countable (Fin m) inferInstance (fun _ => StepSeed d)
      (fun _ => inferInstance) (fun _ => inferInstance)
  exact StandardBorelSpace.prod

/-- A deterministic list identity for the reused prefix products, including order zero. -/
lemma one_add_prefixProductsSum_eq_sum (ws : List ℝ) :
    1 + prefixProductsSum ws = ∑ n ∈ Finset.range (ws.length+1), (ws.take n).prod := by
  induction ws with
  | nil => simp [prefixProductsSum]
  | cons w ws ih =>
    simp only [List.length_cons,Finset.sum_range_succ',List.take_zero,List.prod_nil,
      List.take_succ_cons,List.prod_cons,prefixProductsSum,← Finset.mul_sum,← ih]
    ring

/-- The actual shared statistic is exactly the finite sum of its reused coefficients. -/
theorem seedStatistic_eq_sum (d m : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (w : Seed d m) :
    seedStatistic d m f eta alpha t gamma w =
      ∑ n ∈ Finset.range (m+1), seedCoefficient d m n f eta alpha t gamma w := by
  rw [seedStatistic,skeleton_statistic,one_add_prefixProductsSum_eq_sum,
    skeleton_weights_length,List.length_ofFn]
  rfl

/-- Conditional mean of the literal shared statistic on its original full seed. -/
def conditionalSeedStatistic (d m : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (y : E d) : ℝ :=
  ∫ w, seedStatistic d m f eta alpha t gamma w
    ∂condDistrib id (proposalEndpoint d m f eta alpha t gamma) (seedLaw d m) y

/-- The finite density partial is the conditional mean of the actual statistic.
No independence of the reused prefix products is asserted. -/
theorem conditionalSeedStatistic_eq_partial_ratio (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hb : 0 ≤ beta) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H) (gamma : ℝ → E d) (hg : Measurable gamma) :
    conditionalSeedStatistic d m f eta alpha t gamma =ᵐ[
      referenceLaw d eta alpha gamma 0 t (gamma 0)]
      fun y => physicalForwardPartial d eta alpha gamma f m t y /
        referenceDensity d eta alpha gamma 0 t (gamma 0) y := by
  let μ := seedLaw d m
  let Y := proposalEndpoint d m f eta alpha t gamma
  let G := referenceLaw d eta alpha gamma 0 t (gamma 0)
  let κ := condDistrib id Y μ
  have hY := proposalEndpoint_preserving d m f hf heta halpha t ht.1.le gamma hg
  have hi (n : ℕ) (hn : n ≤ m) : ∀ᵐ y ∂G,
      Integrable (seedCoefficient d m n f eta alpha t gamma) (κ y) := by
    have hU := (seedCoefficient_memLp_bound d m n hn f hf beta 2 hb (by norm_num)
      hfb heta halpha t ht.1.le ht.2 gamma hg).1.integrable (by norm_num)
    have hj := hU.comp_snd_map_prodMk hY.measurable.aemeasurable
    have hh := (hj.aestronglyMeasurable.ae_integrable_condDistrib_map_iff
      hY.measurable.aemeasurable measurable_id.aemeasurable).2 hj
    rw [hY.map_eq] at hh
    exact hh.1
  have hac : G ≪ (volume : Measure (E d)) := by
    dsimp [G]
    rw [referenceLaw_eq_withDensity d heta halpha ht.1 gamma (gamma 0)]
    exact withDensity_absolutelyContinuous _ _
  have he (n : ℕ) (hn : n ≤ m) := hac.ae_eq
    (conditionalSeedCoefficient_eq_ratio_and_bound d m n hn f hf beta hb hfb
      heta halpha t ht gamma hg).1
  have hai := ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun hn => hi n hn))
  have hae := ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun hn => he n hn))
  filter_upwards [hai,hae] with y hy hey
  unfold conditionalSeedStatistic
  simp_rw [seedStatistic_eq_sum]
  rw [integral_finsetSum _ (fun n hn => hy n (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn))]
  simp only [physicalForwardPartial,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  exact hey n (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn)

end SqrtDiffusion.Simulation.PhysicalTime
